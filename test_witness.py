"""Negative controls for the K16 verifier. Mutations stay in temporary copies."""
import json
from pathlib import Path
import subprocess
import sys
import tempfile

root = Path(__file__).resolve().parent
script = root / "verify_multitier_4c.py"
meta = root / "witness_K16_N16000_meta.json"
witness = root / "witness_K16_N16000.txt"

for mutation, expected in [
    ("K", "Wrong witness dimensions"),
    ("geometry", "Wrong published geometry"),
    ("cut", "Wrong cut ceiling at row 0, tier 0"),
    ("row", "Expected 17 rows of 16 cuts"),
    ("metadata", "Wrong published witness digest"),
    ("bytes", "SHA-256 mismatch"),
]:
    with tempfile.TemporaryDirectory() as folder:
        tmp = Path(folder)
        data = json.loads(meta.read_text(encoding="utf-8"))
        if mutation == "K":
            data["K"] -= 1
        elif mutation == "geometry":
            data["W"][0] += 1
        elif mutation == "cut":
            data["cut_idx"][0][0] += 1
        elif mutation == "row":
            data["cut_idx"].pop()
        elif mutation == "metadata":
            data["sha256"] = "0" * 64
        elif mutation == "bytes":
            (tmp / witness.name).write_bytes(witness.read_bytes() + b" ")
        (tmp / script.name).write_bytes(script.read_bytes())
        (tmp / meta.name).write_text(json.dumps(data), encoding="utf-8")
        result = subprocess.run([sys.executable, "-I", "-B", tmp / script.name], cwd=tmp,
                                capture_output=True, text=True)
        if not result.returncode or "ValueError: " + expected not in result.stderr:
            raise RuntimeError(f"{mutation} did not fail for the intended reason: {result.stderr}")
        print("Rejected", mutation, "with", expected)
