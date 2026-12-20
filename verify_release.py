"""Check the released bytes or validate a fresh Lean dependency report."""
import hashlib
from pathlib import Path
import re
import subprocess
import sys

ROOT = Path(__file__).resolve().parent
LEAN = ROOT / '.'
EXPECTED = [
    "MultiTier4c.multitier_displacement_identity",
    "MultiTier4c.multitier_active_branch_range",
    "MultiTier4c.multitier_lemma2_mixed_triple_exclusion",
    "MultiTier4c.multitier_corollary3_reflected_triple_excluded",
    "MultiTier4c.multitier_height_square_defect",
    "MultiTier4c.lipPrimitive_chord_bound",
    "MultiTier4c.inactive_cell_certification",
    "MultiTier4c.active_cell_zero_curvature_certification",
    "MultiTier4c.K16_all_272_cuts_exact",
    "MultiTier4c.taylorNegLogUpper_bounds_all_partial_sums",
    "MultiTier4c.arctanhLog2Lower_le_all_longer_sums",
    "MultiTier4c.world_record_behrend_constants_certified",
    "MultiTier4c.K16_world_record_mixed_tier_exclusion",
    "MultiTier4cSolution.solve_1_displacement_identity",
    "MultiTier4cSolution.solve_2_mixed_tier_lemma2",
    "MultiTier4cSolution.solve_3_local_curvature_chord",
    "MultiTier4cSolution.solve_4_k16_all_272_cuts_exact",
    "MultiTier4cSolution.solve_5_world_record_constants",
    "MultiTier4cAdversarial.nonvac_depth1_point_in_K16_tower",
    "MultiTier4cAdversarial.nonvac_K16_tier16_active_range",
    "MultiTier4cAdversarial.adv_oversized_r_violates_sign_ineq",
    "MultiTier4cAdversarial.adv_overtight_ce_rejected"
]
ALLOWED = {"propext", "Classical.choice", "Quot.sound"}


def audit(text):
    """Fail on a missing report, duplicate report or unlisted dependency."""
    pattern = r"'([^']+)' (?:depends on axioms:\s*\[([^\]]*)\]|does not depend on any axioms)"
    entries = re.findall(pattern, text)
    if sorted(k for k, _ in entries) != sorted(EXPECTED):
        raise ValueError("missing, unexpected or repeated declaration")
    for decl, data in entries:
        names = {a.strip() for a in data.split(",") if a.strip()}
        if not names <= ALLOWED:
            raise ValueError(f"{decl} depends on {sorted(names - ALLOWED)}")


def paper_check():
    import json
    import tarfile
    from fractions import Fraction

    paper = ROOT / "paper"
    stem = "MultiTier4c_WorldRecord_Erdos142"
    tex = (paper / (stem + ".tex")).read_bytes()
    with tarfile.open(paper / ("arxiv_" + stem + ".tar.gz")) as archive:
        if archive.getnames() != [stem + ".tex"] or archive.extractfile(stem + ".tex").read() != tex:
            raise ValueError("paper source archive differs from the manuscript")
    if rb"\sqrt{-8\log\lambda}" not in tex or rb"\log(1-\lambda)" in tex:
        raise ValueError("retention convention differs from the verified comparison")
    meta = json.loads((ROOT / "witness_K16_N16000_meta.json").read_text(encoding="utf-8"))
    for key, scale in (("TS", 10000), ("RS", 10000000)):
        values = [Fraction(*pair) * scale for pair in meta[key]]
        if len(values) != 16 or any(v.denominator != 1 for v in values):
            raise ValueError("non-integral or incomplete parameter table")
        for start in (0, 8):
            row = "&" + "&".join(map(str, values[start:start + 8])) + r"\\"
            if row.encode() not in tex:
                raise ValueError(f"check the {key} row at offset {start}")


def integrity():
    paper_check()
    manifest = "CHECKSUMS.sha256"
    names = set()
    for line in (ROOT / manifest).read_text(encoding="ascii").splitlines():
        expected, name = line.split("  ", 1)
        p = (ROOT / name).resolve()
        if name in names or not p.is_relative_to(ROOT) or p == ROOT / manifest:
            raise ValueError(f"invalid manifest path {name}")
        names.add(name)
        if hashlib.sha256(p.read_bytes()).hexdigest() != expected:
            raise ValueError(f"digest mismatch for {name}")
    if (ROOT / ".git").exists():
        tracked = subprocess.check_output(["git", "ls-files", "-z"], cwd=ROOT)
        actual = set(tracked.decode().split("\0")) - {"", manifest}
        if actual != names:
            raise ValueError(f"manifest coverage mismatch {sorted(actual ^ names)}")
    scan = (LEAN / "VerifyAxioms.lean").read_text(encoding="utf-8")
    if re.findall(r"^#print axioms (\S+)$", scan, re.M) != EXPECTED:
        raise ValueError("review the change in Lean audit targets")
    good = "\n".join(f"'{k}' depends on axioms: [propext,\n Quot.sound]" for k in EXPECTED)
    audit(good)
    for bad in (good.split("\n", 2)[-1], good + "\n" + good,
                good.replace("propext", "sorryAx", 1),
                good.replace("Quot.sound", "Other.assumption", 1)):
        try:
            audit(bad)
        except ValueError:
            continue
        raise ValueError("invalid declaration report passed")
    print(f"Verified {len(names)} payload hashes, {len(EXPECTED)} targets and four audit controls")


def main(args):
    if args == ["--lean"]:
        result = subprocess.run(
            ["lake", "env", "lean", "-DwarningAsError=true", "VerifyAxioms.lean"],
            cwd=LEAN, stdout=subprocess.PIPE, encoding="utf-8", check=False,
        )
        print(result.stdout)
        result.check_returncode()
        audit(result.stdout)
        print(f"Lean verified {len(EXPECTED)} declaration reports")
    elif not args:
        integrity()
    else:
        raise SystemExit("Usage: python -I -B verify_release.py [--lean]")


if __name__ == "__main__":
    main(sys.argv[1:])
