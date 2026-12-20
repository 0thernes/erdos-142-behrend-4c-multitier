# Reproducing the K16 certificate

Use Python 3.12 and Lean 4.35.0. Start at the root of a fresh Git checkout.
Run each command separately and stop on the first error.

```sh
python -I -B verify_release.py
python -I -B test_witness.py
python -I -B verify_multitier_4c.py
lake build
python -I -B verify_release.py --lean
```

The six negative tests change the tier count, width, a ceiling cut, row count, witness digest and witness bytes in temporary copies. Each must fail with its intended diagnostic. The verifier checks 272,033 cells with exact rational arithmetic and prints a JSON summary followed by PASS. Use `--receipt fresh.json` to keep the summary. The destination must be new.

The archived [receipt](exact_rational_verification_receipt.json) includes elapsed time, which will vary. Compare the other fields, including the minimum ratio rounded down at trillionth precision. The historical six-kernel driver lived outside this checkout. Its [saved output](six_kernel_receipt.txt) is separate evidence and is not reproduced by the commands above.

To rebuild the manuscript, run `tectonic paper/MultiTier4c_WorldRecord_Erdos142.tex` in a disposable copy. The updated PDF and TeX archive describe the corrected conversion. The witness, original publication citation and Lean package retain their earlier editions. See [the verification boundary](README.md) for the paper dependencies.
