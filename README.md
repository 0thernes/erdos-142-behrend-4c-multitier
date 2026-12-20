# A 16-tier torus construction for Behrend's constant 4c

[Finite Lean statements](Solution.lean) · [Exact verifier](verify_multitier_4c.py) · [Manuscript](paper/MultiTier4c_WorldRecord_Erdos142.pdf) · [LaTeX](paper/MultiTier4c_WorldRecord_Erdos142.tex) · [Replication](REPLICATION.md)

**Erdős #142 remains open.** This preprint has not undergone external peer review. The construction uses 16 tiers and a grid of 16,000 steps. For the supplied witness the exact rational checks give the following bounds.

| Quantity | Certified comparison | Decimal |
|---|---:|---:|
| Retention rate | ≥ 14,512,939 / 25,000,000 | ≥ 0.58051756 |
| Natural-log target | < 104,291,441 / 50,000,000 | < 2.08582882 |
| Base-two target | < 125,266,787 / 50,000,000 | < 2.50533574 |

## Retention convention and correction

Version 1.0.2 corrects three occurrences of the natural-log formula in the original article. With retained fraction $\lambda$, use $C_e=\sqrt{-8\log\lambda}$. The loss $v=1-\lambda$ belongs in the Taylor series for $-\log(1-v)$. The exact numerical targets are unchanged.

The profile must be strictly positive. The revised paper also spells out the hypotheses of the reflected-triple statement, including the three child memberships. It treats the passage to progression-free integer sets as conditional on an additional transfer argument.

## How to read the result

* **Lean 4.35.0** checks the tower identities, the local chord inequality, the 272 grid cuts and finite rational comparisons used for the two constants. See [the exact comparison statement](MultiTier4c/WorldRecordCert.lean).
* **Python** checks the numerical witness on 272,033 subintervals. It uses exact fractions for decisions, with 91,163 active and 180,870 inactive certificates. The verifier checks input dimensions, interval geometry, cut-table shape, witness identity, coverage and the recorded minimum at trillionth precision.
* **Paper arguments** connect these calculations to real functions and asymptotic bounds for sets of integers. No current leaderboard position or optimality follows from these tests. Historical names in the paper, source and receipts refer to the original comparison.

## Reproduce version 1.0.2

Run the following from a fresh checkout with Python 3.12 and Elan. The Lean version is pinned in `lean-toolchain`.

```sh
python -I -B verify_release.py
python -I -B test_witness.py
python -I -B verify_multitier_4c.py
lake build
python -I -B verify_release.py --lean
```

The release check verifies file hashes and checks coverage in a Git checkout. The dependency check requires all 22 named reports and permits only subsets of `propext`, `Classical.choice` and `Quot.sound`. The six independent-kernel checks in [the original receipt](six_kernel_receipt.txt) are historical. Running the commands above does not recreate the external-kernel environment.

The [citation file](CITATION.cff) describes the original edition. Cite version 1.0.2 and its commit for the corrected paper. For the verification software also record the [release](https://github.com/0thernes/erdos-142-behrend-4c-multitier/releases/tag/v1.0.2) and its commit. AI assistants contributed to the research, documentation and verification code.

**Author:** Alexander Stephen Donahue · Independent Researcher, Spokane, Washington, USA · ORCID [`0009-0006-8168-9648`](https://orcid.org/0009-0006-8168-9648) · `0_0@0thernes.art` · [`github.com/0thernes`](https://github.com/0thernes)

Author and licensing details are in [the citation](CITATION.cff), [license](LICENSE) and [notices](THIRD_PARTY_NOTICES.md).
