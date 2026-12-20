# Structured claim ledger

The following table records the original targets with the corrected retention formula. For the new replay, C1–C5 refer to finite Lean statements, C6 to the Python calculation and C7 to a paper argument. The comparison in C5 uses specified rational thresholds. The final passage to an integer-set bound is outside these tests. The six-kernel reports are historical. See [replication](REPLICATION.md) for the current procedure.

| ID | Mathematical Claim | Verification Level | Exact Evidence Artifact |
|---|---|---|---|
| C1 | Arbitrary-$K$ displacement identity `2WY + GU = 2Wy + Gz` & tier-independent active child range `(-W/3, 2W/3)` | Lean 4.35.0 Kernel (6 kernels, zero Mathlib) | `Solution.lean` (`solve_1_displacement_identity`) |
| C2 | Arbitrary Mixed-Tier Lemma 2 (`∀ d ≥ 1`, any mixed triple `(k1, k2, k3)`), Reflected-Triple Corollary 3, & Height Square-Defect Lemma 4 | Lean 4.35.0 Kernel (6 kernels) | `Solution.lean` (`solve_2_mixed_tier_lemma2`), `TowerAlgebra.lean` |
| C3 | Exact local-Lipschitz chord bound `(h^2/8)M` for inactive cells & zero-curvature bound for active cells | Lean 4.35.0 Kernel (6 kernels) | `Solution.lean` (`solve_3_local_curvature_chord`), `LocalCurvature.lean` |
| C4 | All 16 tiers (`W=339/500, G=-1/6, T_k=[2..71]*10^-4`) satisfy `TierSpec` & all 272 grid ceiling cuts at `N=16,000` are exact | Lean 4.35.0 Kernel (6 kernels) | `Solution.lean` (`solve_4_k16_all_272_cuts_exact`), `WorldRecordCert.lean` |
| C5 | Finite series and rational remainder inequalities (`-log(1-v)` order 35, `log 2` order 25) & certified constants `λ = 0.58051756 => C_e < 2.08582882, C_2 < 2.50533574`, strictly beating ZachL111 (2026) | Lean 4.35.0 Kernel (6 kernels) | `Solution.lean` (`solve_5_world_record_constants`), `WorldRecordCert.lean` |
| C6 | 272,033-cell proof that `Tf >= (14512939/25000000) f` on `witness_K16_N16000.txt` (SHA-256 `71ec883cd8b91458a5d9243fd189ea69c19a7223353487e818469108c91b1fab`) | Independent Zero-Float Exact Rational Python (`fractions.Fraction`) | `verify_multitier_4c.py`, `exact_rational_verification_receipt.json` |
| C7 | Bridge from volume retention `λ` to integer 3-AP-free density `N exp(-(sqrt(-8 log λ)+o(1)) sqrt(log N))` | Conditional paper transfer | Behrend (1946) / Hunter / ZachL111 (2026) |
