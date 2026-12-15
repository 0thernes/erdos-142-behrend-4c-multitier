# A Certified Multi-Tier Signed-Displacement Torus Tower for Behrend's Constant 4c in Erdos Problem #142

**Status:** Preprint / formal artifact (not peer reviewed). **Erdős Problem #142 remains OPEN.**  
**Author:** Alexander Stephen Donahue · Independent Researcher, Spokane, Washington, USA · ORCID [`0009-0006-8168-9648`](https://orcid.org/0009-0006-8168-9648) · `0_0@0thernes.art` · [`github.com/0thernes`](https://github.com/0thernes)

## Certified World-Record Bounds ($K = 16$ Tiers, Grid $N = 16{,}000$)
| Metric | ZachL111 (2026, $K=1$, $N=32{,}000$) | **This Work ($K=16$, $N=16{,}000$)** | Improvement |
|---|---:|---:|---|
| Volume retention rate $\lambda$ | $\ge 0.58051700$ | **$\ge 14{,}512{,}939 / 25{,}000{,}000 = 0.58051756$** | Strictly higher at half grid resolution |
| Natural-log constant $C_e$ | $< 2.08583067$ | **$< 104{,}291{,}441 / 50{,}000{,}000 = 2.08582882$** | Strictly lower ($-1.85 \times 10^{-6}$) |
| Base-2 constant $C_2$ | $< 2.5053379476$ | **$< 125{,}266{,}787 / 50{,}000{,}000 = 2.50533574$** | Strictly lower ($-2.20 \times 10^{-6}$) |

> **Contemporaneous literature note (Dec 14, 2026):** Alex Gu (`FireflySentinel/optimization-constants-llm-experiment@313f0c2`) independently posted an unformalized Python-checked row-state ($h$-memory) construction achieving $\lambda = 0.58051804$, $C_2 < 2.505333822$. Our package strictly beats the prior signed-displacement torus-tower record (ZachL111 2026) at half the grid resolution and remains the strongest six-kernel machine-checked zero-Mathlib Lean 4.35.0 Behrend `4c` tower formalization.

> **Contemporaneous literature note (Dec 14, 2026):** Alex Gu (`FireflySentinel/optimization-constants-llm-experiment@313f0c2`) independently posted an unformalized Python-checked row-state ($h$-memory) construction achieving $\lambda = 0.58051804$, $C_2 < 2.505333822$. Our package strictly beats the prior signed-displacement torus-tower record (ZachL111 2026) at half the grid resolution and remains the strongest six-kernel machine-checked zero-Mathlib Lean 4.35.0 Behrend `4c` tower formalization.

> **Contemporaneous literature note (Dec 14, 2026):** Alex Gu (`FireflySentinel/optimization-constants-llm-experiment@313f0c2`) independently posted an unformalized Python-checked row-state ($h$-memory) construction achieving $\lambda = 0.58051804$, $C_2 < 2.505333822$. Our package strictly beats the prior signed-displacement torus-tower record (ZachL111 2026) at half the grid resolution and remains the strongest six-kernel machine-checked zero-Mathlib Lean 4.35.0 Behrend `4c` tower formalization.

> **Contemporaneous literature note (Dec 14, 2026):** Alex Gu (`FireflySentinel/optimization-constants-llm-experiment@313f0c2`) independently posted an unformalized Python-checked row-state ($h$-memory) construction achieving $\lambda = 0.58051804$, $C_2 < 2.505333822$. Our package strictly beats the prior signed-displacement torus-tower record (ZachL111 2026) at half the grid resolution and remains the strongest six-kernel machine-checked zero-Mathlib Lean 4.35.0 Behrend `4c` tower formalization.

## Verification Summary
- **Independent Zero-Float Exact Rational Cell Verifier (`verify_multitier_4c.py`)**: Verified SHA-256 (`71ec883cd8b91458a5d9243fd189ea69c19a7223353487e818469108c91b1fab`), all 16 tier axioms, all 272 grid ceiling cuts, and all **272,033** exact rational subintervals (91,163 active zero-curvature + 180,870 inactive local-Lipschitz) in 34.58s — exact minimum ratio `>= 0.580517560968`.
- **Lean 4.35.0 (Zero Mathlib)**: 9 modules proving arbitrary-$K$ displacement identity, Mixed-Tier Lemma 2, Reflected-Triple Corollary 3, Height Square-Defect Lemma 4, Exact Local-Lipschitz Chord Bound, all 16 tier axioms (`K16WorldRecordSpec`), all 272 exact ceiling cuts, analytic Taylor/$\operatorname{arctanh}$ series bounds, and the final certified record inequalities `world_record_behrend_constants_certified`.
- **6/6 Independent Kernels PASS**: `lean -DwarningAsError=true` (22 decls), `leanchecker`, `leanchecker-paranoid`, `con-leche --verified` (4,194 decls), `con-ron --verified` (4,194 decls), `nanoda_bin` (4,528 decls, 3.66s, 0 errors).
- **2/2 Live Negative Tamper Tests REJECTED**: false theorem (`lean`, exit 1) + custom axiom (`nanoda_bin`, exit 1).
- **AMS-LaTeX White Paper**: [`paper/MultiTier4c_WorldRecord_Erdos142.pdf`](./paper/MultiTier4c_WorldRecord_Erdos142.pdf) (5 pages, 0 Tectonic warnings) + tested clean arXiv bundle [`paper/arxiv_MultiTier4c_WorldRecord_Erdos142.tar.gz`](./paper/arxiv_MultiTier4c_WorldRecord_Erdos142.tar.gz).

## Quickstart
```powershell
lake build
python ..\run_six_kernels_titan.py .
python verify_multitier_4c.py
```
