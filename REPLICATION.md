# REPLICATION.md — Deterministic Verification Instructions

## Step-by-Step Verification
1. **Build zero-Mathlib Lean 4 formalization:**
   ```powershell
   lake build
   ```
2. **Run full 6-kernel audit + 2 live negative tamper tests:**
   ```powershell
   python ..\run_six_kernels_titan.py .
   ```
3. **Run independent zero-float 272,033-cell exact-rational verifier (~35s):**
   ```powershell
   python verify_multitier_4c.py
   ```
   Expected: `STATUS: PASS` with `certified_rate = 14512939/25000000 = 0.58051756`, `C_e < 2.08582882`, `C_2 < 2.50533574`.
4. **Optional witness regeneration from scratch:**
   ```powershell
   python generate_titan2_witnesses.py
   ```
5. **Rebuild white paper PDF:**
   ```powershell
   tectonic paper\MultiTier4c_WorldRecord_Erdos142.tex
   ```
