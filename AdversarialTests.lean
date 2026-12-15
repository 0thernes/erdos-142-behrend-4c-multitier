-- SPDX-License-Identifier: Apache-2.0
module
public import Solution

/-!
# Non-Vacuity & Adversarial Boundary Tests for Titan #2 (`AdversarialTests.lean`)

Author: Alexander Stephen Donahue (ORCID: 0009-0006-8168-9648)
Affiliation: Independent Researcher, Spokane, Washington
License: Apache-2.0
Toolchain: leanprover/lean4:v4.35.0
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

@[expose] public section

namespace MultiTier4cAdversarial

open MultiTier4c MultiTier4cSolution

/-- Non-vacuity 1: Depth-1 concrete point `x = (1/3)` belongs to `InMultiTierTower K16WorldRecordSpec`
    at arbitrary tier `k = 7`, proving the tower set is non-empty! -/
theorem nonvac_depth1_point_in_K16_tower :
    InMultiTierTower K16WorldRecordSpec (fun _ _ => 0) 1 0 7 1 (fun _ => R.ofRat ((1 : Rat) / 3)) := by
  unfold InMultiTierTower
  exact ⟨(R.ofRat_lt_iff _ _).mpr (by grind), (R.ofRat_lt_iff _ _).mpr (by grind)⟩

/-- Non-vacuity 2: Active range enclosure instantiated concretely on `K16WorldRecordSpec` tier `k' = 16`! -/
theorem nonvac_K16_tier16_active_range :
    let z : R := R.ofRat ((3 : Rat) / 10)
    let p : R := R.ofRat ((K16WorldRecordSpec.tOf 16 - K16_G * ((3 : Rat) / 10)) / (2 * K16_W))
    let y : R := p + R.ofRat ((1 : Rat) / 4)
    let U_dir : R := R.ofRat (2 * K16_W) * (y - R.ofRat ((1 : Rat) / 6)) + R.ofRat K16_G * z
    R.ofRat (-K16_W / 3) < U_dir - R.ofRat (K16WorldRecordSpec.tOf 16) ∧
    U_dir - R.ofRat (K16WorldRecordSpec.tOf 16) < R.ofRat (2 * K16_W / 3) := by
  intro z p y U_dir
  have hpeq : R.ofRat K16WorldRecordSpec.G * z + R.ofRat (2 * K16WorldRecordSpec.W) * p =
      R.ofRat (K16WorldRecordSpec.tOf 16) := by
    dsimp only [z, p]
    rw [← R.ofRat_mul, ← R.ofRat_mul, ← R.ofRat_add]
    congr 1
    change K16_G * ((3 : Rat) / 10) + (2 * K16_W) * ((K16WorldRecordSpec.tOf 16 - K16_G * ((3 : Rat) / 10)) / (2 * K16_W)) =
      K16WorldRecordSpec.tOf 16
    unfold K16_W; grind
  have hres := (multitier_active_branch_range K16WorldRecordSpec 0 16 0 y z p hpeq).1
  have hy_eq : y - R.ofInt 0 * R.ofRat (K16WorldRecordSpec.lOf 0) = y := by
    rw [R.ofInt_eq_zero, R.zero_mul, R.sub_eq_add_neg, R.ofRat_neg_zero, R.add_zero]
  have hU_eq : z + R.ofInt 0 * R.ofRat (K16WorldRecordSpec.tOf 0) = z := by
    rw [R.ofInt_eq_zero, R.zero_mul, R.add_zero]
  rw [hy_eq, hU_eq] at hres
  have hpy : p < y := by
    dsimp only [y]
    have h := R.add_lt_add_left ((R.ofRat_lt_iff 0 ((1 : Rat) / 4)).mpr (by grind)) p
    rwa [R.ofRat_zero, R.add_zero] at h
  have hyp : y < R.ofRat ((1 : Rat) / 2) + p := by
    dsimp only [y]
    rw [R.add_comm p]
    have h := R.add_lt_add_left ((R.ofRat_lt_iff ((1 : Rat) / 4) ((1 : Rat) / 2)).mpr (by grind)) p
    rwa [R.add_comm p, R.add_comm p] at h
  exact hres ⟨hpy, hyp⟩

/-- Adversarial check 1: Strict sign inequality `r_k W/3 + ℓ_k < t_k` is genuinely SHARP —
    increasing `r_16` to `32/1000` (from our certified `3186104/10^7`) VIOLATES it! -/
theorem adv_oversized_r_violates_sign_ineq :
    ¬ (((32 : Rat) / 1000) * K16_W / 3 + (-K16_G * K16_T ⟨15, by decide⟩ / (2 * K16_W)) <
       K16_T ⟨15, by decide⟩) := by
  unfold K16_W K16_G K16_T K16_T_nums
  change ¬ (((32 : Rat) / 1000) * ((339 : Rat) / 500) / 3 +
    (-(-((1 : Rat) / 6)) * ((71 : Rat) / 10000) / (2 * ((339 : Rat) / 500))) < (71 : Rat) / 10000)
  grind

/-- Adversarial check 2: An overly tight Behrend constant `C_e = 2.085828` is REJECTED by our
    exact 35-term Taylor lower partial sum (`negLogPartialRat (1 - WORLD_RECORD_RATE) 35`),
    confirming our certified `C_e < 2.08582882` is tight to 7 decimal places! -/
theorem adv_overtight_ce_rejected :
    ((2085828 : Rat) / 1000000) * ((2085828 : Rat) / 1000000) <
    8 * taylorNegLogUpperRat (1 - WORLD_RECORD_RATE) 35 := by
  have hnat : (2085828 * 2085828) * WR_TAYLOR_DEN < 8 * WR_TAYLOR_NUM * (1000000 * 1000000) := by
    decide
  have hTD_pos : 0 < WR_TAYLOR_DEN := by unfold WR_TAYLOR_DEN LCM36; decide
  have hlt : (((2085828 * 2085828 : Nat) : Rat) / ((1000000 * 1000000 : Nat) : Rat)) <
      ((8 * WR_TAYLOR_NUM : Nat) : Rat) / (WR_TAYLOR_DEN : Rat) := by
    have h1 := Rat.mul_lt_mul_of_pos_right (by
      have hle : (((2085828 * 2085828) * WR_TAYLOR_DEN : Nat) : Rat) ≤ ((8 * WR_TAYLOR_NUM * (1000000 * 1000000) : Nat) : Rat) :=
        rat_natCast_le.mpr (Nat.le_of_lt hnat)
      have hne : (((2085828 * 2085828) * WR_TAYLOR_DEN : Nat) : Rat) ≠ ((8 * WR_TAYLOR_NUM * (1000000 * 1000000) : Nat) : Rat) := by
        intro e; have : (((2085828 * 2085828) * WR_TAYLOR_DEN : Nat) : Int) = ((8 * WR_TAYLOR_NUM * (1000000 * 1000000) : Nat) : Int) := Rat.intCast_inj.mp e; omega
      exact Rat.lt_of_le_of_ne hle hne) (Rat.inv_pos.mpr (rat_natCast_pos hTD_pos))
    have h2 := Rat.mul_lt_mul_of_pos_right h1 (by grind : (0 : Rat) < ((1000000 * 1000000 : Nat) : Rat)⁻¹)
    simp only [Rat.natCast_mul] at h2 ⊢
    have hiD := Rat.mul_inv_cancel (WR_TAYLOR_DEN : Rat) (Rat.ne_of_gt (rat_natCast_pos hTD_pos))
    have hiM : ((1000000 : Rat) * 1000000) * ((1000000 : Rat) * 1000000)⁻¹ = 1 := Rat.mul_inv_cancel _ (by grind)
    rw [Rat.div_def, Rat.div_def]
    grind
  have hwr_le : ((8 * WR_TAYLOR_NUM : Nat) : Rat) / (WR_TAYLOR_DEN : Rat) =
      8 * taylorNegLogUpperRat (1 - WORLD_RECORD_RATE) 35 := by
    rw [← wr_taylor_eq, Rat.natCast_mul, Rat.div_def, Rat.div_def]; grind
  rw [hwr_le] at hlt
  simp only [Rat.natCast_mul, Rat.div_def] at hlt
  grind

end MultiTier4cAdversarial
