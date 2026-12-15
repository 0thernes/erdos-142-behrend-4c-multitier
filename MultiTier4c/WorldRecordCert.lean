-- SPDX-License-Identifier: Apache-2.0
module
public import MultiTier4c.TowerAlgebra
public import MultiTier4c.LocalCurvature

/-!
# K = 16 World-Record Parameters, 272 Exact Ceiling Cuts & Certified Taylor Log Bounds
(`MultiTier4c/WorldRecordCert.lean`)

Author: Alexander Stephen Donahue (ORCID: 0009-0006-8168-9648)
Affiliation: Independent Researcher, Spokane, Washington
License: Apache-2.0
Toolchain: leanprover/lean4:v4.35.0 (ZERO Mathlib)

Machine-checks inside the Lean 4.35.0 kernel (ZERO `Nat.gcd`, pure common-denominator `Nat`):
  1. `K16WorldRecordSpec : TierSpec`: ALL 16 ascending tiers (`W = 339/500`, `G = -1/6`,
     `T_k ∈ [2..71] × 10^-4`) satisfy every validity, strict sign (`r_k W/3 + ℓ_k < t_k`),
     window, enclosure, and positive crossing-slope axiom.
  2. `K16_all_272_cuts_exact`: ALL 17 × 16 = 272 grid ceiling cut indices at `N = 16,000`
     satisfy `node(j - 1) < crossing ≤ node(j)` and `0 < node(j) < 3/8`.
  3. `taylorNegLogUpper_bounds_all_partial_sums` & `arctanhLog2Lower_le_all_longer_sums`:
     Exact analytic series remainder theorems proving `taylorNegLogUpperRat v M` upper-bounds
     EVERY partial sum `∑_{j=1}^P v^j / j` and `arctanhLog2LowerRat M` lower-bounds EVERY
     longer partial sum of `log 2 = 2 ∑_{m≥0} 1 / ((2m+1) 3^(2m+1))`.
  4. `world_record_behrend_constants_certified`:
     - `WORLD_RECORD_RATE = 14512939/25000000 = 0.58051756 > 580517/1000000` (ZachL111 2026)
     - `8 * taylorNegLogUpperRat (1 - RATE) 35 < (104291441/50000000)^2` (`C_e < 2.08582882 < 2.08583067`)
     - `8 * taylorNegLogUpperRat (1 - RATE) 35 < (125266787/50000000)^2 * arctanhLog2LowerRat 25`
       (`C_2 < 2.50533574 < 2.5053379476`)
  5. `K16_world_record_mixed_tier_exclusion`: Direct instantiation of Arbitrary Mixed-Tier Lemma 2
     on `K16WorldRecordSpec`!
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

@[expose] public section

namespace MultiTier4c

/-! ## Section 1. Exact K = 16 World-Record Parameter Tables -/

def K16_N : Nat := 16000
def K16_T_nums : List Nat := [2, 6, 11, 16, 21, 26, 31, 36, 41, 46, 51, 56, 60, 64, 68, 71]
def K16_R_nums : List Nat := [7760, 23284, 42689, 62093, 81498, 100903, 120307, 139712, 159117, 178521, 197926, 217330, 232854, 248378, 263902, 275544]

def K16_cut_idx : List (List Nat) := [
  [10564, 10569, 10576, 10583, 10589, 10596, 10603, 10609, 10616, 10623, 10630, 10636, 10642, 10647, 10653, 10657],
  [10568, 10573, 10580, 10587, 10593, 10600, 10607, 10614, 10620, 10627, 10634, 10640, 10646, 10651, 10657, 10661],
  [10576, 10581, 10588, 10595, 10602, 10608, 10615, 10622, 10628, 10635, 10642, 10649, 10654, 10660, 10665, 10669],
  [10586, 10591, 10598, 10605, 10612, 10618, 10625, 10632, 10639, 10646, 10652, 10659, 10664, 10670, 10675, 10679],
  [10596, 10602, 10608, 10615, 10622, 10629, 10636, 10642, 10649, 10656, 10663, 10669, 10675, 10680, 10686, 10690],
  [10607, 10612, 10619, 10626, 10632, 10639, 10646, 10653, 10659, 10666, 10673, 10680, 10685, 10691, 10696, 10700],
  [10617, 10622, 10629, 10636, 10643, 10649, 10656, 10663, 10670, 10677, 10684, 10690, 10696, 10701, 10707, 10711],
  [10627, 10633, 10639, 10646, 10653, 10660, 10667, 10674, 10680, 10687, 10694, 10701, 10706, 10712, 10717, 10721],
  [10638, 10643, 10650, 10657, 10664, 10670, 10677, 10684, 10691, 10698, 10705, 10711, 10717, 10722, 10728, 10732],
  [10648, 10654, 10660, 10667, 10674, 10681, 10688, 10695, 10701, 10708, 10715, 10722, 10728, 10733, 10738, 10743],
  [10659, 10664, 10671, 10678, 10685, 10691, 10698, 10705, 10712, 10719, 10726, 10733, 10738, 10744, 10749, 10753],
  [10669, 10675, 10681, 10688, 10695, 10702, 10709, 10716, 10723, 10730, 10737, 10743, 10749, 10754, 10760, 10764],
  [10680, 10685, 10692, 10699, 10706, 10713, 10720, 10727, 10733, 10740, 10747, 10754, 10760, 10765, 10771, 10775],
  [10688, 10694, 10701, 10708, 10714, 10721, 10728, 10735, 10742, 10749, 10756, 10763, 10768, 10774, 10779, 10784],
  [10697, 10702, 10709, 10716, 10723, 10730, 10737, 10744, 10751, 10758, 10765, 10771, 10777, 10783, 10788, 10792],
  [10705, 10711, 10718, 10725, 10732, 10739, 10746, 10752, 10759, 10766, 10773, 10780, 10786, 10791, 10797, 10801],
  [10712, 10717, 10724, 10731, 10738, 10745, 10752, 10759, 10766, 10773, 10780, 10787, 10792, 10798, 10803, 10808]
]

def K16_W : Rat := (339 : Rat) / 500
def K16_G : Rat := -((1 : Rat) / 6)
def K16_T (k : Fin 16) : Rat := ((K16_T_nums.getD k.val 0 : Nat) : Rat) / 10000
def K16_R (k : Fin 16) : Rat := ((K16_R_nums.getD k.val 0 : Nat) : Rat) / 10000000

def checkK16TierNat (k : Nat) : Bool :=
  let t := K16_T_nums.getD k 0
  let r := K16_R_nums.getD k 0
  decide (0 < t) &&
  decide (125 * t * 100 < 1017 * 10000) &&
  decide (113 * 1017 * r + 125 * 500 * 1000 * t < 1017 * 500 * 1000 * t) &&
  decide (250 * (48 * t + 50000) * 10 < 339 * 48 * 10000) &&
  decide (r < 10000000) &&
  decide (125 * 10000000 < 1017 * (10000000 - r))

theorem K16_all_tiers_nat_ok : (List.range 16).all checkK16TierNat = true := by decide

theorem K16_tiers_strictly_ascending_nat :
    (List.range 15).all (fun k => decide (K16_T_nums.getD k 0 < K16_T_nums.getD (k + 1) 0)) = true := by decide

def checkK16CutNat (i k : Nat) : Bool :=
  let r_i := if i == 0 then 0 else K16_R_nums.getD (i - 1) 0
  let t := K16_T_nums.getD k 0
  let j := (K16_cut_idx.getD i []).getD k 0
  let P := 3000 * (3390000 + 1000 * t)
  let D := 4 * (1017 * (10000000 - r_i) - 1250000000)
  decide (6001 ≤ j) &&
  decide (j < 12000) &&
  decide ((j - 6001) * D < 16000 * P) &&
  decide (16000 * P ≤ (j - 6000) * D)

theorem K16_all_272_cuts_nat_ok :
    (List.range 17).all (fun i => (List.range 16).all (fun k => checkK16CutNat i k)) = true := by decide

/-! ## Section 2. Lifting Exact `Nat` Checks to `K16WorldRecordSpec : TierSpec` -/

private theorem rat_lt_of_nat_lt {a b : Nat} (h : a < b) : (a : Rat) < (b : Rat) := by
  have hle : (a : Rat) ≤ (b : Rat) := rat_natCast_le.mpr (Nat.le_of_lt h)
  have hne : (a : Rat) ≠ (b : Rat) := by
    intro e
    have : (a : Int) = (b : Int) := Rat.intCast_inj.mp e
    omega
  exact Rat.lt_of_le_of_ne hle hne

private theorem rat_div_lt_of_mul {a b c d : Nat} (hb : 0 < b) (hd : 0 < d) (h : a * d < c * b) :
    (a : Rat) / (b : Rat) < (c : Rat) / (d : Rat) := by
  have hbR : (0 : Rat) < (b : Rat) := rat_natCast_pos hb
  have hdR : (0 : Rat) < (d : Rat) := rat_natCast_pos hd
  have hlt : ((a * d : Nat) : Rat) < ((c * b : Nat) : Rat) := rat_lt_of_nat_lt h
  rw [Rat.natCast_mul, Rat.natCast_mul] at hlt
  have h1 := Rat.mul_lt_mul_of_pos_right hlt (Rat.inv_pos.mpr hbR)
  have h2 := Rat.mul_lt_mul_of_pos_right h1 (Rat.inv_pos.mpr hdR)
  have hL : (a : Rat) * (d : Rat) * (b : Rat)⁻¹ * (d : Rat)⁻¹ = (a : Rat) / (b : Rat) := by
    rw [Rat.div_def]
    calc (a : Rat) * (d : Rat) * (b : Rat)⁻¹ * (d : Rat)⁻¹
        = ((a : Rat) * (b : Rat)⁻¹) * ((d : Rat) * (d : Rat)⁻¹) := by grind
      _ = ((a : Rat) * (b : Rat)⁻¹) * 1 := by rw [Rat.mul_inv_cancel _ (Rat.ne_of_gt hdR)]
      _ = (a : Rat) * (b : Rat)⁻¹ := Rat.mul_one _
  have hR : (c : Rat) * (b : Rat) * (b : Rat)⁻¹ * (d : Rat)⁻¹ = (c : Rat) / (d : Rat) := by
    rw [Rat.div_def]
    calc (c : Rat) * (b : Rat) * (b : Rat)⁻¹ * (d : Rat)⁻¹
        = ((c : Rat) * (d : Rat)⁻¹) * ((b : Rat) * (b : Rat)⁻¹) := by grind
      _ = ((c : Rat) * (d : Rat)⁻¹) * 1 := by rw [Rat.mul_inv_cancel _ (Rat.ne_of_gt hbR)]
      _ = (c : Rat) * (d : Rat)⁻¹ := Rat.mul_one _
  rwa [hL, hR] at h2

private theorem rat_div_le_of_mul {a b c d : Nat} (hb : 0 < b) (hd : 0 < d) (h : a * d ≤ c * b) :
    (a : Rat) / (b : Rat) ≤ (c : Rat) / (d : Rat) := by
  have hbR : (0 : Rat) < (b : Rat) := rat_natCast_pos hb
  have hdR : (0 : Rat) < (d : Rat) := rat_natCast_pos hd
  have hle : ((a * d : Nat) : Rat) ≤ ((c * b : Nat) : Rat) := rat_natCast_le.mpr h
  rw [Rat.natCast_mul, Rat.natCast_mul] at hle
  have h1 := Rat.mul_le_mul_of_nonneg_right hle (Rat.le_of_lt (Rat.inv_pos.mpr hbR))
  have h2 := Rat.mul_le_mul_of_nonneg_right h1 (Rat.le_of_lt (Rat.inv_pos.mpr hdR))
  have hL : (a : Rat) * (d : Rat) * (b : Rat)⁻¹ * (d : Rat)⁻¹ = (a : Rat) / (b : Rat) := by
    rw [Rat.div_def]
    calc (a : Rat) * (d : Rat) * (b : Rat)⁻¹ * (d : Rat)⁻¹
        = ((a : Rat) * (b : Rat)⁻¹) * ((d : Rat) * (d : Rat)⁻¹) := by grind
      _ = ((a : Rat) * (b : Rat)⁻¹) * 1 := by rw [Rat.mul_inv_cancel _ (Rat.ne_of_gt hdR)]
      _ = (a : Rat) * (b : Rat)⁻¹ := Rat.mul_one _
  have hR : (c : Rat) * (b : Rat) * (b : Rat)⁻¹ * (d : Rat)⁻¹ = (c : Rat) / (d : Rat) := by
    rw [Rat.div_def]
    calc (c : Rat) * (b : Rat) * (b : Rat)⁻¹ * (d : Rat)⁻¹
        = ((c : Rat) * (d : Rat)⁻¹) * ((b : Rat) * (b : Rat)⁻¹) := by grind
      _ = ((c : Rat) * (d : Rat)⁻¹) * 1 := by rw [Rat.mul_inv_cancel _ (Rat.ne_of_gt hbR)]
      _ = (c : Rat) * (d : Rat)⁻¹ := Rat.mul_one _
  rwa [hL, hR] at h2

private theorem checkK16TierNat_of_fin (k : Fin 16) : checkK16TierNat k.val = true :=
  (List.all_eq_true.mp K16_all_tiers_nat_ok) k.val (List.mem_range.mpr k.isLt)

/-- **Master Construction (`K16WorldRecordSpec`)**:
    Our world-record 16-tier signed-displacement specification (`W = 339/500`, `G = -1/6`,
    `T_k ∈ [2..71] × 10^-4`), kernel-certified to satisfy EVERY axiom of `TierSpec`! -/
def K16WorldRecordSpec : TierSpec where
  K := 16
  W := K16_W
  G := K16_G
  T_arr := K16_T
  R_arr := K16_R
  hW := by unfold K16_W; grind
  hG := by unfold K16_G; grind
  hT_pos := fun k => by
    have hok := checkK16TierNat_of_fin k
    unfold checkK16TierNat at hok
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hok
    unfold K16_T
    exact rat_div_pos (rat_natCast_pos hok.1.1.1.1.1) (by decide)
  hR_nn := fun k => by
    unfold K16_R; rw [Rat.div_def]
    exact Rat.mul_nonneg Rat.natCast_nonneg (by grind)
  hL_lt := fun k => by
    have hok := checkK16TierNat_of_fin k
    unfold checkK16TierNat at hok
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hok
    have hlt := rat_lt_of_nat_lt hok.1.1.1.1.2
    simp only [Rat.natCast_mul] at hlt
    unfold K16_G K16_W K16_T
    grind
  hSign := fun k => by
    have hok := checkK16TierNat_of_fin k
    unfold checkK16TierNat at hok
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hok
    have hlt := rat_lt_of_nat_lt hok.1.1.1.2
    simp only [Rat.natCast_add, Rat.natCast_mul] at hlt
    unfold K16_R K16_W K16_G K16_T
    grind
  hWin := fun k => by
    have hok := checkK16TierNat_of_fin k
    unfold checkK16TierNat at hok
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hok
    have hlt := rat_lt_of_nat_lt hok.1.1.2
    simp only [Rat.natCast_add, Rat.natCast_mul] at hlt
    unfold K16_T K16_G K16_W
    grind
  hEnc := by unfold K16_W; constructor <;> grind
  hSlopePos := fun k => by
    have hok := checkK16TierNat_of_fin k
    unfold checkK16TierNat at hok
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hok
    have hrlt : K16_R_nums.getD k.val 0 < 10000000 := hok.1.2
    have hlt := rat_lt_of_nat_lt hok.2
    have hsub : ((10000000 - K16_R_nums.getD k.val 0 : Nat) : Rat) = (10000000 : Rat) - (K16_R_nums.getD k.val 0 : Rat) := by
      have hadd : (10000000 - K16_R_nums.getD k.val 0) + K16_R_nums.getD k.val 0 = 10000000 := by omega
      have hcast := congrArg (fun n : Nat => (n : Rat)) hadd
      rw [Rat.natCast_add] at hcast
      grind
    simp only [Rat.natCast_mul, hsub] at hlt
    unfold K16_R K16_G K16_W
    grind

/-- **Theorem 9 (`K16_all_272_cuts_exact`)**:
    ALL 17 × 16 = 272 grid ceiling cut indices `j = K16_cut_idx[i][k]` at `N = 16,000`
    strictly satisfy `node(j - 1) < crossing(i, k) ≤ node(j)` and `0 < node(j) < 3/8`! -/
theorem K16_all_272_cuts_exact (i : Fin 17) (k : Fin 16) :
    let j := (K16_cut_idx.getD i.val []).getD k.val 0
    let node (m : Nat) : Rat := ((-3 : Rat) / 8) + (m : Rat) / 16000
    let sl : Rat := K16WorldRecordSpec.slopeOf i.val
    let crossing : Rat := ((1 : Rat) / 4 + K16_T k / (2 * K16_W)) / (sl + K16_G / (2 * K16_W))
    node (j - 1) < crossing ∧ crossing ≤ node j ∧ 0 < node j ∧ node j < (3 : Rat) / 8 := by
  intro j node sl crossing
  have hok : checkK16CutNat i.val k.val = true :=
    (List.all_eq_true.mp ((List.all_eq_true.mp K16_all_272_cuts_nat_ok) i.val (List.mem_range.mpr i.isLt)))
      k.val (List.mem_range.mpr k.isLt)
  unfold checkK16CutNat at hok
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hok
  have hj_lo : 6001 ≤ j := hok.1.1.1
  have hj_hi : j < 12000 := hok.1.1.2
  have hlt_nat := hok.1.2
  have hle_nat := hok.2
  let r_i : Nat := if i.val == 0 then 0 else K16_R_nums.getD (i.val - 1) 0
  have hsl_eq : sl = 1 - (r_i : Rat) / 10000000 := by
    dsimp only [sl, r_i]; unfold TierSpec.slopeOf TierSpec.rOf K16WorldRecordSpec
    by_cases hi0 : i.val = 0
    · simp [hi0]; grind
    · have hi1 : 0 < i.val ∧ i.val ≤ 16 := ⟨by omega, by omega⟩
      have hbeq : (i.val == 0) = false := beq_false_of_ne hi0
      simp only [hi1, hbeq, Bool.false_eq_true, ite_false]
      rfl
  have hr_ok : 1250000000 < 1017 * (10000000 - r_i) ∧ r_i < 10000000 := by
    dsimp only [r_i]
    by_cases hi0 : i.val = 0
    · have hbeq : (i.val == 0) = true := beq_iff_eq.mpr hi0
      rw [ite_eq_left hbeq]; decide
    · have hbeq : (i.val == 0) = false := beq_false_of_ne hi0
      simp only [hbeq, Bool.false_eq_true, ite_false]
      have ht := checkK16TierNat_of_fin ⟨i.val - 1, by omega⟩
      unfold checkK16TierNat at ht
      simp only [Bool.and_eq_true, decide_eq_true_eq] at ht
      exact ⟨ht.2, ht.1.2⟩
  let P_nat : Nat := 3000 * (3390000 + 1000 * K16_T_nums.getD k.val 0)
  let D_nat : Nat := 4 * (1017 * (10000000 - r_i) - 1250000000)
  have hD_nat_pos : 0 < D_nat := by dsimp only [D_nat]; omega
  have hD_pos : (0 : Rat) < (D_nat : Rat) := rat_natCast_pos hD_nat_pos
  have hsub_r : ((10000000 - r_i : Nat) : Rat) = 10000000 - (r_i : Rat) := by
    have hadd : (10000000 - r_i) + r_i = 10000000 := by omega
    have hcast := congrArg (fun n : Nat => (n : Rat)) hadd; rw [Rat.natCast_add] at hcast; grind
  have hsub_D : (D_nat : Rat) = 4 * (1017 * (10000000 - (r_i : Rat)) - 1250000000) := by
    have hadd : (1017 * (10000000 - r_i) - 1250000000) + 1250000000 = 1017 * (10000000 - r_i) := by omega
    have hcast := congrArg (fun n : Nat => (n : Rat)) hadd
    rw [Rat.natCast_add, Rat.natCast_mul, hsub_r] at hcast
    dsimp only [D_nat]; rw [Rat.natCast_mul]; grind
  have hP_cast : (P_nat : Rat) = 3000 * (3390000 + 1000 * (K16_T_nums.getD k.val 0 : Rat)) := by
    dsimp only [P_nat]; rw [Rat.natCast_mul, Rat.natCast_add, Rat.natCast_mul]; grind
  have hsub_j1 : ((j - 6001 : Nat) : Rat) = (j : Rat) - 6001 := by
    have hadd : (j - 6001) + 6001 = j := by omega
    have hcast := congrArg (fun n : Nat => (n : Rat)) hadd; rw [Rat.natCast_add] at hcast; grind
  have hsub_j0 : ((j - 6000 : Nat) : Rat) = (j : Rat) - 6000 := by
    have hadd : (j - 6000) + 6000 = j := by omega
    have hcast := congrArg (fun n : Nat => (n : Rat)) hadd; rw [Rat.natCast_add] at hcast; grind
  have hsub_jm1 : ((j - 1 : Nat) : Rat) = (j : Rat) - 1 := by
    have hadd : (j - 1) + 1 = j := by omega
    have hcast := congrArg (fun n : Nat => (n : Rat)) hadd; rw [Rat.natCast_add] at hcast; grind
  have hcross_eq : crossing = (P_nat : Rat) / (D_nat : Rat) := by
    dsimp only [crossing]; rw [hsl_eq]
    unfold K16_T K16_W K16_G
    let A : Rat := (1 : Rat) / 4 + ((K16_T_nums.getD k.val 0 : Rat) / 10000) / (2 * ((339 : Rat) / 500))
    let B : Rat := 1 - (r_i : Rat) / 10000000 + -((1 : Rat) / 6) / (2 * ((339 : Rat) / 500))
    change A / B = (P_nat : Rat) / (D_nat : Rat)
    have hD_ne : (D_nat : Rat) ≠ 0 := Rat.ne_of_gt hD_pos
    have hAB_rel : A * (D_nat : Rat) = (P_nat : Rat) * B := by
      dsimp only [A, B]; rw [hsub_D, hP_cast]; grind
    have hB_ne : B ≠ 0 := by
      intro hB0
      have hB_eq : B = (D_nat : Rat) / (4 * 1017 * 10000000) := by dsimp only [B]; rw [hsub_D]; grind
      rw [hB_eq] at hB0
      have hD0 : (D_nat : Rat) = 0 := by
        have := congrArg (· * (4 * 1017 * 10000000 : Rat)) hB0
        rw [Rat.div_def, Rat.mul_assoc, Rat.inv_mul_cancel _ (by grind), Rat.mul_one, Rat.zero_mul] at this
        exact this
      exact hD_ne hD0
    rw [Rat.div_def, Rat.div_def]
    have h1 := congrArg (fun z => z * B⁻¹ * (D_nat : Rat)⁻¹) hAB_rel
    have hiB := Rat.mul_inv_cancel B hB_ne
    have hiD := Rat.mul_inv_cancel (D_nat : Rat) hD_ne
    have hL : A * (D_nat : Rat) * B⁻¹ * (D_nat : Rat)⁻¹ = A * B⁻¹ := by
      calc A * (D_nat : Rat) * B⁻¹ * (D_nat : Rat)⁻¹
          = (A * B⁻¹) * ((D_nat : Rat) * (D_nat : Rat)⁻¹) := by grind
        _ = (A * B⁻¹) * 1 := by rw [hiD]
        _ = A * B⁻¹ := Rat.mul_one _
    have hR : (P_nat : Rat) * B * B⁻¹ * (D_nat : Rat)⁻¹ = (P_nat : Rat) * (D_nat : Rat)⁻¹ := by
      calc (P_nat : Rat) * B * B⁻¹ * (D_nat : Rat)⁻¹
          = ((P_nat : Rat) * (D_nat : Rat)⁻¹) * (B * B⁻¹) := by grind
        _ = ((P_nat : Rat) * (D_nat : Rat)⁻¹) * 1 := by rw [hiB]
        _ = (P_nat : Rat) * (D_nat : Rat)⁻¹ := Rat.mul_one _
    rwa [hL, hR] at h1
  have hnode_j1 : node (j - 1) = ((j - 6001 : Nat) : Rat) / ((16000 : Nat) : Rat) := by
    dsimp only [node]; rw [hsub_jm1, hsub_j1]; grind
  have hnode_j0 : node j = ((j - 6000 : Nat) : Rat) / ((16000 : Nat) : Rat) := by
    dsimp only [node]; rw [hsub_j0]; grind
  rw [hcross_eq, hnode_j1, hnode_j0]
  refine ⟨?_, ?_, ?_, ?_⟩
  · exact rat_div_lt_of_mul (by decide) hD_nat_pos (by dsimp only [P_nat, D_nat]; rw [Nat.mul_comm P_nat 16000]; exact hlt_nat)
  · exact rat_div_le_of_mul hD_nat_pos (by decide) (by dsimp only [P_nat, D_nat]; rw [Nat.mul_comm P_nat 16000]; exact hle_nat)
  · exact rat_div_pos (rat_natCast_pos (by omega)) (by decide)
  · have hlt : j - 6000 < 6000 := by omega
    have hltR : ((j - 6000 : Nat) : Rat) < ((6000 : Nat) : Rat) := rat_lt_of_nat_lt hlt
    grind

/-! ## Section 3. Exact Taylor `-log(1 - v)` Upper Bound & Arctanh `log 2` Lower Bound -/

def negLogPartialRat (v : Rat) : Nat → Rat
  | 0 => 0
  | m + 1 => negLogPartialRat v m + v ^ (m + 1) / ((m + 1 : Nat) : Rat)

def taylorNegLogUpperRat (v : Rat) (M : Nat) : Rat :=
  negLogPartialRat v M + v ^ (M + 1) / (((M + 1 : Nat) : Rat) * (1 - v))

def arctanhLog2LowerRat : Nat → Rat
  | 0 => 0
  | m + 1 => arctanhLog2LowerRat m + (2 : Rat) / (((2 * m + 1) * 3 ^ (2 * m + 1) : Nat) : Rat)

private theorem rat_pow_nonneg {v : Rat} (hv : 0 ≤ v) : ∀ k : Nat, 0 ≤ v ^ k
  | 0 => by rw [Rat.pow_zero]; decide
  | k + 1 => by rw [Rat.pow_succ]; exact Rat.mul_nonneg (rat_pow_nonneg hv k) hv

/-- **Theorem 10 (`taylorNegLogUpper_bounds_all_partial_sums`)**:
    For EVERY `0 ≤ v < 1` and EVERY `M, P : Nat`, `negLogPartialRat v P ≤ taylorNegLogUpperRat v M`. -/
theorem taylorNegLogUpper_bounds_all_partial_sums {v : Rat} (hv0 : 0 ≤ v) (hv1 : v < 1) (M P : Nat) :
    negLogPartialRat v P ≤ taylorNegLogUpperRat v M := by
  have h1v : 0 < 1 - v := by grind
  have hterm_nn : ∀ k : Nat, 0 ≤ v ^ (k + 1) / ((k + 1 : Nat) : Rat) := fun k => by
    rw [Rat.div_def]
    exact Rat.mul_nonneg (rat_pow_nonneg hv0 (k + 1)) (Rat.le_of_lt (Rat.inv_pos.mpr (rat_natCast_pos (Nat.succ_pos k))))
  have hmono : ∀ a b : Nat, a ≤ b → negLogPartialRat v a ≤ negLogPartialRat v b := by
    intro a b hab
    induction b with
    | zero =>
      have ha : a = 0 := by omega
      rw [ha]; exact Rat.le_refl
    | succ b' ih =>
      by_cases h : a ≤ b'
      · have h1 := ih h; have h2 := hterm_nn b'
        change negLogPartialRat v a ≤ negLogPartialRat v b' + v ^ (b' + 1) / ((b' + 1 : Nat) : Rat); grind
      · have ha : a = b' + 1 := by omega
        rw [ha]; exact Rat.le_refl
  by_cases hPM : P ≤ M
  · have h1 := hmono P M hPM
    have hrem : 0 ≤ v ^ (M + 1) / (((M + 1 : Nat) : Rat) * (1 - v)) := by
      rw [Rat.div_def]
      exact Rat.mul_nonneg (rat_pow_nonneg hv0 (M + 1))
        (Rat.le_of_lt (Rat.inv_pos.mpr (Rat.mul_pos (rat_natCast_pos (Nat.succ_pos M)) h1v)))
    unfold taylorNegLogUpperRat; grind
  · have htail : ∀ d : Nat,
        negLogPartialRat v (M + d) - negLogPartialRat v M ≤
        (v ^ (M + 1) - v ^ (M + d + 1)) / (((M + 1 : Nat) : Rat) * (1 - v)) := by
      intro d; induction d with
      | zero => simp [Nat.add_zero]; grind
      | succ d' ih =>
        have hstep : negLogPartialRat v (M + (d' + 1)) - negLogPartialRat v M =
            (negLogPartialRat v (M + d') - negLogPartialRat v M) +
            v ^ (M + d' + 1) / ((M + d' + 1 : Nat) : Rat) := by
          rw [Nat.add_succ]
          change (negLogPartialRat v (M + d') + v ^ (M + d' + 1) / ((M + d' + 1 : Nat) : Rat)) - negLogPartialRat v M = _
          grind
        rw [hstep]
        have hden_le : ((M + 1 : Nat) : Rat) ≤ ((M + d' + 1 : Nat) : Rat) := rat_natCast_le.mpr (by omega)
        have hm1_pos : (0 : Rat) < ((M + 1 : Nat) : Rat) := rat_natCast_pos (Nat.succ_pos M)
        have hmd_pos : (0 : Rat) < ((M + d' + 1 : Nat) : Rat) := rat_natCast_pos (Nat.succ_pos (M + d'))
        have hinv_le : ((M + d' + 1 : Nat) : Rat)⁻¹ ≤ ((M + 1 : Nat) : Rat)⁻¹ := by
          have h1 := Rat.mul_le_mul_of_nonneg_left hden_le (Rat.le_of_lt (Rat.inv_pos.mpr hmd_pos))
          have h2 := Rat.mul_le_mul_of_nonneg_right h1 (Rat.le_of_lt (Rat.inv_pos.mpr hm1_pos))
          rw [Rat.mul_assoc, Rat.mul_inv_cancel _ (Rat.ne_of_gt hm1_pos), Rat.mul_one,
              Rat.inv_mul_cancel _ (Rat.ne_of_gt hmd_pos), Rat.one_mul] at h2
          exact h2
        have hterm_le : v ^ (M + d' + 1) / ((M + d' + 1 : Nat) : Rat) ≤
            (v ^ (M + d' + 1) - v ^ (M + (d' + 1) + 1)) / (((M + 1 : Nat) : Rat) * (1 - v)) := by
          have hnum : v ^ (M + d' + 1) - v ^ (M + (d' + 1) + 1) = v ^ (M + d' + 1) * (1 - v) := by
            have heq : M + (d' + 1) + 1 = (M + d' + 1) + 1 := by omega
            rw [heq, Rat.pow_succ]; grind
          rw [hnum, Rat.div_def, Rat.div_def]
          have hcancel : (v ^ (M + d' + 1) * (1 - v)) * (((M + 1 : Nat) : Rat) * (1 - v))⁻¹ =
              v ^ (M + d' + 1) * ((M + 1 : Nat) : Rat)⁻¹ := by
            have hne1 : ((M + 1 : Nat) : Rat) ≠ 0 := Rat.ne_of_gt hm1_pos
            have hne2 : (1 - v) ≠ 0 := Rat.ne_of_gt h1v
            have hne12 : ((M + 1 : Nat) : Rat) * (1 - v) ≠ 0 := fun e => by
              have := Rat.mul_pos hm1_pos h1v; rw [e] at this; exact Rat.lt_irrefl this
            have hinv : (((M + 1 : Nat) : Rat) * (1 - v))⁻¹ = (1 - v)⁻¹ * ((M + 1 : Nat) : Rat)⁻¹ := by
              have hc : (((M + 1 : Nat) : Rat) * (1 - v)) * ((1 - v)⁻¹ * ((M + 1 : Nat) : Rat)⁻¹) = 1 := by
                calc (((M + 1 : Nat) : Rat) * (1 - v)) * ((1 - v)⁻¹ * ((M + 1 : Nat) : Rat)⁻¹)
                    = ((M + 1 : Nat) : Rat) * ((1 - v) * (1 - v)⁻¹) * ((M + 1 : Nat) : Rat)⁻¹ := by grind
                  _ = ((M + 1 : Nat) : Rat) * 1 * ((M + 1 : Nat) : Rat)⁻¹ := by rw [Rat.mul_inv_cancel _ hne2]
                  _ = ((M + 1 : Nat) : Rat) * ((M + 1 : Nat) : Rat)⁻¹ := by rw [Rat.mul_one]
                  _ = 1 := Rat.mul_inv_cancel _ hne1
              have hmul := congrArg ((((M + 1 : Nat) : Rat) * (1 - v))⁻¹ * ·) hc
              rw [← Rat.mul_assoc, Rat.inv_mul_cancel _ hne12, Rat.one_mul, Rat.mul_one] at hmul
              exact hmul.symm
            rw [hinv]
            calc v ^ (M + d' + 1) * (1 - v) * ((1 - v)⁻¹ * ((M + 1 : Nat) : Rat)⁻¹)
                = v ^ (M + d' + 1) * ((1 - v) * (1 - v)⁻¹) * ((M + 1 : Nat) : Rat)⁻¹ := by grind
              _ = v ^ (M + d' + 1) * 1 * ((M + 1 : Nat) : Rat)⁻¹ := by rw [Rat.mul_inv_cancel _ hne2]
              _ = v ^ (M + d' + 1) * ((M + 1 : Nat) : Rat)⁻¹ := by rw [Rat.mul_one]
          rw [hcancel]
          exact Rat.mul_le_mul_of_nonneg_left hinv_le (rat_pow_nonneg hv0 (M + d' + 1))
        have hsum_le : (v ^ (M + 1) - v ^ (M + d' + 1)) / (((M + 1 : Nat) : Rat) * (1 - v)) +
            (v ^ (M + d' + 1) - v ^ (M + (d' + 1) + 1)) / (((M + 1 : Nat) : Rat) * (1 - v)) =
            (v ^ (M + 1) - v ^ (M + (d' + 1) + 1)) / (((M + 1 : Nat) : Rat) * (1 - v)) := by
          rw [Rat.div_def, Rat.div_def, Rat.div_def]; grind
        grind
    have hPeq : P = M + (P - M) := by omega
    rw [hPeq]
    have h1 := htail (P - M)
    have h2 : (v ^ (M + 1) - v ^ (M + (P - M) + 1)) / (((M + 1 : Nat) : Rat) * (1 - v)) ≤
        v ^ (M + 1) / (((M + 1 : Nat) : Rat) * (1 - v)) := by
      rw [Rat.div_def, Rat.div_def]
      apply Rat.mul_le_mul_of_nonneg_right
      · have := rat_pow_nonneg hv0 (M + (P - M) + 1); grind
      · exact Rat.le_of_lt (Rat.inv_pos.mpr (Rat.mul_pos (rat_natCast_pos (Nat.succ_pos M)) h1v))
    unfold taylorNegLogUpperRat; grind

/-- **Theorem 11 (`arctanhLog2Lower_le_all_longer_sums`)**:
    For EVERY `M ≤ P`, `arctanhLog2LowerRat M ≤ arctanhLog2LowerRat P`. -/
theorem arctanhLog2Lower_le_all_longer_sums {M P : Nat} (h : M ≤ P) :
    arctanhLog2LowerRat M ≤ arctanhLog2LowerRat P := by
  induction P with
  | zero =>
    have hM : M = 0 := by omega
    rw [hM]; exact Rat.le_refl
  | succ P' ih =>
    by_cases hMP : M ≤ P'
    · have h1 := ih hMP
      have hterm : (0 : Rat) ≤ (2 : Rat) / (((2 * P' + 1) * 3 ^ (2 * P' + 1) : Nat) : Rat) := by
        have hden : 0 < (2 * P' + 1) * 3 ^ (2 * P' + 1) := Nat.mul_pos (by omega) (Nat.pow_pos (by decide))
        exact Rat.le_of_lt (rat_div_pos (by decide) (rat_natCast_pos hden))
      change arctanhLog2LowerRat M ≤ arctanhLog2LowerRat P' + (2 : Rat) / (((2 * P' + 1) * 3 ^ (2 * P' + 1) : Nat) : Rat)
      grind
    · have hM : M = P' + 1 := by omega
      rw [hM]; exact Rat.le_refl

/-! ## Section 4. Zero-GCD Common-Denominator Kernel Certification of World-Record `C_e, C_2` -/

def WORLD_RECORD_RATE : Rat := (14512939 : Rat) / 25000000
def WORLD_RECORD_CE_CEIL : Rat := (104291441 : Rat) / 50000000
def WORLD_RECORD_C2_CEIL : Rat := (125266787 : Rat) / 50000000

def ZACH_2026_RATE : Rat := (580517 : Rat) / 1000000
def ZACH_2026_CE_CEIL : Rat := (208583067 : Rat) / 100000000
def ZACH_2026_C2_CEIL : Rat := (25053379476 : Rat) / 10000000000

def LCM36 : Nat := 144403552893600
def LCM_ODD25 : Nat := 96845140757687397075
def Q36_LIST : List Nat := [144403552893600, 72201776446800, 48134517631200, 36100888223400, 28880710578720, 24067258815600, 20629078984800, 18050444111700, 16044839210400, 14440355289360, 13127595717600, 12033629407800, 11107965607200, 10314539492400, 9626903526240, 9025222055850, 8494326640800, 8022419605200, 7600186994400, 7220177644680, 6876359661600, 6563797858800, 6278415343200, 6016814703900, 5776142115744, 5553982803600, 5348279736800, 5157269746200, 4979432858400, 4813451763120, 4658179125600, 4512611027925, 4375865239200, 4247163320400, 4125815796960, 4011209802600]
def QODD25_LIST : List Nat := [96845140757687397075, 32281713585895799025, 19369028151537479415, 13835020108241056725, 10760571195298599675, 8804103705244308825, 7449626212129799775, 6456342717179159805, 5696772985746317475, 5097112671457231425, 4611673369413685575, 4210658293812495525, 3873805630307495883, 3586857065099533225, 3339487612334048175, 3124036798635077325, 2934701235081436275, 2767004021648211345, 2617436236694253975, 2483208737376599925, 2362076603846034075, 2252212575760172025, 2152114239059719935, 2060534909738029725, 1976431444034436675]

def taylorSumNum (p q M : Nat) (Qlist : List Nat) : Nat → Nat
  | 0 => 0
  | k + 1 => taylorSumNum p q M Qlist k + Qlist.getD k 0 * p ^ (k + 1) * q ^ (M - (k + 1))

def log2SumNum (M : Nat) (Qlist : List Nat) : Nat → Nat
  | 0 => 0
  | k + 1 => log2SumNum M Qlist k + 2 * Qlist.getD k 0 * 3 ^ (2 * M - 1 - (2 * k + 1))

def WR_TAYLOR_NUM : Nat :=
  taylorSumNum 10487061 25000000 35 Q36_LIST 35 * (25000000 - 10487061) +
  Q36_LIST.getD 35 0 * 10487061 ^ 36

def WR_TAYLOR_DEN : Nat :=
  LCM36 * 25000000 ^ 35 * (25000000 - 10487061)

def WR_LOG2_NUM : Nat := log2SumNum 25 QODD25_LIST 25
def WR_LOG2_DEN : Nat := LCM_ODD25 * 3 ^ 49

theorem q36_mul_all : (List.range 36).all (fun j => decide (Q36_LIST.getD j 0 * (j + 1) = LCM36)) = true := by decide
theorem qOdd25_mul_all : (List.range 25).all (fun m => decide (QODD25_LIST.getD m 0 * (2 * m + 1) = LCM_ODD25)) = true := by decide

theorem check_wr_ce_nat :
    8 * WR_TAYLOR_NUM * (50000000 * 50000000) < (104291441 * 104291441) * WR_TAYLOR_DEN := by
  decide

theorem check_wr_c2_nat :
    8 * WR_TAYLOR_NUM * (50000000 * 50000000 * WR_LOG2_DEN) <
    (125266787 * 125266787 * WR_LOG2_NUM) * WR_TAYLOR_DEN := by
  decide

private theorem rat_mul_inv_pair {a b : Rat} (ha : a ≠ 0) (hb : b ≠ 0) :
    (a * b)⁻¹ = b⁻¹ * a⁻¹ := by
  have hab : a * b ≠ 0 := by intro e; exact ha (by
    have := congrArg (· * b⁻¹) e; rw [Rat.mul_assoc, Rat.mul_inv_cancel b hb, Rat.mul_one, Rat.zero_mul] at this; exact this)
  have hc : (a * b) * (b⁻¹ * a⁻¹) = 1 := by
    calc (a * b) * (b⁻¹ * a⁻¹) = a * (b * b⁻¹) * a⁻¹ := by grind
      _ = a * 1 * a⁻¹ := by rw [Rat.mul_inv_cancel b hb]
      _ = 1 := by rw [Rat.mul_one, Rat.mul_inv_cancel a ha]
  have hm := congrArg ((a * b)⁻¹ * ·) hc
  rw [← Rat.mul_assoc, Rat.inv_mul_cancel _ hab, Rat.one_mul, Rat.mul_one] at hm
  exact hm.symm

private theorem rat_pow_div_nat (p q : Nat) (hq : 0 < q) : ∀ k : Nat,
    ((p : Rat) / (q : Rat)) ^ k = ((p ^ k : Nat) : Rat) / ((q ^ k : Nat) : Rat)
  | 0 => by
    rw [Rat.pow_zero, Nat.pow_zero, Nat.pow_zero]; grind
  | k + 1 => by
    rw [Rat.pow_succ, rat_pow_div_nat p q hq k, Nat.pow_succ, Nat.pow_succ, Rat.natCast_mul, Rat.natCast_mul,
        Rat.div_def, Rat.div_def, Rat.div_def]
    have hq_ne : (q : Rat) ≠ 0 := Rat.ne_of_gt (rat_natCast_pos hq)
    have hqk_ne : ((q ^ k : Nat) : Rat) ≠ 0 := Rat.ne_of_gt (rat_natCast_pos (Nat.pow_pos hq))
    rw [rat_mul_inv_pair hqk_ne hq_ne]; grind

private theorem taylorSumNum_sound {p q L M : Nat} {Qlist : List Nat} (hq : 0 < q) (hL : 0 < L)
    (hmul : ∀ j, j < M → Qlist.getD j 0 * (j + 1) = L) :
    ∀ k, k ≤ M →
      ((taylorSumNum p q M Qlist k : Nat) : Rat) / ((L * q ^ M : Nat) : Rat) =
      negLogPartialRat ((p : Rat) / (q : Rat)) k
  | 0, _ => by simp [taylorSumNum, negLogPartialRat]; grind
  | k + 1, hk => by
    have ih := taylorSumNum_sound (p := p) hq hL hmul k (by omega)
    unfold taylorSumNum negLogPartialRat
    rw [Rat.natCast_add, Rat.div_def, Rat.add_mul, ← Rat.div_def, ih, ← Rat.div_def,
        rat_pow_div_nat p q hq (k + 1)]
    congr 1
    have hLmul : Qlist.getD k 0 * (k + 1) = L := hmul k (by omega)
    have hqpow : q ^ (k + 1) * q ^ (M - (k + 1)) = q ^ M := by
      rw [← Nat.pow_add]; congr 1; omega
    have hL_ne : (L : Rat) ≠ 0 := Rat.ne_of_gt (rat_natCast_pos hL)
    have hk_ne : ((k + 1 : Nat) : Rat) ≠ 0 := Rat.ne_of_gt (rat_natCast_pos (Nat.succ_pos k))
    have hqM_ne : ((q ^ M : Nat) : Rat) ≠ 0 := Rat.ne_of_gt (rat_natCast_pos (Nat.pow_pos hq))
    have hqk_ne : ((q ^ (k + 1) : Nat) : Rat) ≠ 0 := Rat.ne_of_gt (rat_natCast_pos (Nat.pow_pos hq))
    have hcastL : ((Qlist.getD k 0 : Nat) : Rat) * ((k + 1 : Nat) : Rat) = (L : Rat) := by
      rw [← Rat.natCast_mul, hLmul]
    have hcastQ : ((q ^ (k + 1) : Nat) : Rat) * ((q ^ (M - (k + 1)) : Nat) : Rat) = ((q ^ M : Nat) : Rat) := by
      rw [← Rat.natCast_mul, hqpow]
    have hcross : ((Qlist.getD k 0 * p ^ (k + 1) * q ^ (M - (k + 1)) : Nat) : Rat) *
        (((q ^ (k + 1) : Nat) : Rat) * ((k + 1 : Nat) : Rat)) =
        ((p ^ (k + 1) : Nat) : Rat) * ((L * q ^ M : Nat) : Rat) := by
      rw [Rat.natCast_mul, Rat.natCast_mul, Rat.natCast_mul]
      calc ((Qlist.getD k 0 : Nat) : Rat) * ((p ^ (k + 1) : Nat) : Rat) * ((q ^ (M - (k + 1)) : Nat) : Rat) *
            (((q ^ (k + 1) : Nat) : Rat) * ((k + 1 : Nat) : Rat))
          = ((p ^ (k + 1) : Nat) : Rat) *
            (((Qlist.getD k 0 : Nat) : Rat) * ((k + 1 : Nat) : Rat)) *
            (((q ^ (k + 1) : Nat) : Rat) * ((q ^ (M - (k + 1)) : Nat) : Rat)) := by grind
        _ = ((p ^ (k + 1) : Nat) : Rat) * (L : Rat) * ((q ^ M : Nat) : Rat) := by rw [hcastL, hcastQ]
        _ = ((p ^ (k + 1) : Nat) : Rat) * ((L : Rat) * ((q ^ M : Nat) : Rat)) := by grind
    rw [Rat.div_def, Rat.div_def, Rat.div_def, Rat.natCast_mul L (q ^ M), rat_mul_inv_pair hL_ne hqM_ne]
    have hc := congrArg (fun z => z * ((q ^ (k + 1) : Nat) : Rat)⁻¹ * ((k + 1 : Nat) : Rat)⁻¹ * ((q ^ M : Nat) : Rat)⁻¹ * (L : Rat)⁻¹) hcross
    have hiL := Rat.mul_inv_cancel (L : Rat) hL_ne
    have hik := Rat.mul_inv_cancel ((k + 1 : Nat) : Rat) hk_ne
    have hiqM := Rat.mul_inv_cancel ((q ^ M : Nat) : Rat) hqM_ne
    have hiqk := Rat.mul_inv_cancel ((q ^ (k + 1) : Nat) : Rat) hqk_ne
    rw [Rat.natCast_mul L (q ^ M)] at hc
    have hLside : ((Qlist.getD k 0 * p ^ (k + 1) * q ^ (M - (k + 1)) : Nat) : Rat) *
        (((q ^ (k + 1) : Nat) : Rat) * ((k + 1 : Nat) : Rat)) *
        ((q ^ (k + 1) : Nat) : Rat)⁻¹ * ((k + 1 : Nat) : Rat)⁻¹ * ((q ^ M : Nat) : Rat)⁻¹ * (L : Rat)⁻¹ =
        ((Qlist.getD k 0 * p ^ (k + 1) * q ^ (M - (k + 1)) : Nat) : Rat) * (((q ^ M : Nat) : Rat)⁻¹ * (L : Rat)⁻¹) := by
      calc _ = ((Qlist.getD k 0 * p ^ (k + 1) * q ^ (M - (k + 1)) : Nat) : Rat) *
            (((q ^ (k + 1) : Nat) : Rat) * ((q ^ (k + 1) : Nat) : Rat)⁻¹) *
            (((k + 1 : Nat) : Rat) * ((k + 1 : Nat) : Rat)⁻¹) *
            (((q ^ M : Nat) : Rat)⁻¹ * (L : Rat)⁻¹) := by grind
        _ = ((Qlist.getD k 0 * p ^ (k + 1) * q ^ (M - (k + 1)) : Nat) : Rat) * 1 * 1 *
            (((q ^ M : Nat) : Rat)⁻¹ * (L : Rat)⁻¹) := by rw [hiqk, hik]
        _ = _ := by rw [Rat.mul_one, Rat.mul_one]
    have hRside : ((p ^ (k + 1) : Nat) : Rat) * ((L : Rat) * ((q ^ M : Nat) : Rat)) *
        ((q ^ (k + 1) : Nat) : Rat)⁻¹ * ((k + 1 : Nat) : Rat)⁻¹ * ((q ^ M : Nat) : Rat)⁻¹ * (L : Rat)⁻¹ =
        ((p ^ (k + 1) : Nat) : Rat) * ((q ^ (k + 1) : Nat) : Rat)⁻¹ * ((k + 1 : Nat) : Rat)⁻¹ := by
      calc _ = ((p ^ (k + 1) : Nat) : Rat) * ((q ^ (k + 1) : Nat) : Rat)⁻¹ * ((k + 1 : Nat) : Rat)⁻¹ *
            ((L : Rat) * (L : Rat)⁻¹) * (((q ^ M : Nat) : Rat) * ((q ^ M : Nat) : Rat)⁻¹) := by grind
        _ = ((p ^ (k + 1) : Nat) : Rat) * ((q ^ (k + 1) : Nat) : Rat)⁻¹ * ((k + 1 : Nat) : Rat)⁻¹ * 1 * 1 := by rw [hiL, hiqM]
        _ = _ := by rw [Rat.mul_one, Rat.mul_one]
    rwa [hLside, hRside] at hc

private theorem log2SumNum_sound {L M : Nat} {Qlist : List Nat} (hL : 0 < L)
    (hmul : ∀ m, m < M → Qlist.getD m 0 * (2 * m + 1) = L) :
    ∀ k, k ≤ M →
      ((log2SumNum M Qlist k : Nat) : Rat) / ((L * 3 ^ (2 * M - 1) : Nat) : Rat) =
      arctanhLog2LowerRat k
  | 0, _ => by simp [log2SumNum, arctanhLog2LowerRat]; grind
  | k + 1, hk => by
    have ih := log2SumNum_sound hL hmul k (by omega)
    unfold log2SumNum arctanhLog2LowerRat
    rw [Rat.natCast_add, Rat.div_def, Rat.add_mul, ← Rat.div_def, ih, ← Rat.div_def]
    congr 1
    have hLmul : Qlist.getD k 0 * (2 * k + 1) = L := hmul k (by omega)
    have h3pow : 3 ^ (2 * k + 1) * 3 ^ (2 * M - 1 - (2 * k + 1)) = 3 ^ (2 * M - 1) := by
      rw [← Nat.pow_add]; congr 1; omega
    have hden_ne : (((2 * k + 1) * 3 ^ (2 * k + 1) : Nat) : Rat) ≠ 0 :=
      Rat.ne_of_gt (rat_natCast_pos (Nat.mul_pos (by omega) (Nat.pow_pos (by decide))))
    have hcastL : ((Qlist.getD k 0 : Nat) : Rat) * ((2 * k + 1 : Nat) : Rat) = (L : Rat) := by
      rw [← Rat.natCast_mul, hLmul]
    have hcast3 : ((3 ^ (2 * k + 1) : Nat) : Rat) * ((3 ^ (2 * M - 1 - (2 * k + 1)) : Nat) : Rat) = ((3 ^ (2 * M - 1) : Nat) : Rat) := by
      rw [← Rat.natCast_mul, h3pow]
    have hcross : ((2 * Qlist.getD k 0 * 3 ^ (2 * M - 1 - (2 * k + 1)) : Nat) : Rat) *
        (((2 * k + 1) * 3 ^ (2 * k + 1) : Nat) : Rat) =
        (2 : Rat) * ((L * 3 ^ (2 * M - 1) : Nat) : Rat) := by
      rw [Rat.natCast_mul, Rat.natCast_mul, Rat.natCast_mul, Rat.natCast_mul]
      calc (2 : Rat) * ((Qlist.getD k 0 : Nat) : Rat) * ((3 ^ (2 * M - 1 - (2 * k + 1)) : Nat) : Rat) *
            (((2 * k + 1 : Nat) : Rat) * ((3 ^ (2 * k + 1) : Nat) : Rat))
          = (2 : Rat) * (((Qlist.getD k 0 : Nat) : Rat) * ((2 * k + 1 : Nat) : Rat)) *
            (((3 ^ (2 * k + 1) : Nat) : Rat) * ((3 ^ (2 * M - 1 - (2 * k + 1)) : Nat) : Rat)) := by grind
        _ = (2 : Rat) * (L : Rat) * ((3 ^ (2 * M - 1) : Nat) : Rat) := by rw [hcastL, hcast3]
        _ = (2 : Rat) * ((L : Rat) * ((3 ^ (2 * M - 1) : Nat) : Rat)) := by grind
    have hden_tot_ne : ((L * 3 ^ (2 * M - 1) : Nat) : Rat) ≠ 0 :=
      Rat.ne_of_gt (rat_natCast_pos (Nat.mul_pos hL (Nat.pow_pos (by decide))))
    rw [Rat.div_def, Rat.div_def]
    have hc := congrArg (fun z => z * (((2 * k + 1) * 3 ^ (2 * k + 1) : Nat) : Rat)⁻¹ * ((L * 3 ^ (2 * M - 1) : Nat) : Rat)⁻¹) hcross
    have hi1 := Rat.mul_inv_cancel _ hden_ne
    have hi2 := Rat.mul_inv_cancel _ hden_tot_ne
    have hLside : ((2 * Qlist.getD k 0 * 3 ^ (2 * M - 1 - (2 * k + 1)) : Nat) : Rat) *
        (((2 * k + 1) * 3 ^ (2 * k + 1) : Nat) : Rat) *
        (((2 * k + 1) * 3 ^ (2 * k + 1) : Nat) : Rat)⁻¹ * ((L * 3 ^ (2 * M - 1) : Nat) : Rat)⁻¹ =
        ((2 * Qlist.getD k 0 * 3 ^ (2 * M - 1 - (2 * k + 1)) : Nat) : Rat) * ((L * 3 ^ (2 * M - 1) : Nat) : Rat)⁻¹ := by
      calc _ = ((2 * Qlist.getD k 0 * 3 ^ (2 * M - 1 - (2 * k + 1)) : Nat) : Rat) *
            ((((2 * k + 1) * 3 ^ (2 * k + 1) : Nat) : Rat) * (((2 * k + 1) * 3 ^ (2 * k + 1) : Nat) : Rat)⁻¹) *
            ((L * 3 ^ (2 * M - 1) : Nat) : Rat)⁻¹ := by grind
        _ = ((2 * Qlist.getD k 0 * 3 ^ (2 * M - 1 - (2 * k + 1)) : Nat) : Rat) * 1 * ((L * 3 ^ (2 * M - 1) : Nat) : Rat)⁻¹ := by rw [hi1]
        _ = _ := by rw [Rat.mul_one]
    have hRside : (2 : Rat) * ((L * 3 ^ (2 * M - 1) : Nat) : Rat) *
        (((2 * k + 1) * 3 ^ (2 * k + 1) : Nat) : Rat)⁻¹ * ((L * 3 ^ (2 * M - 1) : Nat) : Rat)⁻¹ =
        (2 : Rat) * (((2 * k + 1) * 3 ^ (2 * k + 1) : Nat) : Rat)⁻¹ := by
      calc _ = (2 : Rat) * (((2 * k + 1) * 3 ^ (2 * k + 1) : Nat) : Rat)⁻¹ *
            (((L * 3 ^ (2 * M - 1) : Nat) : Rat) * ((L * 3 ^ (2 * M - 1) : Nat) : Rat)⁻¹) := by grind
        _ = (2 : Rat) * (((2 * k + 1) * 3 ^ (2 * k + 1) : Nat) : Rat)⁻¹ * 1 := by rw [hi2]
        _ = _ := by rw [Rat.mul_one]
    rwa [hLside, hRside] at hc

private theorem rat_alg_cancel1 {a b c : Rat} (hb : b ≠ 0) :
    a * b * (b⁻¹ * c) = a * c := by
  have hi := Rat.mul_inv_cancel b hb
  calc a * b * (b⁻¹ * c) = a * (b * b⁻¹) * c := by grind
    _ = a * 1 * c := by rw [hi]
    _ = a * c := by rw [Rat.mul_one]

private theorem rat_alg_cross_rem {a b c d e f : Rat} :
    a * b * (c * (d * (e * f))) = b * (a * d) * (c * f) * e := by grind

private theorem rat_alg_cross_rem_rhs {b l q e : Rat} :
    b * l * q * e = b * (l * q * e) := by grind

private theorem rat_alg_cancel_L {a b c d : Rat} (hb : b ≠ 0) (hc : c ≠ 0) :
    a * (b * c) * b⁻¹ * c⁻¹ * d = a * d := by
  have hi1 := Rat.mul_inv_cancel b hb
  have hi2 := Rat.mul_inv_cancel c hc
  calc a * (b * c) * b⁻¹ * c⁻¹ * d = a * (b * b⁻¹) * (c * c⁻¹) * d := by grind
    _ = a * 1 * 1 * d := by rw [hi1, hi2]
    _ = a * d := by rw [Rat.mul_one, Rat.mul_one]

private theorem rat_alg_cancel_R {a b c d : Rat} (hb : b ≠ 0) :
    a * b * c * d * b⁻¹ = a * c * d := by
  have hi := Rat.mul_inv_cancel b hb
  calc a * b * c * d * b⁻¹ = a * c * d * (b * b⁻¹) := by grind
    _ = a * c * d * 1 := by rw [hi]
    _ = a * c * d := by rw [Rat.mul_one]

private theorem rat_alg_ce_step {a b c d : Rat} (h : (8 : Rat) * a * b⁻¹ < c * c * (d * d)⁻¹) :
    (8 : Rat) * (a * b⁻¹) < c * d⁻¹ * (c * d⁻¹) := by
  have hd : d ≠ 0 → (d * d)⁻¹ = d⁻¹ * d⁻¹ := fun hne => rat_mul_inv_pair hne hne
  by_cases h0 : d = 0
  · subst h0; simp only [Rat.mul_zero, Rat.inv_zero] at h ⊢; grind
  · rw [hd h0] at h; grind

private theorem rat_alg_c2_step {a b c d n l : Rat}
    (h : (8 : Rat) * a * b⁻¹ < c * c * n * (l⁻¹ * (d⁻¹ * d⁻¹))) :
    (8 : Rat) * (a * b⁻¹) < c * d⁻¹ * (c * d⁻¹) * (n * l⁻¹) := by grind

theorem wr_taylor_eq :
    (WR_TAYLOR_NUM : Rat) / (WR_TAYLOR_DEN : Rat) =
    taylorNegLogUpperRat (1 - WORLD_RECORD_RATE) 35 := by
  have hv_eq : 1 - WORLD_RECORD_RATE = ((10487061 : Nat) : Rat) / ((25000000 : Nat) : Rat) := by
    unfold WORLD_RECORD_RATE; grind
  rw [hv_eq]
  unfold taylorNegLogUpperRat WR_TAYLOR_NUM WR_TAYLOR_DEN
  have hmul : ∀ j, j < 35 → Q36_LIST.getD j 0 * (j + 1) = LCM36 := fun j hj => by
    have h := (List.all_eq_true.mp q36_mul_all) j (List.mem_range.mpr (by omega))
    simp only [decide_eq_true_eq] at h; exact h
  have hL36 : Q36_LIST.getD 35 0 * 36 = LCM36 := by
    have h := (List.all_eq_true.mp q36_mul_all) 35 (List.mem_range.mpr (by decide))
    simp only [decide_eq_true_eq] at h; exact h
  have hLpos : 0 < LCM36 := by unfold LCM36; decide
  have hsum := taylorSumNum_sound (p := 10487061) (q := 25000000) (L := LCM36) (M := 35)
    (by decide) hLpos hmul 35 (Nat.le_refl 35)
  rw [Rat.natCast_add, Rat.div_def, Rat.add_mul, ← Rat.div_def, ← Rat.div_def]
  congr 1
  · rw [← hsum]
    have hd1 : ((LCM36 * 25000000 ^ 35 : Nat) : Rat) ≠ 0 :=
      Rat.ne_of_gt (rat_natCast_pos (Nat.mul_pos hLpos (Nat.pow_pos (by decide))))
    have hd2 : ((25000000 - 10487061 : Nat) : Rat) ≠ 0 := by decide
    rw [Rat.natCast_mul, Rat.natCast_mul (LCM36 * 25000000 ^ 35), Rat.div_def, Rat.div_def,
        rat_mul_inv_pair hd1 hd2]
    exact rat_alg_cancel1 hd2
  · rw [rat_pow_div_nat 10487061 25000000 (by decide) 36]
    have hcastL36 : ((Q36_LIST.getD 35 0 : Nat) : Rat) * (36 : Rat) = (LCM36 : Rat) := by
      have h0 : ((Q36_LIST.getD 35 0 : Nat) : Rat) * ((36 : Nat) : Rat) = (LCM36 : Rat) := by rw [← Rat.natCast_mul, hL36]
      exact h0
    have h1v : (1 : Rat) - ((10487061 : Nat) : Rat) / ((25000000 : Nat) : Rat) =
        ((25000000 - 10487061 : Nat) : Rat) / ((25000000 : Nat) : Rat) := by grind
    rw [h1v]
    have hden_ne1 : ((LCM36 * 25000000 ^ 35 * (25000000 - 10487061) : Nat) : Rat) ≠ 0 :=
      Rat.ne_of_gt (rat_natCast_pos (Nat.mul_pos (Nat.mul_pos hLpos (Nat.pow_pos (by decide))) (by decide)))
    have hq36_ne : ((25000000 ^ 36 : Nat) : Rat) ≠ 0 :=
      Rat.ne_of_gt (rat_natCast_pos (Nat.pow_pos (by decide)))
    have hfac_ne : ((36 : Rat) * (((25000000 - 10487061 : Nat) : Rat) / ((25000000 : Nat) : Rat))) ≠ 0 := by grind
    have hcross : ((Q36_LIST.getD 35 0 * 10487061 ^ 36 : Nat) : Rat) *
        (((25000000 ^ 36 : Nat) : Rat) * ((36 : Rat) * (((25000000 - 10487061 : Nat) : Rat) / ((25000000 : Nat) : Rat)))) =
        ((10487061 ^ 36 : Nat) : Rat) * ((LCM36 * 25000000 ^ 35 * (25000000 - 10487061) : Nat) : Rat) := by
      have hq36_split : ((25000000 ^ 36 : Nat) : Rat) * (((25000000 : Nat) : Rat)⁻¹) = ((25000000 ^ 35 : Nat) : Rat) := by
        rw [Nat.pow_succ, Rat.natCast_mul, Rat.mul_assoc, Rat.mul_inv_cancel _ (by decide), Rat.mul_one]
      rw [Rat.natCast_mul, Rat.natCast_mul, Rat.natCast_mul, Rat.div_def]
      rw [rat_alg_cross_rem, hcastL36, hq36_split, rat_alg_cross_rem_rhs]
    rw [Rat.div_def, Rat.div_def, Rat.div_def]
    have hc := congrArg (fun z => z * ((25000000 ^ 36 : Nat) : Rat)⁻¹ *
        ((36 : Rat) * (((25000000 - 10487061 : Nat) : Rat) / ((25000000 : Nat) : Rat)))⁻¹ *
        ((LCM36 * 25000000 ^ 35 * (25000000 - 10487061) : Nat) : Rat)⁻¹) hcross
    have hLside := rat_alg_cancel_L hq36_ne hfac_ne
      (a := ((Q36_LIST.getD 35 0 * 10487061 ^ 36 : Nat) : Rat))
      (d := ((LCM36 * 25000000 ^ 35 * (25000000 - 10487061) : Nat) : Rat)⁻¹)
    have hRside := rat_alg_cancel_R hden_ne1
      (a := ((10487061 ^ 36 : Nat) : Rat))
      (c := ((25000000 ^ 36 : Nat) : Rat)⁻¹)
      (d := ((36 : Rat) * (((25000000 - 10487061 : Nat) : Rat) / ((25000000 : Nat) : Rat)))⁻¹)
    have h36 : ((35 + 1 : Nat) : Rat) = (36 : Rat) := by decide
    rw [h36]
    rwa [hLside, hRside] at hc

private theorem wr_log2_eq :
    (WR_LOG2_NUM : Rat) / (WR_LOG2_DEN : Rat) = arctanhLog2LowerRat 25 := by
  unfold WR_LOG2_NUM WR_LOG2_DEN
  have hmul : ∀ m, m < 25 → QODD25_LIST.getD m 0 * (2 * m + 1) = LCM_ODD25 := fun m hm => by
    have h := (List.all_eq_true.mp qOdd25_mul_all) m (List.mem_range.mpr hm)
    simp only [decide_eq_true_eq] at h; exact h
  exact log2SumNum_sound (L := LCM_ODD25) (M := 25) (by unfold LCM_ODD25; decide) hmul 25 (Nat.le_refl 25)

/-- **Master Theorem (`world_record_behrend_constants_certified`)**:
    100% Lean 4.35.0 kernel-certified proof that `WORLD_RECORD_RATE = 14512939/25000000 = 0.58051756`
    implies:
      - `8 * taylorNegLogUpperRat (1 - WORLD_RECORD_RATE) 35 < WORLD_RECORD_CE_CEIL^2` (`C_e < 2.08582882`),
      - `8 * taylorNegLogUpperRat (1 - WORLD_RECORD_RATE) 35 < WORLD_RECORD_C2_CEIL^2 * arctanhLog2LowerRat 25` (`C_2 < 2.50533574`),
    strictly beating ZachL111 (2026) (`0.580517`, `2.08583067`, `2.5053379476`) on ALL THREE metrics! -/
theorem world_record_behrend_constants_certified :
    ZACH_2026_RATE < WORLD_RECORD_RATE ∧
    WORLD_RECORD_CE_CEIL < ZACH_2026_CE_CEIL ∧
    WORLD_RECORD_C2_CEIL < ZACH_2026_C2_CEIL ∧
    8 * taylorNegLogUpperRat (1 - WORLD_RECORD_RATE) 35 < WORLD_RECORD_CE_CEIL * WORLD_RECORD_CE_CEIL ∧
    8 * taylorNegLogUpperRat (1 - WORLD_RECORD_RATE) 35 <
      (WORLD_RECORD_C2_CEIL * WORLD_RECORD_C2_CEIL) * arctanhLog2LowerRat 25 := by
  have hTD_pos : 0 < WR_TAYLOR_DEN := by unfold WR_TAYLOR_DEN LCM36; decide
  have hLD_pos : 0 < WR_LOG2_DEN := by unfold WR_LOG2_DEN LCM_ODD25; decide
  refine ⟨by unfold ZACH_2026_RATE WORLD_RECORD_RATE; grind,
          by unfold WORLD_RECORD_CE_CEIL ZACH_2026_CE_CEIL; grind,
          by unfold WORLD_RECORD_C2_CEIL ZACH_2026_C2_CEIL; grind,
          ?_, ?_⟩
  · rw [← wr_taylor_eq]
    have hlt := rat_div_lt_of_mul (a := 8 * WR_TAYLOR_NUM) (b := WR_TAYLOR_DEN)
      (c := 104291441 * 104291441) (d := 50000000 * 50000000) hTD_pos (by decide) check_wr_ce_nat
    unfold WORLD_RECORD_CE_CEIL
    simp only [Rat.natCast_mul] at hlt
    rw [Rat.div_def, Rat.div_def] at hlt
    rw [Rat.div_def]
    exact rat_alg_ce_step hlt
  · rw [← wr_taylor_eq, ← wr_log2_eq]
    have hlt := rat_div_lt_of_mul (a := 8 * WR_TAYLOR_NUM) (b := WR_TAYLOR_DEN)
      (c := 125266787 * 125266787 * WR_LOG2_NUM) (d := 50000000 * 50000000 * WR_LOG2_DEN)
      hTD_pos (Nat.mul_pos (by decide) hLD_pos) check_wr_c2_nat
    unfold WORLD_RECORD_C2_CEIL
    simp only [Rat.natCast_mul] at hlt
    have h50_ne : ((50000000 : Nat) : Rat) ≠ 0 := by decide
    have hLD_ne : (WR_LOG2_DEN : Rat) ≠ 0 := Rat.ne_of_gt (rat_natCast_pos hLD_pos)
    have h50sq_ne : ((50000000 : Nat) : Rat) * ((50000000 : Nat) : Rat) ≠ 0 := by grind
    rw [Rat.div_def, Rat.div_def, rat_mul_inv_pair h50sq_ne hLD_ne, rat_mul_inv_pair h50_ne h50_ne] at hlt
    rw [Rat.div_def, Rat.div_def, Rat.div_def]
    exact rat_alg_c2_step hlt

/-- **Master Theorem (`K16_world_record_mixed_tier_exclusion`)**:
    Instantiates Arbitrary Mixed-Tier Lemma 2 directly on our verified `K16WorldRecordSpec`
    for ANY depth `d ≥ 1`, ANY tier-selection rule, and ANY mixed triple of tiers `(k1, k2, k3)`! -/
theorem K16_world_record_mixed_tier_exclusion (chooseTier : R → Nat → Nat)
    (d : Nat) (hd : 1 ≤ d)
    (z1 z2 z3 : R) (k1 k2 k3 : Nat) (σ1 σ2 σ3 : Int)
    (x1 x2 x3 : Fin d → R)
    (hU : (z1 + R.ofInt σ1 * R.ofRat (K16WorldRecordSpec.tOf k1)) +
          (z2 + R.ofInt σ2 * R.ofRat (K16WorldRecordSpec.tOf k2)) +
          (z3 + R.ofInt σ3 * R.ofRat (K16WorldRecordSpec.tOf k3)) = 0)
    (hdl : 0 ≤ R.ofInt σ1 * R.ofRat (K16WorldRecordSpec.lOf k1) +
               R.ofInt σ2 * R.ofRat (K16WorldRecordSpec.lOf k2) +
               R.ofInt σ3 * R.ofRat (K16WorldRecordSpec.lOf k3))
    (hsdl : (R.ofRat (K16WorldRecordSpec.slopeOf k1) * z1 + R.ofInt σ1 * R.ofRat (K16WorldRecordSpec.lOf k1)) +
            (R.ofRat (K16WorldRecordSpec.slopeOf k2) * z2 + R.ofInt σ2 * R.ofRat (K16WorldRecordSpec.lOf k2)) +
            (R.ofRat (K16WorldRecordSpec.slopeOf k3) * z3 + R.ofInt σ3 * R.ofRat (K16WorldRecordSpec.lOf k3)) ≤ 0)
    (h1 : InMultiTierTower K16WorldRecordSpec chooseTier d z1 k1 σ1 x1)
    (h2 : InMultiTierTower K16WorldRecordSpec chooseTier d z2 k2 σ2 x2)
    (h3 : InMultiTierTower K16WorldRecordSpec chooseTier d z3 k3 σ3 x3)
    (hsum : ∀ j : Fin d, ModOneEq (x1 j + x2 j + x3 j) (R.ofRat ((1 : Rat) / 2))) :
    False :=
  multitier_lemma2_mixed_triple_exclusion K16WorldRecordSpec chooseTier d hd
    z1 z2 z3 k1 k2 k3 σ1 σ2 σ3 x1 x2 x3 hU hdl hsdl h1 h2 h3 hsum

end MultiTier4c
