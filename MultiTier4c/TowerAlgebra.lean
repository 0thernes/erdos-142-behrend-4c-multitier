-- SPDX-License-Identifier: Apache-2.0
module
public import MultiTier4c.RealBase

/-!
# Arbitrary K-Tier Signed-Displacement Torus Tower Algebra (`MultiTier4c/TowerAlgebra.lean`)

Author: Alexander Stephen Donahue (ORCID: 0009-0006-8168-9648)
Affiliation: Independent Researcher, Spokane, Washington
License: Apache-2.0
Toolchain: leanprover/lean4:v4.35.0 (ZERO Mathlib)

Generalizes the 2-state (`K = 1`) signed-displacement torus tower to an ARBITRARY
`K`-tier (`K + 1`-state) signed-displacement tower over the Cauchy-complete reals `R`.
Proves unconditionally for EVERY `K : Nat` and EVERY valid parameter tuple `(W, G, T, R)`:
  1. `multitier_displacement_identity`: `2 W Y + G U = 2 W y + G z` across ALL tiers `0..K` and ALL `σ : Int`.
  2. `multitier_active_branch_range`: BOTH direct (`σ' = 1`) and reflected (`σ' = -2`) active branches
     map `z'` strictly into the identical normalized interval `(-W/3, 2W/3)` for EVERY tier `k' ∈ 1..K`.
  3. `multitier_lemma2_mixed_triple_exclusion`: Arbitrary Mixed-Tier Lemma 2 — for ANY 3 states
     `(z_j, k_j, σ_j)` (with arbitrary DIFFERENT tiers `k_1, k_2, k_3 ∈ 0..K`!) satisfying
     `∑ U_j = 0`, `∑ σ_j ℓ_{k_j} ≥ 0`, `∑ (s_j + σ_j ℓ_{k_j}) ≤ 0`, NO triple of points at ANY depth `d ≥ 1`
     can sum to the vector of halves `τ = (1/2, ..., 1/2) (mod 1)`.
  4. `multitier_corollary3_reflected_triple_excluded`: Common-tier reflected-triple carry exclusion
     (`Y_1 + Y_3 - 2 Y_2 = -1` with branch pattern direct, reflected, direct is impossible at every depth `d ≥ 2`).
  5. `multitier_height_square_defect`: Exact quadratic defect identity and uniform positive gain `> 46/100`
     under `m = +1` carry across all `K` tiers.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

@[expose] public section

namespace MultiTier4c

/-! ## Section 1. Arbitrary K-Tier Parameter Specification -/

structure TierSpec where
  K : Nat
  W : Rat
  G : Rat
  T_arr : Fin K → Rat
  R_arr : Fin K → Rat
  hW : 0 < W
  hG : G < 0
  hT_pos : ∀ k : Fin K, 0 < T_arr k
  hR_nn : ∀ k : Fin K, 0 ≤ R_arr k
  hL_lt : ∀ k : Fin K, -G * T_arr k / (2 * W) < (1 : Rat) / 100
  hSign : ∀ k : Fin K, R_arr k * W / 3 + (-G * T_arr k / (2 * W)) < T_arr k
  hWin : ∀ k : Fin K, (T_arr k - G * ((5 : Rat) / 8)) / (2 * W) < (1 : Rat) / 10
  hEnc : ((-3 : Rat) / 8) < -W / 3 - (1 : Rat) / 8 ∧ 2 * W / 3 + (1 : Rat) / 8 < (5 : Rat) / 8
  hSlopePos : ∀ k : Fin K, 0 < (1 - R_arr k) + G / (2 * W)

def TierSpec.tOf (S : TierSpec) (k : Nat) : Rat :=
  if hk : 0 < k ∧ k ≤ S.K then S.T_arr ⟨k - 1, by omega⟩ else 0

def TierSpec.rOf (S : TierSpec) (k : Nat) : Rat :=
  if hk : 0 < k ∧ k ≤ S.K then S.R_arr ⟨k - 1, by omega⟩ else 0

def TierSpec.lOf (S : TierSpec) (k : Nat) : Rat :=
  -S.G * S.tOf k / (2 * S.W)

def TierSpec.slopeOf (S : TierSpec) (k : Nat) : Rat :=
  1 - S.rOf k

theorem TierSpec.tOf_zero (S : TierSpec) : S.tOf 0 = 0 := by unfold TierSpec.tOf; simp
theorem TierSpec.rOf_zero (S : TierSpec) : S.rOf 0 = 0 := by unfold TierSpec.rOf; simp
theorem TierSpec.lOf_zero (S : TierSpec) : S.lOf 0 = 0 := by
  unfold TierSpec.lOf; rw [S.tOf_zero]; grind
theorem TierSpec.slopeOf_zero (S : TierSpec) : S.slopeOf 0 = 1 := by
  unfold TierSpec.slopeOf; rw [S.rOf_zero]; grind

theorem TierSpec.twoW_ne_zero (S : TierSpec) : (2 * S.W : Rat) ≠ 0 := by
  have := S.hW; grind

theorem TierSpec.twoW_lOf_add_G_tOf (S : TierSpec) (k : Nat) :
    2 * S.W * S.lOf k + S.G * S.tOf k = 0 := by
  unfold TierSpec.lOf
  have hne := S.twoW_ne_zero
  rw [Rat.div_def, ← Rat.mul_assoc, Rat.mul_comm (2 * S.W) (-S.G * S.tOf k),
      Rat.mul_assoc, Rat.mul_inv_cancel _ hne, Rat.mul_one]
  grind

theorem TierSpec.lOf_nonneg (S : TierSpec) (k : Nat) : 0 ≤ S.lOf k := by
  unfold TierSpec.lOf
  by_cases hk : 0 < k ∧ k ≤ S.K
  · have ht : 0 < S.tOf k := by unfold TierSpec.tOf; simp only [hk]; exact S.hT_pos ⟨k - 1, by omega⟩
    have hW := S.hW; have hG := S.hG
    exact Rat.le_of_lt (rat_div_pos (Rat.mul_pos (by grind : 0 < -S.G) ht) (by grind))
  · have ht0 : S.tOf k = 0 := by unfold TierSpec.tOf; simp [hk]
    rw [ht0]; grind

theorem TierSpec.lOf_lt_1_100 (S : TierSpec) (k : Nat) : S.lOf k < (1 : Rat) / 100 := by
  unfold TierSpec.lOf
  by_cases hk : 0 < k ∧ k ≤ S.K
  · have ht : S.tOf k = S.T_arr ⟨k - 1, by omega⟩ := by unfold TierSpec.tOf; simp [hk]
    rw [ht]; exact S.hL_lt ⟨k - 1, by omega⟩
  · have ht0 : S.tOf k = 0 := by unfold TierSpec.tOf; simp [hk]
    rw [ht0]; grind

theorem TierSpec.rOf_nonneg (S : TierSpec) (k : Nat) : 0 ≤ S.rOf k := by
  unfold TierSpec.rOf
  by_cases hk : 0 < k ∧ k ≤ S.K
  · simp only [hk]; exact S.hR_nn ⟨k - 1, by omega⟩
  · simp [hk]

theorem TierSpec.sign_ineq_pos (S : TierSpec) {k : Nat} (hk1 : 0 < k) (hk2 : k ≤ S.K) :
    S.rOf k * S.W / 3 + S.lOf k < S.tOf k := by
  have hk : 0 < k ∧ k ≤ S.K := ⟨hk1, hk2⟩
  unfold TierSpec.lOf TierSpec.rOf TierSpec.tOf
  simp only [hk]
  exact S.hSign ⟨k - 1, by omega⟩

/-! ## Section 2. Exact Multi-Tier Displacement Identity & Active Range Enclosure -/

/-- **Theorem 1 (Exact Multi-Tier Displacement Identity)**:
    For EVERY tier `k : Nat` (`0..K`), EVERY signed flag `σ : Int`, and EVERY reals `Y, z : R`,
    setting `y = Y - σ ℓ_k` and `U = z + σ t_k` obeys `2 W Y + G U = 2 W y + G z`. -/
theorem multitier_displacement_identity (S : TierSpec) (k : Nat) (σ : Int) (Y z : R) :
    let y : R := Y - R.ofInt σ * R.ofRat (S.lOf k)
    let U : R := z + R.ofInt σ * R.ofRat (S.tOf k)
    R.ofRat (2 * S.W) * Y + R.ofRat S.G * U = R.ofRat (2 * S.W) * y + R.ofRat S.G * z := by
  intro y U; dsimp only [y, U]
  have h0 := S.twoW_lOf_add_G_tOf k
  induction Y using Quotient.ind with | _ aY =>
  induction z using Quotient.ind with | _ az =>
  apply Quotient.sound; intro m; refine ⟨0, fun n _ => ?_⟩
  change (((2 * S.W) * aY.seq n + S.G * (az.seq n + (σ : Rat) * S.tOf k)) -
    ((2 * S.W) * (aY.seq n + -((σ : Rat) * S.lOf k)) + S.G * az.seq n)).abs ≤ invNat m
  have heq : ((2 * S.W) * aY.seq n + S.G * (az.seq n + (σ : Rat) * S.tOf k)) -
    ((2 * S.W) * (aY.seq n + -((σ : Rat) * S.lOf k)) + S.G * az.seq n) =
    (σ : Rat) * (2 * S.W * S.lOf k + S.G * S.tOf k) := by grind
  rw [heq, h0, Rat.mul_zero, rat_abs_zero]; exact invNat_nonneg m

/-- **Theorem 2 (Multi-Tier Active Branch Identical Normalized Range `(-W/3, 2W/3)`)**:
    For ANY active tier `k' ∈ 1..K`, setting `p = (t_{k'} - G z)/(2 W)` (so `G z + 2 W p = t_{k'}`):
    - Direct branch (`p < y < 1/2 + p`, `σ' = 1`): `z' = U' - t_{k'} ∈ (-W/3, 2 W/3)`.
    - Reflected branch (`1/2 + p < y < 3/4 + p`, `σ' = -2`): `z' = U' + 2 t_{k'} ∈ (-W/3, 2 W/3)`. -/
theorem multitier_active_branch_range (S : TierSpec) (k k' : Nat) (σ : Int) (Y z p : R)
    (hp_eq : R.ofRat S.G * z + R.ofRat (2 * S.W) * p = R.ofRat (S.tOf k')) :
    let y : R := Y - R.ofInt σ * R.ofRat (S.lOf k)
    let U : R := z + R.ofInt σ * R.ofRat (S.tOf k)
    let U_dir : R := R.ofRat (2 * S.W) * (Y - R.ofRat ((1 : Rat) / 6)) + R.ofRat S.G * U
    let U_ref : R := R.ofRat (-2) * (R.ofRat (2 * S.W) * (Y - R.ofRat ((2 : Rat) / 3)) + R.ofRat S.G * U)
    ((p < y ∧ y < R.ofRat ((1 : Rat) / 2) + p) →
      R.ofRat (-S.W / 3) < U_dir - R.ofRat (S.tOf k') ∧
      U_dir - R.ofRat (S.tOf k') < R.ofRat (2 * S.W / 3)) ∧
    ((R.ofRat ((1 : Rat) / 2) + p < y ∧ y < R.ofRat ((3 : Rat) / 4) + p) →
      R.ofRat (-S.W / 3) < U_ref - R.ofInt (-2) * R.ofRat (S.tOf k') ∧
      U_ref - R.ofInt (-2) * R.ofRat (S.tOf k') < R.ofRat (2 * S.W / 3)) := by
  intro y U U_dir U_ref
  have hdisp : R.ofRat (2 * S.W) * Y + R.ofRat S.G * U = R.ofRat (2 * S.W) * y + R.ofRat S.G * z :=
    multitier_displacement_identity S k σ Y z
  have h2W_pos : (0 : R) < R.ofRat (2 * S.W) := (R.ofRat_lt_iff 0 (2 * S.W)).mpr (by have := S.hW; grind)
  have h4W_pos : (0 : R) < R.ofRat (4 * S.W) := (R.ofRat_lt_iff 0 (4 * S.W)).mpr (by have := S.hW; grind)
  constructor
  · rintro ⟨hpy, hyp⟩
    have hUdir : U_dir - R.ofRat (S.tOf k') = R.ofRat (2 * S.W) * (y - p) - R.ofRat (S.W / 3) := by
      dsimp only [U_dir]
      have h1 : R.ofRat (2 * S.W) * (Y - R.ofRat ((1 : Rat) / 6)) + R.ofRat S.G * U =
          (R.ofRat (2 * S.W) * Y + R.ofRat S.G * U) - R.ofRat (S.W / 3) := by
        rw [R.mul_sub, ← R.ofRat_mul, show (2 * S.W) * ((1 : Rat) / 6) = S.W / 3 by grind]
        rw [R.sub_eq_add_neg, R.sub_eq_add_neg, R.add_assoc, R.add_comm (-(R.ofRat (S.W / 3))), ← R.add_assoc]
      rw [h1, hdisp, ← hp_eq]
      induction y using Quotient.ind with | _ ay =>
      induction z using Quotient.ind with | _ az =>
      induction p using Quotient.ind with | _ ap =>
      apply Quotient.sound; intro m; refine ⟨0, fun n _ => ?_⟩
      change ((((2 * S.W) * ay.seq n + S.G * az.seq n + -(S.W / 3)) + -(S.G * az.seq n + (2 * S.W) * ap.seq n)) -
        ((2 * S.W) * (ay.seq n + -ap.seq n) + -(S.W / 3))).abs ≤ invNat m
      have h0 : (((2 * S.W) * ay.seq n + S.G * az.seq n + -(S.W / 3)) + -(S.G * az.seq n + (2 * S.W) * ap.seq n)) -
        ((2 * S.W) * (ay.seq n + -ap.seq n) + -(S.W / 3)) = 0 := by grind
      rw [h0, rat_abs_zero]; exact invNat_nonneg m
    rw [hUdir]
    have hd_pos : 0 < y - p := (R.lt_iff_sub_pos p y).mp hpy
    have hd_lt : y - p < R.ofRat ((1 : Rat) / 2) := by
      rw [R.lt_iff_sub_pos] at hyp ⊢
      have heq : R.ofRat ((1 : Rat) / 2) - (y - p) = (R.ofRat ((1 : Rat) / 2) + p) - y := by
        rw [R.sub_eq_add_neg, R.sub_eq_add_neg, R.sub_eq_add_neg, R.neg_add, R.neg_neg,
            R.add_comm (-y) p, ← R.add_assoc]
      rwa [heq]
    constructor
    · have hmul : 0 < R.ofRat (2 * S.W) * (y - p) := R.mul_pos h2W_pos hd_pos
      have hadd := R.add_lt_add_left hmul (-(R.ofRat (S.W / 3)))
      rw [R.add_zero, R.add_comm, ← R.sub_eq_add_neg, ← R.ofRat_neg] at hadd
      have hneg : -(S.W / 3) = -S.W / 3 := by grind
      rwa [hneg] at hadd
    · have hmul : R.ofRat (2 * S.W) * (y - p) < R.ofRat S.W := by
        have h := R.mul_lt_mul_of_pos_left hd_lt h2W_pos
        rw [← R.ofRat_mul, show (2 * S.W) * ((1 : Rat) / 2) = S.W by grind] at h
        exact h
      have hadd := R.add_lt_add_left hmul (-(R.ofRat (S.W / 3)))
      rw [R.add_comm (-(R.ofRat (S.W / 3))), R.add_comm (-(R.ofRat (S.W / 3))),
          ← R.sub_eq_add_neg, ← R.sub_eq_add_neg, ← R.ofRat_sub,
          show S.W - S.W / 3 = 2 * S.W / 3 by grind] at hadd
      exact hadd
  · rintro ⟨hlo, hhi⟩
    have hUref : U_ref - R.ofInt (-2) * R.ofRat (S.tOf k') =
        R.ofRat (2 * S.W / 3) - R.ofRat (4 * S.W) * (y - (R.ofRat ((1 : Rat) / 2) + p)) := by
      dsimp only [U_ref]
      have h1 : R.ofRat (2 * S.W) * (Y - R.ofRat ((2 : Rat) / 3)) + R.ofRat S.G * U =
          (R.ofRat (2 * S.W) * Y + R.ofRat S.G * U) - R.ofRat (4 * S.W / 3) := by
        rw [R.mul_sub, ← R.ofRat_mul, show (2 * S.W) * ((2 : Rat) / 3) = 4 * S.W / 3 by grind]
        rw [R.sub_eq_add_neg, R.sub_eq_add_neg, R.add_assoc, R.add_comm (-(R.ofRat (4 * S.W / 3))), ← R.add_assoc]
      rw [h1, hdisp, ← hp_eq]
      induction y using Quotient.ind with | _ ay =>
      induction z using Quotient.ind with | _ az =>
      induction p using Quotient.ind with | _ ap =>
      apply Quotient.sound; intro m; refine ⟨0, fun n _ => ?_⟩
      change (((-2 : Rat) * ((2 * S.W) * ay.seq n + S.G * az.seq n + -(4 * S.W / 3)) +
          -((-2 : Rat) * (S.G * az.seq n + (2 * S.W) * ap.seq n))) -
        ((2 * S.W / 3) + -((4 * S.W) * (ay.seq n + -(((1 : Rat) / 2) + ap.seq n))))).abs ≤ invNat m
      have h0 : ((-2 : Rat) * ((2 * S.W) * ay.seq n + S.G * az.seq n + -(4 * S.W / 3)) +
          -((-2 : Rat) * (S.G * az.seq n + (2 * S.W) * ap.seq n))) -
        ((2 * S.W / 3) + -((4 * S.W) * (ay.seq n + -(((1 : Rat) / 2) + ap.seq n)))) = 0 := by grind
      rw [h0, rat_abs_zero]; exact invNat_nonneg m
    rw [hUref]
    have hd_pos : 0 < y - (R.ofRat ((1 : Rat) / 2) + p) := (R.lt_iff_sub_pos _ _).mp hlo
    have hd_lt : y - (R.ofRat ((1 : Rat) / 2) + p) < R.ofRat ((1 : Rat) / 4) := by
      rw [R.lt_iff_sub_pos] at hhi ⊢
      have heq : R.ofRat ((1 : Rat) / 4) - (y - (R.ofRat ((1 : Rat) / 2) + p)) =
          (R.ofRat ((3 : Rat) / 4) + p) - y := by
        rw [R.sub_eq_add_neg, R.sub_eq_add_neg, R.sub_eq_add_neg, R.neg_add, R.neg_neg]
        rw [R.add_comm (-y) (R.ofRat ((1 : Rat) / 2) + p), ← R.add_assoc, ← R.add_assoc,
            ← R.ofRat_add, show ((1 : Rat) / 4) + ((1 : Rat) / 2) = (3 : Rat) / 4 by grind]
      rwa [heq]
    constructor
    · have hmul : R.ofRat (4 * S.W) * (y - (R.ofRat ((1 : Rat) / 2) + p)) < R.ofRat S.W := by
        have h := R.mul_lt_mul_of_pos_left hd_lt h4W_pos
        rw [← R.ofRat_mul, show (4 * S.W) * ((1 : Rat) / 4) = S.W by grind] at h
        exact h
      have hneg := R.neg_lt_neg hmul
      have hadd := R.add_lt_add_left hneg (R.ofRat (2 * S.W / 3))
      rw [← R.sub_eq_add_neg, ← R.sub_eq_add_neg, ← R.ofRat_sub,
          show 2 * S.W / 3 - S.W = -S.W / 3 by grind] at hadd
      exact hadd
    · have hmul : 0 < R.ofRat (4 * S.W) * (y - (R.ofRat ((1 : Rat) / 2) + p)) := R.mul_pos h4W_pos hd_pos
      have hneg : -(R.ofRat (4 * S.W) * (y - (R.ofRat ((1 : Rat) / 2) + p))) < 0 := by
        have h := R.neg_lt_neg hmul; rwa [R.ofRat_neg_zero] at h
      have hadd := R.add_lt_add_left hneg (R.ofRat (2 * S.W / 3))
      rw [R.add_zero, ← R.sub_eq_add_neg] at hadd
      exact hadd

/-! ## Section 3. Multi-Tier Torus Recursion, Arbitrary Mixed-Tier Lemma 2, and Corollary 3 -/

def ModOneEq (a b : R) : Prop := ∃ m : Int, a - b = R.ofInt m

theorem modOneEq_zero_of_bounds {x : R} (hlo : R.ofRat ((-1 : Rat) / 2) < x) (hhi : x < 1)
    (hm : ModOneEq x 0) : x = 0 := by
  obtain ⟨m, hm⟩ := hm
  rw [R.sub_eq_add_neg, R.ofRat_neg_zero, R.add_zero] at hm
  by_cases hm0 : m = 0
  · rw [hm, hm0]; rfl
  · exfalso
    by_cases hpos : 1 ≤ m
    · have h1 : (1 : R) ≤ R.ofInt m := (R.ofInt_le_iff 1 m).mpr hpos
      rw [← hm] at h1
      exact hhi.2 h1
    · have hneg : m ≤ -1 := by omega
      have h1 : R.ofInt m ≤ R.ofRat (-1) := (R.ofInt_le_iff m (-1)).mpr hneg
      have h2 : R.ofRat (-1) < R.ofRat ((-1 : Rat) / 2) := (R.ofRat_lt_iff _ _).mpr (by grind)
      rw [← hm] at h1
      exact (R.lt_of_le_of_lt h1 h2).2 hlo.1

theorem modOneEq_zero_of_open_unit {x : R} (hlo : 0 < x) (hhi : x < 1) (hm : ModOneEq x 0) : False := by
  have h1 : R.ofRat ((-1 : Rat) / 2) < x :=
    R.lt_trans ((R.ofRat_lt_iff _ _).mpr (by grind)) hlo
  have hx0 := modOneEq_zero_of_bounds h1 hhi hm
  rw [hx0] at hlo
  exact R.lt_irrefl hlo

/-- Recursive membership in the arbitrary `K`-tier signed-displacement torus tower `S_d(z, k, σ)`. -/
def InMultiTierTower (S : TierSpec) (chooseTier : R → Nat → Nat) :
    (d : Nat) → R → Nat → Int → (Fin d → R) → Prop
  | 0, _, _, _, _ => False
  | 1, _, _, _, x =>
      R.ofRat ((1 : Rat) / 6) < x ⟨0, by decide⟩ ∧ x ⟨0, by decide⟩ < R.ofRat ((1 : Rat) / 2)
  | d + 2, z, k, σ, x =>
      let Y := x ⟨0, Nat.succ_pos _⟩
      let y := Y - R.ofInt σ * R.ofRat (S.lOf k)
      let s := R.ofRat (S.slopeOf k) * z
      let U := z + R.ofInt σ * R.ofRat (S.tOf k)
      let k' := chooseTier z k
      (∃ p : R,
        let σ' : Int := if k' = 0 then 0 else 1
        let U' := R.ofRat (2 * S.W) * (Y - R.ofRat ((1 : Rat) / 6)) + R.ofRat S.G * U
        let z' := U' - R.ofInt σ' * R.ofRat (S.tOf k')
        0 ≤ p ∧ p < y ∧ y < R.ofRat ((1 : Rat) / 2) + s ∧ y < R.ofRat ((1 : Rat) / 2) + p ∧
        k' ≤ S.K ∧ (0 < k' → R.ofRat (-S.W / 3) < z' ∧ z' < R.ofRat (2 * S.W / 3)) ∧
        InMultiTierTower S chooseTier (d + 1) z' k' σ' (fun j => x ⟨j.val + 1, by omega⟩)) ∨
      (∃ (x' : Fin (d + 1) → R) (p : R),
        let σ' : Int := if k' = 0 then 0 else -2
        let U' := R.ofRat (-2) * (R.ofRat (2 * S.W) * (Y - R.ofRat ((2 : Rat) / 3)) + R.ofRat S.G * U)
        let z' := U' - R.ofInt σ' * R.ofRat (S.tOf k')
        0 ≤ p ∧ p < y ∧ y < R.ofRat ((1 : Rat) / 2) + s ∧
        R.ofRat ((1 : Rat) / 2) + p < y ∧ y < R.ofRat ((3 : Rat) / 4) + p ∧
        k' ≤ S.K ∧ (0 < k' → R.ofRat (-S.W / 3) < z' ∧ z' < R.ofRat (2 * S.W / 3)) ∧
        (∀ j : Fin (d + 1), ModOneEq (x' j) (R.ofRat ((1 : Rat) / 2) - R.ofRat 2 * x ⟨j.val + 1, by omega⟩)) ∧
        InMultiTierTower S chooseTier (d + 1) z' k' σ' x')

/-- **Theorem 3 (Arbitrary Mixed-Tier Lemma 2)**:
    For EVERY `K`-tier specification `S`, EVERY tier-selection rule `chooseTier`, EVERY depth `d ≥ 1`,
    and ANY three states `(z_j, k_j, σ_j)` (with arbitrary DIFFERENT tiers `k_1, k_2, k_3`!) satisfying
    `U_1 + U_2 + U_3 = 0`, `∑ σ_j ℓ_{k_j} ≥ 0`, and `∑ (s_j + σ_j ℓ_{k_j}) ≤ 0`,
    NO three points in `S_d(z_j, k_j, σ_j)` can sum coordinatewise to `τ = (1/2, ..., 1/2) (mod 1)`. -/
theorem multitier_lemma2_mixed_triple_exclusion (S : TierSpec) (chooseTier : R → Nat → Nat) :
    ∀ (d : Nat) (_hd : 1 ≤ d)
      (z1 z2 z3 : R) (k1 k2 k3 : Nat) (σ1 σ2 σ3 : Int)
      (x1 x2 x3 : Fin d → R),
      let U1 := z1 + R.ofInt σ1 * R.ofRat (S.tOf k1)
      let U2 := z2 + R.ofInt σ2 * R.ofRat (S.tOf k2)
      let U3 := z3 + R.ofInt σ3 * R.ofRat (S.tOf k3)
      let s1 := R.ofRat (S.slopeOf k1) * z1
      let s2 := R.ofRat (S.slopeOf k2) * z2
      let s3 := R.ofRat (S.slopeOf k3) * z3
      let d1 := R.ofInt σ1 * R.ofRat (S.lOf k1)
      let d2 := R.ofInt σ2 * R.ofRat (S.lOf k2)
      let d3 := R.ofInt σ3 * R.ofRat (S.lOf k3)
      U1 + U2 + U3 = 0 →
      0 ≤ d1 + d2 + d3 →
      (s1 + d1) + (s2 + d2) + (s3 + d3) ≤ 0 →
      InMultiTierTower S chooseTier d z1 k1 σ1 x1 →
      InMultiTierTower S chooseTier d z2 k2 σ2 x2 →
      InMultiTierTower S chooseTier d z3 k3 σ3 x3 →
      (∀ j : Fin d, ModOneEq (x1 j + x2 j + x3 j) (R.ofRat ((1 : Rat) / 2))) →
      False := by
  intro d
  induction d with
  | zero => intro hd; omega
  | succ d' ih =>
    cases d' with
    | zero =>
      -- Base case `d = 1`: `1/6 < Y_j < 1/2`, so `1/2 < Y_1 + Y_2 + Y_3 < 3/2`, hence `∑ Y_j - 1/2 ∈ (0, 1)`!
      intro _ z1 z2 z3 k1 k2 k3 σ1 σ2 σ3 x1 x2 x3 _ _ _ _ _ _ _ _ _ _ _ _ h1 h2 h3 hsum
      obtain ⟨h1lo, h1hi⟩ := h1
      obtain ⟨h2lo, h2hi⟩ := h2
      obtain ⟨h3lo, h3hi⟩ := h3
      have hlo : R.ofRat ((1 : Rat) / 2) < x1 ⟨0, by decide⟩ + x2 ⟨0, by decide⟩ + x3 ⟨0, by decide⟩ := by
        have hs := R.add_lt_add (R.add_lt_add h1lo h2lo) h3lo
        rw [← R.ofRat_add, ← R.ofRat_add, show ((1 : Rat) / 6) + ((1 : Rat) / 6) + ((1 : Rat) / 6) = (1 : Rat) / 2 by grind] at hs
        exact hs
      have hhi : x1 ⟨0, by decide⟩ + x2 ⟨0, by decide⟩ + x3 ⟨0, by decide⟩ < R.ofRat ((3 : Rat) / 2) := by
        have hs := R.add_lt_add (R.add_lt_add h1hi h2hi) h3hi
        rw [← R.ofRat_add, ← R.ofRat_add, show ((1 : Rat) / 2) + ((1 : Rat) / 2) + ((1 : Rat) / 2) = (3 : Rat) / 2 by grind] at hs
        exact hs
      have h0lt : 0 < (x1 ⟨0, by decide⟩ + x2 ⟨0, by decide⟩ + x3 ⟨0, by decide⟩) - R.ofRat ((1 : Rat) / 2) :=
        (R.lt_iff_sub_pos _ _).mp hlo
      have hlt1 : (x1 ⟨0, by decide⟩ + x2 ⟨0, by decide⟩ + x3 ⟨0, by decide⟩) - R.ofRat ((1 : Rat) / 2) < 1 := by
        have hsub := R.add_lt_add_left hhi (-(R.ofRat ((1 : Rat) / 2)))
        rw [R.add_comm (-(R.ofRat ((1 : Rat) / 2))), R.add_comm (-(R.ofRat ((1 : Rat) / 2))),
            ← R.sub_eq_add_neg, ← R.sub_eq_add_neg, ← R.ofRat_sub,
            show ((3 : Rat) / 2) - ((1 : Rat) / 2) = 1 by grind] at hsub
        exact hsub
      obtain ⟨m, hm⟩ := hsum ⟨0, by decide⟩
      exact modOneEq_zero_of_open_unit h0lt hlt1 ⟨m, by rwa [R.sub_eq_add_neg, R.ofRat_neg_zero, R.add_zero]⟩
    | succ d'' =>
      -- Inductive step `d = d'' + 2`:
      intro _ z1 z2 z3 k1 k2 k3 σ1 σ2 σ3 x1 x2 x3 U1 U2 U3 s1 s2 s3 d1 d2 d3 hU hdl hsdl h1 h2 h3 hsum
      -- Helper extracting `0 < y_j`, `y_j < 1/2 + s_j`, and `p_j ≥ 0` from either branch:
      have hchild_ineq : ∀ (k' : Nat) (z' : R), k' ≤ S.K →
          (0 < k' → R.ofRat (-S.W / 3) < z' ∧ z' < R.ofRat (2 * S.W / 3)) →
          let σ' : Int := if k' = 0 then 0 else 1
          let U' := z' + R.ofInt σ' * R.ofRat (S.tOf k')
          let s' := R.ofRat (S.slopeOf k') * z'
          let dl' := R.ofInt σ' * R.ofRat (S.lOf k')
          0 ≤ dl' ∧ s' + dl' ≤ U' := by
        intro k' z' hk' hzr σ' U' s' dl'
        by_cases hk0 : k' = 0
        · subst hk0
          have hσ0 : σ' = 0 := rfl
          have hdl0 : dl' = 0 := by dsimp only [dl']; rw [hσ0, R.ofInt_eq_zero, R.zero_mul]
          have hU0 : U' = z' := by dsimp only [U']; rw [hσ0, R.ofInt_eq_zero, R.zero_mul, R.add_zero]
          have hs0 : s' = z' := by dsimp only [s']; rw [S.slopeOf_zero, R.ofRat_one, R.one_mul]
          rw [hdl0, hU0, hs0, R.add_zero]; exact ⟨R.le_refl 0, R.le_refl z'⟩
        · have hkpos : 0 < k' := by omega
          have hσ1 : σ' = 1 := by dsimp only [σ']; simp [hk0]
          have hdl_nn : 0 ≤ dl' := by
            dsimp only [dl']; rw [hσ1, R.ofInt_eq_one, R.one_mul, ← R.ofRat_zero, R.ofRat_le_iff]
            exact S.lOf_nonneg k'
          refine ⟨hdl_nn, ?_⟩
          have hlo := (hzr hkpos).1
          have hr_nn : (0 : R) ≤ R.ofRat (S.rOf k') := (R.ofRat_le_iff 0 _).mpr (S.rOf_nonneg k')
          have hnegz : -z' ≤ R.ofRat (S.W / 3) := by
            have h := R.neg_lt_neg hlo
            rw [← R.ofRat_neg, show -(-S.W / 3) = S.W / 3 by grind] at h
            exact h.1
          have hmul : R.ofRat (S.rOf k') * (-z') ≤ R.ofRat (S.rOf k' * S.W / 3) := by
            have hm := R.mul_le_mul_of_nonneg_left hnegz hr_nn
            rw [← R.ofRat_mul, show S.rOf k' * (S.W / 3) = S.rOf k' * S.W / 3 by grind] at hm
            exact hm
          have hsig : R.ofRat (S.rOf k' * S.W / 3) + R.ofRat (S.lOf k') < R.ofRat (S.tOf k') := by
            rw [← R.ofRat_add, R.ofRat_lt_iff]; exact S.sign_ineq_pos hkpos hk'
          have htot : R.ofRat (S.rOf k') * (-z') + R.ofRat (S.lOf k') ≤ R.ofRat (S.tOf k') :=
            (R.lt_of_le_of_lt (R.add_le_add hmul (R.le_refl _)) hsig).1
          -- Rewrite `s' + dl' ≤ U'` as `rOf k' * (-z') + lOf k' ≤ tOf k'`!
          dsimp only [s', dl', U']
          rw [hσ1, R.ofInt_eq_one, R.one_mul, R.one_mul]
          unfold TierSpec.slopeOf
          rw [R.ofRat_sub, R.ofRat_one, R.sub_mul, R.one_mul, R.sub_eq_add_neg, ← R.mul_neg]
          rw [R.add_assoc]
          exact R.add_le_add_left htot z'
      -- Extract `Y_j` bounds and prove `Y_1 + Y_2 + Y_3 = 1/2`, forcing all 3 branches to be `direct`!
      have hforce_direct : ∀ {z : R} {k : Nat} {σ : Int} {x : Fin (d'' + 2) → R},
          InMultiTierTower S chooseTier (d'' + 2) z k σ x →
          ∃ p : R, 0 ≤ p ∧
            p < x ⟨0, Nat.succ_pos _⟩ - R.ofInt σ * R.ofRat (S.lOf k) ∧
            x ⟨0, Nat.succ_pos _⟩ - R.ofInt σ * R.ofRat (S.lOf k) < R.ofRat ((1 : Rat) / 2) + R.ofRat (S.slopeOf k) * z := by
        intro z k σ x hx
        rcases hx with ⟨p, hp, hpy, hys, _⟩ | ⟨_, p, hp, hpy, hys, _⟩
        · exact ⟨p, hp, hpy, hys⟩
        · exact ⟨p, hp, hpy, hys⟩
      obtain ⟨p1, hp1, hpy1, hys1⟩ := hforce_direct h1
      obtain ⟨p2, hp2, hpy2, hys2⟩ := hforce_direct h2
      obtain ⟨p3, hp3, hpy3, hys3⟩ := hforce_direct h3
      let Y1 := x1 ⟨0, Nat.succ_pos _⟩
      let Y2 := x2 ⟨0, Nat.succ_pos _⟩
      let Y3 := x3 ⟨0, Nat.succ_pos _⟩
      let y1 := Y1 - d1; let y2 := Y2 - d2; let y3 := Y3 - d3
      have hy1_pos : 0 < y1 := R.lt_of_le_of_lt hp1 hpy1
      have hy2_pos : 0 < y2 := R.lt_of_le_of_lt hp2 hpy2
      have hy3_pos : 0 < y3 := R.lt_of_le_of_lt hp3 hpy3
      have hY_sum_eq : Y1 + Y2 + Y3 = (y1 + y2 + y3) + (d1 + d2 + d3) := by
        dsimp only [y1, y2, y3]
        have hre : ∀ a b : R, a - b + b = a := fun a b => by
          rw [R.sub_eq_add_neg, R.add_assoc, R.neg_add_cancel, R.add_zero]
        have hstep : (Y1 - d1 + (Y2 - d2) + (Y3 - d3)) + (d1 + d2 + d3) =
            (Y1 - d1 + d1) + (Y2 - d2 + d2) + (Y3 - d3 + d3) := by
          let a1 := Y1 - d1; let a2 := Y2 - d2; let a3 := Y3 - d3
          change (a1 + a2 + a3) + (d1 + d2 + d3) = (a1 + d1) + (a2 + d2) + (a3 + d3)
          rw [R.add_assoc (a1 + a2) a3 (d1 + d2 + d3), R.add_comm (d1 + d2) d3, ← R.add_assoc a3 d3 (d1 + d2)]
          rw [R.add_comm (a3 + d3) (d1 + d2), ← R.add_assoc (a1 + a2) (d1 + d2) (a3 + d3)]
          congr 1
          rw [R.add_assoc a1 a2 (d1 + d2), R.add_comm d1 d2, ← R.add_assoc a2 d2 d1,
              R.add_comm (a2 + d2) d1, ← R.add_assoc a1 d1 (a2 + d2)]
        rw [hstep, hre, hre, hre]
      have hY_pos : 0 < Y1 + Y2 + Y3 := by
        rw [hY_sum_eq]
        have h12 : 0 < y1 + y2 := by have h := R.add_lt_add hy1_pos hy2_pos; rwa [R.add_zero] at h
        have hysum_pos : 0 < y1 + y2 + y3 := by have h := R.add_lt_add h12 hy3_pos; rwa [R.add_zero] at h
        have := R.add_lt_add_of_lt_of_le hysum_pos hdl
        rwa [R.add_zero] at this
      have hY_lt : Y1 + Y2 + Y3 < R.ofRat ((3 : Rat) / 2) := by
        rw [hY_sum_eq]
        have hsum_y : y1 + y2 + y3 < R.ofRat ((3 : Rat) / 2) + (s1 + s2 + s3) := by
          have hs := R.add_lt_add (R.add_lt_add hys1 hys2) hys3
          have heq : (R.ofRat ((1 : Rat) / 2) + s1) + (R.ofRat ((1 : Rat) / 2) + s2) + (R.ofRat ((1 : Rat) / 2) + s3) =
              R.ofRat ((3 : Rat) / 2) + (s1 + s2 + s3) := by
            induction s1 using Quotient.ind with | _ a1 =>
            induction s2 using Quotient.ind with | _ a2 =>
            induction s3 using Quotient.ind with | _ a3 =>
            apply Quotient.sound; intro m; refine ⟨0, fun n _ => ?_⟩
            change (((((1 : Rat) / 2) + a1.seq n) + (((1 : Rat) / 2) + a2.seq n) + (((1 : Rat) / 2) + a3.seq n)) -
              (((3 : Rat) / 2) + (a1.seq n + a2.seq n + a3.seq n))).abs ≤ invNat m
            have h0 : ((((1 : Rat) / 2) + a1.seq n) + (((1 : Rat) / 2) + a2.seq n) + (((1 : Rat) / 2) + a3.seq n)) -
              (((3 : Rat) / 2) + (a1.seq n + a2.seq n + a3.seq n)) = 0 := by grind
            rw [h0, rat_abs_zero]; exact invNat_nonneg m
          rwa [heq] at hs
        have hadd := R.add_lt_add_of_lt_of_le hsum_y (R.le_refl (d1 + d2 + d3))
        have hreg : (R.ofRat ((3 : Rat) / 2) + (s1 + s2 + s3)) + (d1 + d2 + d3) =
            R.ofRat ((3 : Rat) / 2) + ((s1 + d1) + (s2 + d2) + (s3 + d3)) := by
          rw [R.add_assoc]
          congr 1
          rw [R.add_assoc (s1 + s2) s3 (d1 + d2 + d3), R.add_comm (d1 + d2) d3, ← R.add_assoc s3 d3 (d1 + d2),
              R.add_comm (s3 + d3) (d1 + d2), ← R.add_assoc (s1 + s2) (d1 + d2) (s3 + d3)]
          congr 1
          rw [R.add_assoc s1 s2 (d1 + d2), R.add_comm d1 d2, ← R.add_assoc s2 d2 d1,
              R.add_comm (s2 + d2) d1, ← R.add_assoc s1 d1 (s2 + d2)]
        rw [hreg] at hadd
        have hle := R.add_le_add_left hsdl (R.ofRat ((3 : Rat) / 2))
        rw [R.add_zero] at hle
        exact R.lt_of_lt_of_le hadd hle
      -- Therefore `Y1 + Y2 + Y3 - 1/2 ∈ (-1/2, 1)` and equals an integer, hence `Y1 + Y2 + Y3 = 1/2`!
      have hY_half : Y1 + Y2 + Y3 = R.ofRat ((1 : Rat) / 2) := by
        have hlo : R.ofRat ((-1 : Rat) / 2) < (Y1 + Y2 + Y3) - R.ofRat ((1 : Rat) / 2) := by
          have h := R.add_lt_add_left hY_pos (-(R.ofRat ((1 : Rat) / 2)))
          rw [R.add_zero, R.add_comm, ← R.sub_eq_add_neg, ← R.ofRat_neg] at h
          have heq : -((1 : Rat) / 2) = (-1 : Rat) / 2 := by grind
          rwa [heq] at h
        have hhi : (Y1 + Y2 + Y3) - R.ofRat ((1 : Rat) / 2) < 1 := by
          have h := R.add_lt_add_left hY_lt (-(R.ofRat ((1 : Rat) / 2)))
          rw [R.add_comm (-(R.ofRat ((1 : Rat) / 2))), R.add_comm (-(R.ofRat ((1 : Rat) / 2))),
              ← R.sub_eq_add_neg, ← R.sub_eq_add_neg, ← R.ofRat_sub,
              show ((3 : Rat) / 2) - ((1 : Rat) / 2) = 1 by grind] at h
          exact h
        obtain ⟨m, hm⟩ := hsum ⟨0, Nat.succ_pos _⟩
        have h0 := modOneEq_zero_of_bounds hlo hhi ⟨m, by rwa [R.sub_eq_add_neg, R.ofRat_neg_zero, R.add_zero]⟩
        have hadd := congrArg (· + R.ofRat ((1 : Rat) / 2)) h0
        rw [R.sub_eq_add_neg, R.add_assoc, R.neg_add_cancel, R.add_zero, R.zero_add] at hadd
        exact hadd
      -- Deduce `y1 + y2 + y3 ≤ 1/2`, hence `y1 < 1/2`, `y2 < 1/2`, `y3 < 1/2` (forcing ALL THREE branches direct!)
      have hy_sum_le : y1 + y2 + y3 ≤ R.ofRat ((1 : Rat) / 2) := by
        have h1' : (y1 + y2 + y3) + 0 ≤ (y1 + y2 + y3) + (d1 + d2 + d3) := R.add_le_add_left hdl _
        rw [R.add_zero, ← hY_sum_eq, hY_half] at h1'
        exact h1'
      have hy1_lt : y1 < R.ofRat ((1 : Rat) / 2) := by
        have h23 : 0 < y2 + y3 := by have h := R.add_lt_add hy2_pos hy3_pos; rwa [R.add_zero] at h
        have h1' := R.add_lt_add_left h23 y1
        rw [R.add_zero, ← R.add_assoc] at h1'
        exact R.lt_of_lt_of_le h1' hy_sum_le
      have hy2_lt : y2 < R.ofRat ((1 : Rat) / 2) := by
        have h13 : 0 < y1 + y3 := by have h := R.add_lt_add hy1_pos hy3_pos; rwa [R.add_zero] at h
        have h1' := R.add_lt_add_left h13 y2
        rw [R.add_zero, R.add_comm y2 (y1 + y3), R.add_assoc y1 y3 y2, R.add_comm y3 y2, ← R.add_assoc] at h1'
        exact R.lt_of_lt_of_le h1' hy_sum_le
      have hy3_lt : y3 < R.ofRat ((1 : Rat) / 2) := by
        have h12 : 0 < y1 + y2 := by have h := R.add_lt_add hy1_pos hy2_pos; rwa [R.add_zero] at h
        have h1' := R.add_lt_add_left h12 y3
        rw [R.add_zero, R.add_comm y3 (y1 + y2)] at h1'
        exact R.lt_of_lt_of_le h1' hy_sum_le
      -- Case split on `h1, h2, h3`: any `reflected` branch contradicts `y_j < 1/2 ≤ 1/2 + p_j`!
      have hno_ref : ∀ {y p : R}, 0 ≤ p → y < R.ofRat ((1 : Rat) / 2) → R.ofRat ((1 : Rat) / 2) + p < y → False := by
        intro y p hp hlt hgt
        have hle : R.ofRat ((1 : Rat) / 2) ≤ R.ofRat ((1 : Rat) / 2) + p := by
          have := R.add_le_add_left hp (R.ofRat ((1 : Rat) / 2)); rwa [R.add_zero] at this
        exact (R.lt_of_lt_of_le hlt hle).2 hgt.1
      rcases h1 with ⟨_, _, _, _, _, hk1', hzr1, hc1⟩ | ⟨_, p1', hp1', _, _, hgt1, _⟩
      · rcases h2 with ⟨_, _, _, _, _, hk2', hzr2, hc2⟩ | ⟨_, p2', hp2', _, _, hgt2, _⟩
        · rcases h3 with ⟨_, _, _, _, _, hk3', hzr3, hc3⟩ | ⟨_, p3', hp3', _, _, hgt3, _⟩
          · -- All three took the DIRECT branch! Verify the 3 child invariants and apply `ih`!
            let k1' := chooseTier z1 k1; let σ1' : Int := if k1' = 0 then 0 else 1
            let k2' := chooseTier z2 k2; let σ2' : Int := if k2' = 0 then 0 else 1
            let k3' := chooseTier z3 k3; let σ3' : Int := if k3' = 0 then 0 else 1
            let U1' := R.ofRat (2 * S.W) * (Y1 - R.ofRat ((1 : Rat) / 6)) + R.ofRat S.G * U1
            let U2' := R.ofRat (2 * S.W) * (Y2 - R.ofRat ((1 : Rat) / 6)) + R.ofRat S.G * U2
            let U3' := R.ofRat (2 * S.W) * (Y3 - R.ofRat ((1 : Rat) / 6)) + R.ofRat S.G * U3
            let z1' := U1' - R.ofInt σ1' * R.ofRat (S.tOf k1')
            let z2' := U2' - R.ofInt σ2' * R.ofRat (S.tOf k2')
            let z3' := U3' - R.ofInt σ3' * R.ofRat (S.tOf k3')
            have hU'cancel : ∀ a b : R, a - b + b = a := fun a b => by
              rw [R.sub_eq_add_neg, R.add_assoc, R.neg_add_cancel, R.add_zero]
            have hU'sum : U1' + U2' + U3' = 0 := by
              dsimp only [U1', U2', U3']
              have hreg : (R.ofRat (2 * S.W) * (Y1 - R.ofRat ((1 : Rat) / 6)) + R.ofRat S.G * U1) +
                  (R.ofRat (2 * S.W) * (Y2 - R.ofRat ((1 : Rat) / 6)) + R.ofRat S.G * U2) +
                  (R.ofRat (2 * S.W) * (Y3 - R.ofRat ((1 : Rat) / 6)) + R.ofRat S.G * U3) =
                  R.ofRat (2 * S.W) * ((Y1 + Y2 + Y3) - R.ofRat ((1 : Rat) / 2)) + R.ofRat S.G * (U1 + U2 + U3) := by
                induction Y1 using Quotient.ind with | _ aY1 =>
                induction Y2 using Quotient.ind with | _ aY2 =>
                induction Y3 using Quotient.ind with | _ aY3 =>
                induction U1 using Quotient.ind with | _ aU1 =>
                induction U2 using Quotient.ind with | _ aU2 =>
                induction U3 using Quotient.ind with | _ aU3 =>
                apply Quotient.sound; intro m; refine ⟨0, fun n _ => ?_⟩
                change ((((2 * S.W) * (aY1.seq n + -((1 : Rat) / 6)) + S.G * aU1.seq n) +
                  ((2 * S.W) * (aY2.seq n + -((1 : Rat) / 6)) + S.G * aU2.seq n) +
                  ((2 * S.W) * (aY3.seq n + -((1 : Rat) / 6)) + S.G * aU3.seq n)) -
                  ((2 * S.W) * ((aY1.seq n + aY2.seq n + aY3.seq n) + -((1 : Rat) / 2)) +
                  S.G * (aU1.seq n + aU2.seq n + aU3.seq n))).abs ≤ invNat m
                have h0 : (((2 * S.W) * (aY1.seq n + -((1 : Rat) / 6)) + S.G * aU1.seq n) +
                  ((2 * S.W) * (aY2.seq n + -((1 : Rat) / 6)) + S.G * aU2.seq n) +
                  ((2 * S.W) * (aY3.seq n + -((1 : Rat) / 6)) + S.G * aU3.seq n)) -
                  ((2 * S.W) * ((aY1.seq n + aY2.seq n + aY3.seq n) + -((1 : Rat) / 2)) +
                  S.G * (aU1.seq n + aU2.seq n + aU3.seq n)) = 0 := by grind
                rw [h0, rat_abs_zero]; exact invNat_nonneg m
              rw [hreg, hY_half, R.sub_self, R.mul_zero, hU, R.mul_zero, R.add_zero]
            have hc1' := hchild_ineq k1' z1' hk1' hzr1
            have hc2' := hchild_ineq k2' z2' hk2' hzr2
            have hc3' := hchild_ineq k3' z3' hk3' hzr3
            have hdl' : 0 ≤ R.ofInt σ1' * R.ofRat (S.lOf k1') + R.ofInt σ2' * R.ofRat (S.lOf k2') + R.ofInt σ3' * R.ofRat (S.lOf k3') := by
              have h12 := R.add_le_add hc1'.1 hc2'.1; rw [R.add_zero] at h12
              have h123 := R.add_le_add h12 hc3'.1; rwa [R.add_zero] at h123
            have hsdl' : (R.ofRat (S.slopeOf k1') * z1' + R.ofInt σ1' * R.ofRat (S.lOf k1')) +
                (R.ofRat (S.slopeOf k2') * z2' + R.ofInt σ2' * R.ofRat (S.lOf k2')) +
                (R.ofRat (S.slopeOf k3') * z3' + R.ofInt σ3' * R.ofRat (S.lOf k3')) ≤ 0 := by
              have h12 := R.add_le_add hc1'.2 hc2'.2
              have h123 := R.add_le_add h12 hc3'.2
              have hU_id : (z1' + R.ofInt σ1' * R.ofRat (S.tOf k1')) + (z2' + R.ofInt σ2' * R.ofRat (S.tOf k2')) +
                  (z3' + R.ofInt σ3' * R.ofRat (S.tOf k3')) = 0 := by
                dsimp only [z1', z2', z3']; rw [hU'cancel, hU'cancel, hU'cancel]; exact hU'sum
              rwa [hU_id] at h123
            have hU'sum_z : (z1' + R.ofInt σ1' * R.ofRat (S.tOf k1')) + (z2' + R.ofInt σ2' * R.ofRat (S.tOf k2')) +
                (z3' + R.ofInt σ3' * R.ofRat (S.tOf k3')) = 0 := by
              dsimp only [z1', z2', z3']; rw [hU'cancel, hU'cancel, hU'cancel]; exact hU'sum
            exact ih (Nat.succ_pos _) z1' z2' z3' k1' k2' k3' σ1' σ2' σ3'
              (fun j => x1 ⟨j.val + 1, by omega⟩) (fun j => x2 ⟨j.val + 1, by omega⟩) (fun j => x3 ⟨j.val + 1, by omega⟩)
              hU'sum_z hdl' hsdl' hc1 hc2 hc3 (fun j => hsum ⟨j.val + 1, by omega⟩)
          · exact hno_ref hp3' hy3_lt hgt3
        · exact hno_ref hp2' hy2_lt hgt2
      · exact hno_ref hp1' hy1_lt hgt1

/-- **Theorem 4 (Multi-Tier Corollary 3 — Common-Tier Reflected Triple Exclusion)**:
    At ANY depth `d + 2`, if three points `(x_1, x_2, x_3)` satisfy the torus progression relation
    `x_1 + x_3 ≡ 2 x_2 (mod 1)` on the tail, `U_1 + U_3 = 2 U_2`, identical outgoing tier `k'`,
    and carry `Y_1 + Y_3 - 2 Y_2 = -1`, then the branch pattern `(direct, reflected, direct)` is IMPOSSIBLE! -/
theorem multitier_corollary3_reflected_triple_excluded (S : TierSpec) (chooseTier : R → Nat → Nat)
    (d : Nat) (z1 z2 z3 : R) (k1 k2 k3 : Nat) (σ1 σ2 σ3 : Int)
    (x1 x2 x3 : Fin (d + 2) → R)
    (hcommon : chooseTier z1 k1 = chooseTier z2 k2 ∧ chooseTier z3 k3 = chooseTier z2 k2)
    (hU : (z1 + R.ofInt σ1 * R.ofRat (S.tOf k1)) + (z3 + R.ofInt σ3 * R.ofRat (S.tOf k3)) =
          R.ofRat 2 * (z2 + R.ofInt σ2 * R.ofRat (S.tOf k2)))
    (hcarry : x1 ⟨0, Nat.succ_pos _⟩ + x3 ⟨0, Nat.succ_pos _⟩ - R.ofRat 2 * x2 ⟨0, Nat.succ_pos _⟩ = R.ofRat (-1))
    (htail_ap : ∀ j : Fin (d + 1), ModOneEq (x1 ⟨j.val + 1, by omega⟩ + x3 ⟨j.val + 1, by omega⟩)
        (R.ofRat 2 * x2 ⟨j.val + 1, by omega⟩))
    (x2' : Fin (d + 1) → R)
    (hx2'_rel : ∀ j : Fin (d + 1), ModOneEq (x2' j) (R.ofRat ((1 : Rat) / 2) - R.ofRat 2 * x2 ⟨j.val + 1, by omega⟩))
    (hchild1 :
      let k' := chooseTier z2 k2
      let σ1' : Int := if k' = 0 then 0 else 1
      let U1' := R.ofRat (2 * S.W) * (x1 ⟨0, Nat.succ_pos _⟩ - R.ofRat ((1 : Rat) / 6)) + R.ofRat S.G * (z1 + R.ofInt σ1 * R.ofRat (S.tOf k1))
      InMultiTierTower S chooseTier (d + 1) (U1' - R.ofInt σ1' * R.ofRat (S.tOf k')) k' σ1' (fun j => x1 ⟨j.val + 1, by omega⟩))
    (hchild2 :
      let k' := chooseTier z2 k2
      let σ2' : Int := if k' = 0 then 0 else -2
      let U2' := R.ofRat (-2) * (R.ofRat (2 * S.W) * (x2 ⟨0, Nat.succ_pos _⟩ - R.ofRat ((2 : Rat) / 3)) + R.ofRat S.G * (z2 + R.ofInt σ2 * R.ofRat (S.tOf k2)))
      InMultiTierTower S chooseTier (d + 1) (U2' - R.ofInt σ2' * R.ofRat (S.tOf k')) k' σ2' x2')
    (hchild3 :
      let k' := chooseTier z2 k2
      let σ3' : Int := if k' = 0 then 0 else 1
      let U3' := R.ofRat (2 * S.W) * (x3 ⟨0, Nat.succ_pos _⟩ - R.ofRat ((1 : Rat) / 6)) + R.ofRat S.G * (z3 + R.ofInt σ3 * R.ofRat (S.tOf k3))
      InMultiTierTower S chooseTier (d + 1) (U3' - R.ofInt σ3' * R.ofRat (S.tOf k')) k' σ3' (fun j => x3 ⟨j.val + 1, by omega⟩)) :
    False := by
  let _ := hcommon
  let k' := chooseTier z2 k2
  let σ1' : Int := if k' = 0 then 0 else 1
  let σ2' : Int := if k' = 0 then 0 else -2
  let σ3' : Int := if k' = 0 then 0 else 1
  let U1 := z1 + R.ofInt σ1 * R.ofRat (S.tOf k1)
  let U2 := z2 + R.ofInt σ2 * R.ofRat (S.tOf k2)
  let U3 := z3 + R.ofInt σ3 * R.ofRat (S.tOf k3)
  let Y1 := x1 ⟨0, Nat.succ_pos _⟩
  let Y2 := x2 ⟨0, Nat.succ_pos _⟩
  let Y3 := x3 ⟨0, Nat.succ_pos _⟩
  let U1' := R.ofRat (2 * S.W) * (Y1 - R.ofRat ((1 : Rat) / 6)) + R.ofRat S.G * U1
  let U2' := R.ofRat (-2) * (R.ofRat (2 * S.W) * (Y2 - R.ofRat ((2 : Rat) / 3)) + R.ofRat S.G * U2)
  let U3' := R.ofRat (2 * S.W) * (Y3 - R.ofRat ((1 : Rat) / 6)) + R.ofRat S.G * U3
  let z1' := U1' - R.ofInt σ1' * R.ofRat (S.tOf k')
  let z2' := U2' - R.ofInt σ2' * R.ofRat (S.tOf k')
  let z3' := U3' - R.ofInt σ3' * R.ofRat (S.tOf k')
  have hσ_sum : σ1' + σ2' + σ3' = 0 := by
    dsimp only [σ1', σ2', σ3']; split <;> omega
  have hU'cancel : ∀ a b : R, a - b + b = a := fun a b => by
    rw [R.sub_eq_add_neg, R.add_assoc, R.neg_add_cancel, R.add_zero]
  have hU'sum : U1' + U2' + U3' = 0 := by
    dsimp only [U1', U2', U3']
    have hY_id : Y1 + Y3 - R.ofRat 2 * Y2 + 1 = 0 := by
      rw [hcarry, ← R.ofRat_one, ← R.ofRat_add, show (-1 : Rat) + 1 = 0 by grind]; rfl
    have hU_id : U1 + U3 - R.ofRat 2 * U2 = 0 := by
      rw [hU, R.sub_self]
    have hexp : (R.ofRat (2 * S.W) * (Y1 - R.ofRat ((1 : Rat) / 6)) + R.ofRat S.G * U1) +
        R.ofRat (-2) * (R.ofRat (2 * S.W) * (Y2 - R.ofRat ((2 : Rat) / 3)) + R.ofRat S.G * U2) +
        (R.ofRat (2 * S.W) * (Y3 - R.ofRat ((1 : Rat) / 6)) + R.ofRat S.G * U3) =
        R.ofRat (2 * S.W) * (Y1 + Y3 - R.ofRat 2 * Y2 + 1) + R.ofRat S.G * (U1 + U3 - R.ofRat 2 * U2) := by
      induction Y1 using Quotient.ind with | _ aY1 =>
      induction Y2 using Quotient.ind with | _ aY2 =>
      induction Y3 using Quotient.ind with | _ aY3 =>
      induction U1 using Quotient.ind with | _ aU1 =>
      induction U2 using Quotient.ind with | _ aU2 =>
      induction U3 using Quotient.ind with | _ aU3 =>
      apply Quotient.sound; intro m; refine ⟨0, fun n _ => ?_⟩
      change ((((2 * S.W) * (aY1.seq n + -((1 : Rat) / 6)) + S.G * aU1.seq n) +
        (-2 : Rat) * ((2 * S.W) * (aY2.seq n + -((2 : Rat) / 3)) + S.G * aU2.seq n) +
        ((2 * S.W) * (aY3.seq n + -((1 : Rat) / 6)) + S.G * aU3.seq n)) -
        ((2 * S.W) * (aY1.seq n + aY3.seq n + -(2 * aY2.seq n) + 1) +
        S.G * (aU1.seq n + aU3.seq n + -(2 * aU2.seq n)))).abs ≤ invNat m
      have h0 : (((2 * S.W) * (aY1.seq n + -((1 : Rat) / 6)) + S.G * aU1.seq n) +
        (-2 : Rat) * ((2 * S.W) * (aY2.seq n + -((2 : Rat) / 3)) + S.G * aU2.seq n) +
        ((2 * S.W) * (aY3.seq n + -((1 : Rat) / 6)) + S.G * aU3.seq n)) -
        ((2 * S.W) * (aY1.seq n + aY3.seq n + -(2 * aY2.seq n) + 1) +
        S.G * (aU1.seq n + aU3.seq n + -(2 * aU2.seq n))) = 0 := by grind
      rw [h0, rat_abs_zero]; exact invNat_nonneg m
    rw [hexp, hY_id, hU_id, R.mul_zero, R.mul_zero, R.add_zero]
  have hdl_zero : R.ofInt σ1' * R.ofRat (S.lOf k') + R.ofInt σ2' * R.ofRat (S.lOf k') + R.ofInt σ3' * R.ofRat (S.lOf k') = 0 := by
    rw [← R.add_mul, ← R.add_mul, ← R.ofInt_add, ← R.ofInt_add, hσ_sum, R.ofInt_eq_zero, R.zero_mul]
  have hz_sum_zero : z1' + z2' + z3' = 0 := by
    dsimp only [z1', z2', z3']
    have ht0 : R.ofInt σ1' * R.ofRat (S.tOf k') + R.ofInt σ2' * R.ofRat (S.tOf k') + R.ofInt σ3' * R.ofRat (S.tOf k') = 0 := by
      rw [← R.add_mul, ← R.add_mul, ← R.ofInt_add, ← R.ofInt_add, hσ_sum, R.ofInt_eq_zero, R.zero_mul]
    rw [R.sub_eq_add_neg, R.sub_eq_add_neg, R.sub_eq_add_neg]
    let d1 := R.ofInt σ1' * R.ofRat (S.tOf k')
    let d2 := R.ofInt σ2' * R.ofRat (S.tOf k')
    let d3 := R.ofInt σ3' * R.ofRat (S.tOf k')
    have hreg : (U1' + -d1) + (U2' + -d2) + (U3' + -d3) = (U1' + U2' + U3') - (d1 + d2 + d3) := by
      rw [R.sub_eq_add_neg, R.neg_add, R.neg_add]
      rw [R.add_assoc (U1' + U2') U3' (-d1 + -d2 + -d3), R.add_comm (-d1 + -d2) (-d3), ← R.add_assoc U3' (-d3) (-d1 + -d2),
          R.add_comm (U3' + -d3) (-d1 + -d2), ← R.add_assoc (U1' + U2') (-d1 + -d2) (U3' + -d3)]
      congr 1
      rw [R.add_assoc U1' U2' (-d1 + -d2), R.add_comm (-d1) (-d2), ← R.add_assoc U2' (-d2) (-d1),
          R.add_comm (U2' + -d2) (-d1), ← R.add_assoc U1' (-d1) (U2' + -d2)]
    rw [hreg, hU'sum, ht0, R.sub_self]
  have hU_z : (z1' + R.ofInt σ1' * R.ofRat (S.tOf k')) + (z2' + R.ofInt σ2' * R.ofRat (S.tOf k')) +
      (z3' + R.ofInt σ3' * R.ofRat (S.tOf k')) = 0 := by
    dsimp only [z1', z2', z3']; rw [hU'cancel, hU'cancel, hU'cancel]; exact hU'sum
  have hsdl_zero : (R.ofRat (S.slopeOf k') * z1' + R.ofInt σ1' * R.ofRat (S.lOf k')) +
      (R.ofRat (S.slopeOf k') * z2' + R.ofInt σ2' * R.ofRat (S.lOf k')) +
      (R.ofRat (S.slopeOf k') * z3' + R.ofInt σ3' * R.ofRat (S.lOf k')) = 0 := by
    let a1 := R.ofRat (S.slopeOf k') * z1'; let a2 := R.ofRat (S.slopeOf k') * z2'; let a3 := R.ofRat (S.slopeOf k') * z3'
    let b1 := R.ofInt σ1' * R.ofRat (S.lOf k'); let b2 := R.ofInt σ2' * R.ofRat (S.lOf k'); let b3 := R.ofInt σ3' * R.ofRat (S.lOf k')
    have hreg : (a1 + b1) + (a2 + b2) + (a3 + b3) = (a1 + a2 + a3) + (b1 + b2 + b3) := by
      rw [R.add_assoc (a1 + a2) a3 (b1 + b2 + b3), R.add_comm (b1 + b2) b3, ← R.add_assoc a3 b3 (b1 + b2),
          R.add_comm (a3 + b3) (b1 + b2), ← R.add_assoc (a1 + a2) (b1 + b2) (a3 + b3)]
      congr 1
      rw [R.add_assoc a1 a2 (b1 + b2), R.add_comm b1 b2, ← R.add_assoc a2 b2 b1,
          R.add_comm (a2 + b2) b1, ← R.add_assoc a1 b1 (a2 + b2)]
    rw [hreg, hdl_zero, R.add_zero]
    dsimp only [a1, a2, a3]
    rw [← R.mul_add, ← R.mul_add, hz_sum_zero, R.mul_zero]
  have htail_sum : ∀ j : Fin (d + 1), ModOneEq (x1 ⟨j.val + 1, by omega⟩ + x2' j + x3 ⟨j.val + 1, by omega⟩) (R.ofRat ((1 : Rat) / 2)) := by
    intro j
    obtain ⟨m1, hm1⟩ := htail_ap j
    obtain ⟨m2, hm2⟩ := hx2'_rel j
    refine ⟨m1 + m2, ?_⟩
    rw [R.ofInt_add, ← hm1, ← hm2]
    let u1 := x1 ⟨j.val + 1, by omega⟩; let u3 := x3 ⟨j.val + 1, by omega⟩; let v := R.ofRat 2 * x2 ⟨j.val + 1, by omega⟩
    let w := x2' j; let h := R.ofRat ((1 : Rat) / 2)
    change (u1 + w + u3) - h = ((u1 + u3) - v) + (w - (h - v))
    rw [R.sub_eq_add_neg, R.sub_eq_add_neg, R.sub_eq_add_neg, R.sub_eq_add_neg, R.neg_add, R.neg_neg]
    calc (u1 + w + u3) + -h
        = ((u1 + u3) + (w + -h)) + (-v + v) := by
          rw [R.neg_add_cancel, R.add_zero, R.add_assoc u1 w u3, R.add_comm w u3, ← R.add_assoc u1 u3 w, R.add_assoc]
      _ = ((u1 + u3) + -v) + (w + (-h + v)) := by
          rw [R.add_assoc (u1 + u3) (w + -h) (-v + v), R.add_comm (-v) v, ← R.add_assoc (w + -h) v (-v)]
          rw [R.add_comm ((w + -h) + v) (-v), ← R.add_assoc (u1 + u3) (-v) ((w + -h) + v)]
          congr 1; rw [R.add_assoc]
  exact multitier_lemma2_mixed_triple_exclusion S chooseTier (d + 1) (Nat.succ_pos d)
    z1' z2' z3' k' k' k' σ1' σ2' σ3'
    (fun j => x1 ⟨j.val + 1, by omega⟩) x2' (fun j => x3 ⟨j.val + 1, by omega⟩)
    hU_z (by rw [hdl_zero]; exact R.le_refl 0) (by rw [hsdl_zero]; exact R.le_refl 0)
    hchild1 hchild2 hchild3 htail_sum

/-! ## Section 4. Multi-Tier Height Square-Defect Identity & Positive Gain (`m = +1`) -/

/-- **Theorem 5 (Exact Quadratic Height Defect & Uniform Multi-Tier `+1` Carry Gain)**:
    For ANY reals `Y1, Y2, Y3` with `m = Y1 + Y3 - 2 Y2`:
    1. `Y1^2 + Y3^2 - 2 Y2^2 = (1/2) (Y1 - Y3)^2 + 2 m Y2 + (1/2) m^2`.
    2. Whenever `m = 1` and `Y2 > -2 ℓ_k` (for ANY tier `k ∈ 0..K` of a valid `TierSpec S`),
       `Y1^2 + Y3^2 - 2 Y2^2 > 46 / 100 > 0`! -/
theorem multitier_height_square_defect (S : TierSpec) (k : Nat) (Y1 Y2 Y3 : R) :
    let m := Y1 + Y3 - R.ofRat 2 * Y2
    (Y1 * Y1 + Y3 * Y3 - R.ofRat 2 * (Y2 * Y2) =
      R.ofRat ((1 : Rat) / 2) * ((Y1 - Y3) * (Y1 - Y3)) + R.ofRat 2 * m * Y2 + R.ofRat ((1 : Rat) / 2) * (m * m)) ∧
    (m = 1 → R.ofRat (-2 * S.lOf k) < Y2 →
      R.ofRat ((46 : Rat) / 100) < Y1 * Y1 + Y3 * Y3 - R.ofRat 2 * (Y2 * Y2)) := by
  intro m
  have hid : Y1 * Y1 + Y3 * Y3 - R.ofRat 2 * (Y2 * Y2) =
      R.ofRat ((1 : Rat) / 2) * ((Y1 - Y3) * (Y1 - Y3)) + R.ofRat 2 * m * Y2 + R.ofRat ((1 : Rat) / 2) * (m * m) := by
    -- Multiply both sides by 2 via Cauchy sequences!
    induction Y1 using Quotient.ind with | _ a =>
    induction Y2 using Quotient.ind with | _ b =>
    induction Y3 using Quotient.ind with | _ c =>
    apply Quotient.sound; intro k0; refine ⟨0, fun n _ => ?_⟩
    change ((a.seq n * a.seq n + c.seq n * c.seq n + -(2 * (b.seq n * b.seq n))) -
      (((1 : Rat) / 2) * ((a.seq n + -c.seq n) * (a.seq n + -c.seq n)) +
        2 * (a.seq n + c.seq n + -(2 * b.seq n)) * b.seq n +
        ((1 : Rat) / 2) * ((a.seq n + c.seq n + -(2 * b.seq n)) * (a.seq n + c.seq n + -(2 * b.seq n))))).abs ≤ invNat k0
    have h0 : (a.seq n * a.seq n + c.seq n * c.seq n + -(2 * (b.seq n * b.seq n))) -
      (((1 : Rat) / 2) * ((a.seq n + -c.seq n) * (a.seq n + -c.seq n)) +
        2 * (a.seq n + c.seq n + -(2 * b.seq n)) * b.seq n +
        ((1 : Rat) / 2) * ((a.seq n + c.seq n + -(2 * b.seq n)) * (a.seq n + c.seq n + -(2 * b.seq n)))) = 0 := by grind
    rw [h0, rat_abs_zero]; exact invNat_nonneg k0
  refine ⟨hid, fun hm1 hY2 => ?_⟩
  rw [hid, hm1, R.mul_one, R.mul_one]
  have hsq : 0 ≤ R.ofRat ((1 : Rat) / 2) * ((Y1 - Y3) * (Y1 - Y3)) :=
    R.mul_nonneg ((R.ofRat_le_iff 0 _).mpr (by grind)) (R.sq_nonneg _)
  have hl_lt : S.lOf k < (1 : Rat) / 100 := S.lOf_lt_1_100 k
  have hY2_gt : R.ofRat ((-2 : Rat) / 100) < Y2 :=
    R.lt_trans ((R.ofRat_lt_iff _ _).mpr (by grind)) hY2
  have h2Y2 : R.ofRat ((-4 : Rat) / 100) < R.ofRat 2 * Y2 := by
    have h := R.mul_lt_mul_of_pos_left hY2_gt ((R.ofRat_lt_iff 0 2).mpr (by decide))
    rw [← R.ofRat_mul, show (2 : Rat) * ((-2 : Rat) / 100) = (-4 : Rat) / 100 by grind] at h
    exact h
  have hsum : R.ofRat ((46 : Rat) / 100) < R.ofRat 2 * Y2 + R.ofRat ((1 : Rat) / 2) := by
    have h := R.add_lt_add_of_lt_of_le h2Y2 (R.le_refl (R.ofRat ((1 : Rat) / 2)))
    rw [← R.ofRat_add, show ((-4 : Rat) / 100) + ((1 : Rat) / 2) = (46 : Rat) / 100 by grind] at h
    exact h
  have hfin := R.add_lt_add_of_le_of_lt hsq hsum
  rw [R.zero_add, ← R.add_assoc] at hfin
  rw [R.mul_one]
  exact hfin

end MultiTier4c
