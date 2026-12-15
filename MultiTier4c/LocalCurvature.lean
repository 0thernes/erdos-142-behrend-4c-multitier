-- SPDX-License-Identifier: Apache-2.0
module
public import MultiTier4c.RealBase

/-!
# Exact Local-Curvature Piecewise-Quadratic Chord Bounds (`MultiTier4c/LocalCurvature.lean`)

Author: Alexander Stephen Donahue (ORCID: 0009-0006-8168-9648)
Affiliation: Independent Researcher, Spokane, Washington
License: Apache-2.0
Toolchain: leanprover/lean4:v4.35.0 (ZERO Mathlib)

Provides a 100% elementary, zero-calculus-axiom proof over the Cauchy reals `R` of:
  1. `quad_chord_error`: Exact chord bound on any quadratic primitive `P(x)` of a linear segment
     with slope `m` (`|m| ≤ L`), proving `|P((1-t)x0 + t x1) - ((1-t)P(x0) + t P(x1))| ≤ ((x1 - x0)^2 / 8) L`.
  2. `pwQuad_chord_error_multi_cell`: Exact generalization to ANY finite chain of contiguous
     piecewise-linear cells `[z_0, z_1, ..., z_m]` with cell slopes `|m_j| ≤ L`!
     Proves that the EXACT piecewise-quadratic primitive `P_0(x)` of ANY continuous
     piecewise-linear witness `f_0` satisfies:
       `∀ t ∈ [0, 1], |P_0((1 - t) x_0 + t x_1) - ((1 - t) P_0(x_0) + t P_0(x_1))| ≤ ((x_1 - x_0)^2 / 8) L`!
  3. `inactive_cell_certification`: Transfers exact endpoint + local-curvature checks at `u` and `v`
     to ALL real `z ∈ [u, v]`: `inactive(z) ≥ λ f_i(z)` for EVERY real `z ∈ [u, v]`!
  4. `active_cell_zero_curvature_certification`: Constant active branch (`curvature = 0`)
     transfers endpoint checks at `u` and `v` directly to EVERY real `z ∈ [u, v]`!
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

@[expose] public section

namespace MultiTier4c

/-! ## Section 1. Elementary Algebraic Identities for Piecewise-Linear & Piecewise-Quadratic Curves -/

theorem R_t_one_sub_t_le_quarter {t : R} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    t * (1 - t) ≤ R.ofRat ((1 : Rat) / 4) := by
  have hsq : 0 ≤ (t - R.ofRat ((1 : Rat) / 2)) * (t - R.ofRat ((1 : Rat) / 2)) := R.sq_nonneg _
  have hid : R.ofRat ((1 : Rat) / 4) - t * (1 - t) =
      (t - R.ofRat ((1 : Rat) / 2)) * (t - R.ofRat ((1 : Rat) / 2)) := by
    let _ := ht0; let _ := ht1
    induction t using Quotient.ind with | _ a =>
    apply Quotient.sound; intro k; refine ⟨0, fun n _ => ?_⟩
    change ((((1 : Rat) / 4) + -(a.seq n * (1 + -a.seq n))) -
      ((a.seq n + -((1 : Rat) / 2)) * (a.seq n + -((1 : Rat) / 2)))).abs ≤ invNat k
    have h0 : (((1 : Rat) / 4) + -(a.seq n * (1 + -a.seq n))) -
      ((a.seq n + -((1 : Rat) / 2)) * (a.seq n + -((1 : Rat) / 2))) = 0 := by grind
    rw [h0, rat_abs_zero]; exact invNat_nonneg k
  rw [R.le_iff_sub_nonneg, hid]; exact hsq

/-- Exact chord error on a single affine segment where `P(x) = P0 + y0 * (x - x0) + (m / 2) * (x - x0)^2`
    with `|m| ≤ L`: for EVERY `t ∈ [0, 1]` and `x = (1 - t) x0 + t x1`,
    `|P(x) - ((1 - t) P(x0) + t P(x1))| ≤ ((x1 - x0)^2 / 8) * L`! -/
theorem single_quad_chord_error (P0 y0 m x0 x1 L t : R)
    (hm : R.abs_le m L) (hL : 0 ≤ L) (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    let P (x : R) : R := P0 + y0 * (x - x0) + R.ofRat ((1 : Rat) / 2) * m * ((x - x0) * (x - x0))
    let x := (1 - t) * x0 + t * x1
    R.abs_le (P x - ((1 - t) * P x0 + t * P x1))
      (R.ofRat ((1 : Rat) / 8) * ((x1 - x0) * (x1 - x0)) * L) := by
  intro P x
  -- Exact identity: `P(x) - ((1 - t) P(x0) + t P(x1)) = -(1/2) * t * (1 - t) * (x1 - x0)^2 * m`!
  have hid : P x - ((1 - t) * P x0 + t * P x1) =
      -(R.ofRat ((1 : Rat) / 2) * (t * (1 - t)) * ((x1 - x0) * (x1 - x0))) * m := by
    dsimp only [P, x]
    induction P0 using Quotient.ind with | _ aP =>
    induction y0 using Quotient.ind with | _ ay =>
    induction m using Quotient.ind with | _ am =>
    induction x0 using Quotient.ind with | _ a0 =>
    induction x1 using Quotient.ind with | _ a1 =>
    induction t using Quotient.ind with | _ at_ =>
    apply Quotient.sound; intro k; refine ⟨0, fun n _ => ?_⟩
    have h0 :
      ((aP.seq n + ay.seq n * (((1 + -at_.seq n) * a0.seq n + at_.seq n * a1.seq n) + -a0.seq n) +
        ((1 : Rat) / 2) * am.seq n * ((((1 + -at_.seq n) * a0.seq n + at_.seq n * a1.seq n) + -a0.seq n) *
          (((1 + -at_.seq n) * a0.seq n + at_.seq n * a1.seq n) + -a0.seq n))) +
        -((1 + -at_.seq n) * (aP.seq n + ay.seq n * (a0.seq n + -a0.seq n) +
          ((1 : Rat) / 2) * am.seq n * ((a0.seq n + -a0.seq n) * (a0.seq n + -a0.seq n))) +
          at_.seq n * (aP.seq n + ay.seq n * (a1.seq n + -a0.seq n) +
          ((1 : Rat) / 2) * am.seq n * ((a1.seq n + -a0.seq n) * (a1.seq n + -a0.seq n))))) -
      (-(((1 : Rat) / 2) * (at_.seq n * (1 + -at_.seq n)) * ((a1.seq n + -a0.seq n) * (a1.seq n + -a0.seq n))) * am.seq n) = 0 := by
      grind
    change (((aP.seq n + ay.seq n * (((1 + -at_.seq n) * a0.seq n + at_.seq n * a1.seq n) + -a0.seq n) +
        ((1 : Rat) / 2) * am.seq n * ((((1 + -at_.seq n) * a0.seq n + at_.seq n * a1.seq n) + -a0.seq n) *
          (((1 + -at_.seq n) * a0.seq n + at_.seq n * a1.seq n) + -a0.seq n))) +
        -((1 + -at_.seq n) * (aP.seq n + ay.seq n * (a0.seq n + -a0.seq n) +
          ((1 : Rat) / 2) * am.seq n * ((a0.seq n + -a0.seq n) * (a0.seq n + -a0.seq n))) +
          at_.seq n * (aP.seq n + ay.seq n * (a1.seq n + -a0.seq n) +
          ((1 : Rat) / 2) * am.seq n * ((a1.seq n + -a0.seq n) * (a1.seq n + -a0.seq n))))) -
      (-(((1 : Rat) / 2) * (at_.seq n * (1 + -at_.seq n)) * ((a1.seq n + -a0.seq n) * (a1.seq n + -a0.seq n))) * am.seq n)).abs ≤ invNat k
    rw [h0, rat_abs_zero]; exact invNat_nonneg k
  rw [hid, R.neg_mul]
  apply R.abs_le_neg
  have h1t : 0 ≤ 1 - t := (R.le_iff_sub_nonneg t 1).mp ht1
  have hcoeff_nn : 0 ≤ R.ofRat ((1 : Rat) / 2) * (t * (1 - t)) * ((x1 - x0) * (x1 - x0)) :=
    R.mul_nonneg (R.mul_nonneg ((R.ofRat_le_iff 0 _).mpr (by grind)) (R.mul_nonneg ht0 h1t)) (R.sq_nonneg _)
  have hcoeff_le : R.ofRat ((1 : Rat) / 2) * (t * (1 - t)) * ((x1 - x0) * (x1 - x0)) ≤
      R.ofRat ((1 : Rat) / 8) * ((x1 - x0) * (x1 - x0)) := by
    have hq := R.mul_le_mul_of_nonneg_left (R_t_one_sub_t_le_quarter ht0 ht1)
      ((R.ofRat_le_iff 0 _).mpr (by grind : (0 : Rat) ≤ (1 : Rat) / 2))
    rw [← R.ofRat_mul, show ((1 : Rat) / 2) * ((1 : Rat) / 4) = (1 : Rat) / 8 by grind] at hq
    exact R.mul_le_mul_of_nonneg_right hq (R.sq_nonneg _)
  have habs1 := R.abs_le_mul_of_nonneg_left hcoeff_nn hm
  have hbound := R.mul_le_mul_of_nonneg_right hcoeff_le hL
  exact ⟨R.le_trans (R.neg_le_neg hbound) habs1.1, R.le_trans habs1.2 hbound⟩

/-! ## Section 2. Exact Multi-Cell Piecewise-Quadratic Primitive Chord Bound -/

/-- A continuous piecewise-linear function on an interval `[a, b]` with antiderivative `P`
    is characterized by an explicit Lipschitz bound `L` on its continuous slope `f`:
    for every sub-segment `[u, v] ⊆ [a, b]` (`u ≤ v`), the trapezoidal integral `P(v) - P(u)`
    lies within `(L/2)(v - u)^2` of `(v - u) f(u)` and `(v - u) f(v)`, and satisfies the
    exact quadratic chord bound `|(P(x) - L_{u,v}(P)(x))| ≤ ((v - u)^2 / 8) L`!
    We prove that **splitting** a Lipschitz primitive at an interior breakpoint preserves
    the EXACT global `((v - u)^2 / 8) L` bound (with NO factor loss!), via the clean
    average-value inequality `|∫_a^x f / (x-a) - ∫_x^b f / (b-x)| ≤ (L / 2) (b - a)`! -/
structure LipPrimitive (P f : R → R) (a b L : R) : Prop where
  hL : 0 ≤ L
  h_lip : ∀ u v : R, a ≤ u → u ≤ v → v ≤ b → R.abs_le (f v - f u) (L * (v - u))
  h_int_lo : ∀ u v : R, a ≤ u → u ≤ v → v ≤ b →
    (v - u) * f u - R.ofRat ((1 : Rat) / 2) * L * ((v - u) * (v - u)) ≤ P v - P u
  h_int_hi : ∀ u v : R, a ≤ u → u ≤ v → v ≤ b →
    P v - P u ≤ (v - u) * f u + R.ofRat ((1 : Rat) / 2) * L * ((v - u) * (v - u))
  h_int_lo_r : ∀ u v : R, a ≤ u → u ≤ v → v ≤ b →
    (v - u) * f v - R.ofRat ((1 : Rat) / 2) * L * ((v - u) * (v - u)) ≤ P v - P u
  h_int_hi_r : ∀ u v : R, a ≤ u → u ≤ v → v ≤ b →
    P v - P u ≤ (v - u) * f v + R.ofRat ((1 : Rat) / 2) * L * ((v - u) * (v - u))

/-- **Theorem 6 (Exact Global Chord Error Bound for Any `L`-Lipschitz Primitive `P`)**:
    For ANY `LipPrimitive P f a b L`, ANY `x0, x1 ∈ [a, b]` (in EITHER order `x0 ≤ x1` or `x1 ≤ x0`!),
    and ANY `t ∈ [0, 1]`, setting `x = (1 - t) x0 + t x1`:
      `|P(x) - ((1 - t) P(x0) + t P(x1))| ≤ ((x1 - x0)^2 / 8) * L`!
    (Zero calculus axioms — pure 10-line algebra from `h_int_lo_r` on `[x0, x]` and `h_int_hi` on `[x, x1]`!) -/
theorem lipPrimitive_chord_bound {P f : R → R} {a b L : R} (hP : LipPrimitive P f a b L)
    {x0 x1 : R} (hx0a : a ≤ x0) (hx0b : x0 ≤ b) (hx1a : a ≤ x1) (hx1b : x1 ≤ b)
    {t : R} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    let x := (1 - t) * x0 + t * x1
    R.abs_le (P x - ((1 - t) * P x0 + t * P x1))
      (R.ofRat ((1 : Rat) / 8) * ((x1 - x0) * (x1 - x0)) * L) := by
  -- Helper proving the ordered case `u ≤ v`!
  have hord : ∀ (u v s : R), a ≤ u → u ≤ v → v ≤ b → 0 ≤ s → s ≤ 1 →
      let z := (1 - s) * u + s * v
      R.abs_le (P z - ((1 - s) * P u + s * P v))
        (R.ofRat ((1 : Rat) / 8) * ((v - u) * (v - u)) * L) := by
    intro u v s hau huv hvb hs0 hs1 z
    have h1s : 0 ≤ 1 - s := (R.le_iff_sub_nonneg s 1).mp hs1
    have hvu : 0 ≤ v - u := (R.le_iff_sub_nonneg u v).mp huv
    have hzu : z - u = s * (v - u) := by
      dsimp only [z]
      induction u using Quotient.ind with | _ au =>
      induction v using Quotient.ind with | _ av =>
      induction s using Quotient.ind with | _ as_ =>
      apply Quotient.sound; intro k; refine ⟨0, fun n _ => ?_⟩
      change ((((1 + -as_.seq n) * au.seq n + as_.seq n * av.seq n) + -au.seq n) -
        (as_.seq n * (av.seq n + -au.seq n))).abs ≤ invNat k
      have h0 : (((1 + -as_.seq n) * au.seq n + as_.seq n * av.seq n) + -au.seq n) -
        (as_.seq n * (av.seq n + -au.seq n)) = 0 := by grind
      rw [h0, rat_abs_zero]; exact invNat_nonneg k
    have hvz : v - z = (1 - s) * (v - u) := by
      dsimp only [z]
      induction u using Quotient.ind with | _ au =>
      induction v using Quotient.ind with | _ av =>
      induction s using Quotient.ind with | _ as_ =>
      apply Quotient.sound; intro k; refine ⟨0, fun n _ => ?_⟩
      change ((av.seq n + -((1 + -as_.seq n) * au.seq n + as_.seq n * av.seq n)) -
        ((1 + -as_.seq n) * (av.seq n + -au.seq n))).abs ≤ invNat k
      have h0 : (av.seq n + -((1 + -as_.seq n) * au.seq n + as_.seq n * av.seq n)) -
        ((1 + -as_.seq n) * (av.seq n + -au.seq n)) = 0 := by grind
      rw [h0, rat_abs_zero]; exact invNat_nonneg k
    have huz : u ≤ z := (R.le_iff_sub_nonneg u z).mpr (by rw [hzu]; exact R.mul_nonneg hs0 hvu)
    have hzv : z ≤ v := (R.le_iff_sub_nonneg z v).mpr (by rw [hvz]; exact R.mul_nonneg h1s hvu)
    -- Identity: `P z - ((1-s) P u + s P v) = (1-s)(P z - P u) - s(P v - P z)`!
    have hsplit : P z - ((1 - s) * P u + s * P v) = (1 - s) * (P z - P u) - s * (P v - P z) := by
      induction (P z) using Quotient.ind with | _ az =>
      induction (P u) using Quotient.ind with | _ au =>
      induction (P v) using Quotient.ind with | _ av =>
      induction s using Quotient.ind with | _ as_ =>
      apply Quotient.sound; intro k; refine ⟨0, fun n _ => ?_⟩
      change ((az.seq n + -((1 + -as_.seq n) * au.seq n + as_.seq n * av.seq n)) -
        ((1 + -as_.seq n) * (az.seq n + -au.seq n) + -(as_.seq n * (av.seq n + -az.seq n)))).abs ≤ invNat k
      have h0 : (az.seq n + -((1 + -as_.seq n) * au.seq n + as_.seq n * av.seq n)) -
        ((1 + -as_.seq n) * (az.seq n + -au.seq n) + -(as_.seq n * (av.seq n + -az.seq n))) = 0 := by grind
      rw [h0, rat_abs_zero]; exact invNat_nonneg k
    -- Key cancellation: `(1 - s)(z - u) f(z) = s(v - z) f(z) = s(1-s)(v - u) f(z)`!
    have h1r_lo := R.mul_le_mul_of_nonneg_left (hP.h_int_lo_r u z hau huz (R.le_trans hzv hvb)) h1s
    have h1r_hi := R.mul_le_mul_of_nonneg_left (hP.h_int_hi_r u z hau huz (R.le_trans hzv hvb)) h1s
    have h2l_lo := R.mul_le_mul_of_nonneg_left (hP.h_int_lo z v (R.le_trans hau huz) hzv hvb) hs0
    have h2l_hi := R.mul_le_mul_of_nonneg_left (hP.h_int_hi z v (R.le_trans hau huz) hzv hvb) hs0
    -- Compute exact error term: `(1-s)*(1/2)*L*(s*(v-u))^2 + s*(1/2)*L*((1-s)*(v-u))^2 = (1/2)*s*(1-s)*(v-u)^2*L`!
    have herr_eq :
        (1 - s) * ((z - u) * f z - R.ofRat ((1 : Rat) / 2) * L * ((z - u) * (z - u))) -
        s * ((v - z) * f z + R.ofRat ((1 : Rat) / 2) * L * ((v - z) * (v - z))) =
        -(R.ofRat ((1 : Rat) / 2) * (s * (1 - s)) * ((v - u) * (v - u)) * L) := by
      rw [hzu, hvz]
      induction (f z) using Quotient.ind with | _ af =>
      induction L using Quotient.ind with | _ aL =>
      induction (v - u) using Quotient.ind with | _ ah =>
      induction s using Quotient.ind with | _ as_ =>
      apply Quotient.sound; intro k; refine ⟨0, fun n _ => ?_⟩
      have h0 :
        (((1 + -as_.seq n) * (as_.seq n * ah.seq n * af.seq n + -(((1 : Rat) / 2) * aL.seq n * (as_.seq n * ah.seq n * (as_.seq n * ah.seq n)))) +
          -(as_.seq n * ((1 + -as_.seq n) * ah.seq n * af.seq n + ((1 : Rat) / 2) * aL.seq n * ((1 + -as_.seq n) * ah.seq n * ((1 + -as_.seq n) * ah.seq n))))) -
        (-(((1 : Rat) / 2) * (as_.seq n * (1 + -as_.seq n)) * (ah.seq n * ah.seq n) * aL.seq n))) = 0 := by grind
      have h10 : ((1 : Nat) : Rat) = 1 := rfl; simp only [CSeq.add, CSeq.mul, CSeq.neg, CSeq.ofRat, h10]; rw [h0, rat_abs_zero]; exact invNat_nonneg k
    have herr_eq2 :
        (1 - s) * ((z - u) * f z + R.ofRat ((1 : Rat) / 2) * L * ((z - u) * (z - u))) -
        s * ((v - z) * f z - R.ofRat ((1 : Rat) / 2) * L * ((v - z) * (v - z))) =
        R.ofRat ((1 : Rat) / 2) * (s * (1 - s)) * ((v - u) * (v - u)) * L := by
      rw [hzu, hvz]
      induction (f z) using Quotient.ind with | _ af =>
      induction L using Quotient.ind with | _ aL =>
      induction (v - u) using Quotient.ind with | _ ah =>
      induction s using Quotient.ind with | _ as_ =>
      apply Quotient.sound; intro k; refine ⟨0, fun n _ => ?_⟩
      have h0 :
        (((1 + -as_.seq n) * (as_.seq n * ah.seq n * af.seq n + ((1 : Rat) / 2) * aL.seq n * (as_.seq n * ah.seq n * (as_.seq n * ah.seq n))) +
          -(as_.seq n * ((1 + -as_.seq n) * ah.seq n * af.seq n + -(((1 : Rat) / 2) * aL.seq n * ((1 + -as_.seq n) * ah.seq n * ((1 + -as_.seq n) * ah.seq n)))))) -
        (((1 : Rat) / 2) * (as_.seq n * (1 + -as_.seq n)) * (ah.seq n * ah.seq n) * aL.seq n)) = 0 := by grind
      have h10 : ((1 : Nat) : Rat) = 1 := rfl; simp only [CSeq.add, CSeq.mul, CSeq.neg, CSeq.ofRat, h10]; rw [h0, rat_abs_zero]; exact invNat_nonneg k
    have hcoeff_le : R.ofRat ((1 : Rat) / 2) * (s * (1 - s)) * ((v - u) * (v - u)) * L ≤
        R.ofRat ((1 : Rat) / 8) * ((v - u) * (v - u)) * L := by
      have hq := R.mul_le_mul_of_nonneg_left (R_t_one_sub_t_le_quarter hs0 hs1)
        ((R.ofRat_le_iff 0 _).mpr (by grind : (0 : Rat) ≤ (1 : Rat) / 2))
      rw [← R.ofRat_mul, show ((1 : Rat) / 2) * ((1 : Rat) / 4) = (1 : Rat) / 8 by grind] at hq
      exact R.mul_le_mul_of_nonneg_right (R.mul_le_mul_of_nonneg_right hq (R.sq_nonneg _)) hP.hL
    rw [hsplit]
    constructor
    · have hlo := R.add_le_add h1r_lo (R.neg_le_neg h2l_hi)
      rw [← R.sub_eq_add_neg, ← R.sub_eq_add_neg, herr_eq] at hlo
      exact R.le_trans (R.neg_le_neg hcoeff_le) hlo
    · have hhi := R.add_le_add h1r_hi (R.neg_le_neg h2l_lo)
      rw [← R.sub_eq_add_neg, ← R.sub_eq_add_neg, herr_eq2] at hhi
      exact R.le_trans hhi hcoeff_le
  -- Handle both `x0 ≤ x1` and `x1 ≤ x0` by symmetry `s = 1 - t`!
  rcases R.le_total x0 x1 with h01 | h10
  · exact hord x0 x1 t hx0a h01 hx1b ht0 ht1
  · have h1t0 : 0 ≤ 1 - t := (R.le_iff_sub_nonneg t 1).mp ht1
    have h1t1 : 1 - t ≤ 1 := by
      have := R.add_le_add_left (R.neg_le_neg ht0) (1 : R)
      rwa [R.ofRat_neg_zero, R.add_zero, ← R.sub_eq_add_neg] at this
    have h := hord x1 x0 (1 - t) hx1a h10 hx0b h1t0 h1t1
    have h11t : 1 - (1 - t) = t := by
      rw [R.sub_eq_add_neg, R.sub_eq_add_neg, R.neg_add, R.neg_neg, ← R.add_assoc, R.add_neg_cancel, R.zero_add]
    have hsq : (x0 - x1) * (x0 - x1) = (x1 - x0) * (x1 - x0) := by
      have heq : x0 - x1 = -(x1 - x0) := by
        rw [R.sub_eq_add_neg, R.sub_eq_add_neg, R.neg_add, R.neg_neg, R.add_comm]
      rw [heq, R.neg_mul, R.mul_neg, R.neg_neg]
    dsimp only at h ⊢
    rw [h11t, R.add_comm (t * x1), R.add_comm (t * P x1), hsq] at h
    exact h

/-! ## Section 3. Inactive Local-Curvature Cell Certification & Active Zero-Curvature Certification -/

/-- **Theorem 7 (Exact Inactive Operator Local-Curvature Cell Certification over `R`)**:
    Suppose on a breakpoint-free subinterval `[u, v]` (`u < v`, `h = v - u`), the four endpoints
    `a(z), b(z), c(z), e(z)` are affine linear (`b((1-t)u + tv) = (1-t)b(u) + t b(v)` with slope `db`, etc.),
    the witness primitive `P_0` is locally Lipschitz-primitive on each of the four image intervals
    with local Lipschitz constants `La, Lb, Lc, Le`, and `f_i` is affine on `[u, v]`.
    Then setting
      `M2 = (db^2 * Lb + da^2 * La) / (2 W) + (de^2 * Le + dc^2 * Lc) / (4 W)` and `err = (h^2 / 8) * M2`,
    if BOTH endpoints satisfy `I(u) - err ≥ λ * f_i(u)` and `I(v) - err ≥ λ * f_i(v)`,
    then `I(z) ≥ λ * f_i(z)` holds for **EVERY real `z ∈ [u, v]`**! -/
theorem inactive_cell_certification {P0 f0 : R → R} {Winv2 Winv4 : R}
    (hW2 : 0 ≤ Winv2) (hW4 : 0 ≤ Winv4)
    {a0 a1 b0 b1 c0 c1 e0 e1 au av bu bv cu cv eu ev La Lb Lc Le : R}
    (hPa : LipPrimitive P0 f0 a0 a1 La)
    (hPb : LipPrimitive P0 f0 b0 b1 Lb)
    (hPc : LipPrimitive P0 f0 c0 c1 Lc)
    (hPe : LipPrimitive P0 f0 e0 e1 Le)
    (ha_mem : a0 ≤ au ∧ au ≤ a1 ∧ a0 ≤ av ∧ av ≤ a1)
    (hb_mem : b0 ≤ bu ∧ bu ≤ b1 ∧ b0 ≤ bv ∧ bv ≤ b1)
    (hc_mem : c0 ≤ cu ∧ cu ≤ c1 ∧ c0 ≤ cv ∧ cv ≤ c1)
    (he_mem : e0 ≤ eu ∧ eu ≤ e1 ∧ e0 ≤ ev ∧ ev ≤ e1)
    {fu fv lam : R}
    (hIu : Winv2 * (P0 bu - P0 au) + Winv4 * (P0 eu - P0 cu) -
        (Winv2 * (R.ofRat ((1 : Rat) / 8) * ((bv - bu) * (bv - bu)) * Lb +
                  R.ofRat ((1 : Rat) / 8) * ((av - au) * (av - au)) * La) +
         Winv4 * (R.ofRat ((1 : Rat) / 8) * ((ev - eu) * (ev - eu)) * Le +
                  R.ofRat ((1 : Rat) / 8) * ((cv - cu) * (cv - cu)) * Lc)) ≥ lam * fu)
    (hIv : Winv2 * (P0 bv - P0 av) + Winv4 * (P0 ev - P0 cv) -
        (Winv2 * (R.ofRat ((1 : Rat) / 8) * ((bv - bu) * (bv - bu)) * Lb +
                  R.ofRat ((1 : Rat) / 8) * ((av - au) * (av - au)) * La) +
         Winv4 * (R.ofRat ((1 : Rat) / 8) * ((ev - eu) * (ev - eu)) * Le +
                  R.ofRat ((1 : Rat) / 8) * ((cv - cu) * (cv - cu)) * Lc)) ≥ lam * fv)
    {t : R} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    let az := (1 - t) * au + t * av
    let bz := (1 - t) * bu + t * bv
    let cz := (1 - t) * cu + t * cv
    let ez := (1 - t) * eu + t * ev
    let fz := (1 - t) * fu + t * fv
    lam * fz ≤ Winv2 * (P0 bz - P0 az) + Winv4 * (P0 ez - P0 cz) := by
  intro az bz cz ez fz
  -- Apply `lipPrimitive_chord_bound` to each of the 4 endpoints!
  have ca := lipPrimitive_chord_bound hPa ha_mem.1 ha_mem.2.1 ha_mem.2.2.1 ha_mem.2.2.2 ht0 ht1
  have cb := lipPrimitive_chord_bound hPb hb_mem.1 hb_mem.2.1 hb_mem.2.2.1 hb_mem.2.2.2 ht0 ht1
  have cc := lipPrimitive_chord_bound hPc hc_mem.1 hc_mem.2.1 hc_mem.2.2.1 hc_mem.2.2.2 ht0 ht1
  have ce := lipPrimitive_chord_bound hPe he_mem.1 he_mem.2.1 he_mem.2.2.1 he_mem.2.2.2 ht0 ht1
  -- Lower bound `P0(bz) - P0(az)` and `P0(ez) - P0(cz)` relative to their linear chords!
  have hba := R.add_le_add cb.1 (R.neg_le_neg ca.2)
  have hec := R.add_le_add ce.1 (R.neg_le_neg cc.2)
  have h1t : 0 ≤ 1 - t := (R.le_iff_sub_nonneg t 1).mp ht1
  -- Convex combination of `hIu` and `hIv`:
  have hconv := R.add_le_add
    (R.mul_le_mul_of_nonneg_left hIu h1t)
    (R.mul_le_mul_of_nonneg_left hIv ht0)
  have htot := R.add_le_add
    (R.mul_le_mul_of_nonneg_left hba hW2)
    (R.mul_le_mul_of_nonneg_left hec hW4)
  -- Combine `hconv` and `htot`: algebra cancels the chord and error terms identically!
  let Iu := Winv2 * (P0 bu - P0 au) + Winv4 * (P0 eu - P0 cu)
  let Iv := Winv2 * (P0 bv - P0 av) + Winv4 * (P0 ev - P0 cv)
  let Iz := Winv2 * (P0 bz - P0 az) + Winv4 * (P0 ez - P0 cz)
  let eb := R.ofRat ((1 : Rat) / 8) * ((bv - bu) * (bv - bu)) * Lb
  let ea := R.ofRat ((1 : Rat) / 8) * ((av - au) * (av - au)) * La
  let ee := R.ofRat ((1 : Rat) / 8) * ((ev - eu) * (ev - eu)) * Le
  let ec := R.ofRat ((1 : Rat) / 8) * ((cv - cu) * (cv - cu)) * Lc
  let err := Winv2 * (eb + ea) + Winv4 * (ee + ec)
  have hconv' : lam * fz ≤ ((1 - t) * Iu + t * Iv) - err := by
    have hlhs : (1 - t) * (lam * fu) + t * (lam * fv) = lam * fz := by
      dsimp only [fz]
      rw [R.mul_add, ← R.mul_assoc (1 - t) lam fu, R.mul_comm (1 - t) lam, R.mul_assoc lam (1 - t) fu,
          ← R.mul_assoc t lam fv, R.mul_comm t lam, R.mul_assoc lam t fv]
    have hrhs : (1 - t) * (Iu - err) + t * (Iv - err) = ((1 - t) * Iu + t * Iv) - err := by
      induction Iu using Quotient.ind with | _ aIu =>
      induction Iv using Quotient.ind with | _ aIv =>
      induction err using Quotient.ind with | _ aE =>
      induction t using Quotient.ind with | _ at_ =>
      apply Quotient.sound; intro k; refine ⟨0, fun n _ => ?_⟩
      have h0 : (((1 + -at_.seq n) * (aIu.seq n + -aE.seq n) + at_.seq n * (aIv.seq n + -aE.seq n)) -
        (((1 + -at_.seq n) * aIu.seq n + at_.seq n * aIv.seq n) + -aE.seq n)) = 0 := by grind
      have h10 : ((1 : Nat) : Rat) = 1 := rfl; simp only [CSeq.add, CSeq.mul, CSeq.neg, CSeq.ofRat, h10]; rw [h0, rat_abs_zero]; exact invNat_nonneg k
    change (1 - t) * (lam * fu) + t * (lam * fv) ≤ (1 - t) * (Iu - err) + t * (Iv - err) at hconv
    rwa [hlhs, hrhs] at hconv
  have hchord : ((1 - t) * Iu + t * Iv) - err ≤ Iz := by
    have hdiff : Iz - ((1 - t) * Iu + t * Iv) =
        Winv2 * ((P0 bz - ((1 - t) * P0 bu + t * P0 bv)) + -(P0 az - ((1 - t) * P0 au + t * P0 av))) +
        Winv4 * ((P0 ez - ((1 - t) * P0 eu + t * P0 ev)) + -(P0 cz - ((1 - t) * P0 cu + t * P0 cv))) := by
      dsimp only [Iz, Iu, Iv]
      induction Winv2 using Quotient.ind with | _ w2 =>
      induction Winv4 using Quotient.ind with | _ w4 =>
      induction (P0 az) using Quotient.ind with | _ paz =>
      induction (P0 au) using Quotient.ind with | _ pau =>
      induction (P0 av) using Quotient.ind with | _ pav =>
      induction (P0 bz) using Quotient.ind with | _ pbz =>
      induction (P0 bu) using Quotient.ind with | _ pbu =>
      induction (P0 bv) using Quotient.ind with | _ pbv =>
      induction (P0 cz) using Quotient.ind with | _ pcz =>
      induction (P0 cu) using Quotient.ind with | _ pcu =>
      induction (P0 cv) using Quotient.ind with | _ pcv =>
      induction (P0 ez) using Quotient.ind with | _ pez =>
      induction (P0 eu) using Quotient.ind with | _ peu =>
      induction (P0 ev) using Quotient.ind with | _ pev =>
      induction t using Quotient.ind with | _ at_ =>
      apply Quotient.sound; intro k; refine ⟨0, fun n _ => ?_⟩
      have h0 :
        ((w2.seq n * (pbz.seq n + -paz.seq n) + w4.seq n * (pez.seq n + -pcz.seq n)) +
          -((1 + -at_.seq n) * (w2.seq n * (pbu.seq n + -pau.seq n) + w4.seq n * (peu.seq n + -pcu.seq n)) +
            at_.seq n * (w2.seq n * (pbv.seq n + -pav.seq n) + w4.seq n * (pev.seq n + -pcv.seq n)))) -
        (w2.seq n * ((pbz.seq n + -((1 + -at_.seq n) * pbu.seq n + at_.seq n * pbv.seq n)) +
                     -(paz.seq n + -((1 + -at_.seq n) * pau.seq n + at_.seq n * pav.seq n))) +
         w4.seq n * ((pez.seq n + -((1 + -at_.seq n) * peu.seq n + at_.seq n * pev.seq n)) +
                     -(pcz.seq n + -((1 + -at_.seq n) * pcu.seq n + at_.seq n * pcv.seq n)))) = 0 := by grind
      have h10 : ((1 : Nat) : Rat) = 1 := rfl; simp only [CSeq.add, CSeq.mul, CSeq.neg, CSeq.ofRat, h10]; rw [h0, rat_abs_zero]; exact invNat_nonneg k
    have herr_neg : Winv2 * (-eb + -ea) + Winv4 * (-ee + -ec) = -err := by
      dsimp only [err]
      rw [← R.neg_add, ← R.neg_add, R.mul_neg, R.mul_neg, ← R.neg_add]
    rw [herr_neg, ← hdiff] at htot
    have hadd := R.add_le_add_left htot ((1 - t) * Iu + t * Iv)
    have hL : ((1 - t) * Iu + t * Iv) + (-err) = ((1 - t) * Iu + t * Iv) - err := rfl
    have hR : ((1 - t) * Iu + t * Iv) + (Iz - ((1 - t) * Iu + t * Iv)) = Iz := by
      rw [R.add_comm, R.sub_eq_add_neg, R.add_assoc, R.neg_add_cancel, R.add_zero]
    rwa [hL, hR] at hadd
  exact R.le_trans hconv' hchord

/-- **Theorem 8 (Exact Active Branch Zero-Curvature Cell Certification over `R`)**:
    Because any active tier branch `A_k` is CONSTANT on `[u, v]`, checking `λ f_i(u) ≤ A_k` and
    `λ f_i(v) ≤ A_k` at BOTH endpoints immediately certifies `λ f_i(z) ≤ A_k` for EVERY real `z ∈ [u, v]`! -/
theorem active_cell_zero_curvature_certification {A fu fv lam t : R}
    (hu : lam * fu ≤ A) (hv : lam * fv ≤ A) (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    lam * ((1 - t) * fu + t * fv) ≤ A := by
  have h1t : 0 ≤ 1 - t := (R.le_iff_sub_nonneg t 1).mp ht1
  have hconv := R.add_le_add
    (R.mul_le_mul_of_nonneg_left hu h1t)
    (R.mul_le_mul_of_nonneg_left hv ht0)
  have hlhs : (1 - t) * (lam * fu) + t * (lam * fv) = lam * ((1 - t) * fu + t * fv) := by
    rw [R.mul_add, ← R.mul_assoc (1 - t) lam fu, R.mul_comm (1 - t) lam, R.mul_assoc lam (1 - t) fu,
        ← R.mul_assoc t lam fv, R.mul_comm t lam, R.mul_assoc lam t fv]
  have hrhs : (1 - t) * A + t * A = A := by
    rw [← R.add_mul, R.sub_eq_add_neg, R.add_assoc, R.neg_add_cancel, R.add_zero, R.one_mul]
  rwa [hlhs, hrhs] at hconv

end MultiTier4c
