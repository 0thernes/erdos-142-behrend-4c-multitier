-- SPDX-License-Identifier: Apache-2.0
module
public import Std
import MultiTier4c

/-!
# Palomar Verified Solution File (`PalomarSolution.lean`)

Author: Alexander Stephen Donahue (ORCID: 0009-0006-8168-9648)
Affiliation: Independent Researcher, Spokane, Washington
License: Apache-2.0
Toolchain: leanprover/lean4:v4.35.0 (ZERO Mathlib)

Discharges all five `PalomarChallenge.lean` theorem statements with ZERO `sorry`,
ZERO `admit`, ZERO `native_decide`, and ZERO custom axioms, strictly within
`[propext, Classical.choice, Quot.sound]`, by bridging cleanly to `MultiTier4c`.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

@[expose] public section

namespace MultiTier4c.Palomar

/-! ## Self-Contained Ordered Cauchy Reals `R` -/

def invNat (k : Nat) : Rat := (1 : Rat) / ((k + 1 : Nat) : Rat)

theorem rat_add_le_add {a b c d : Rat} (h1 : a ≤ b) (h2 : c ≤ d) : a + c ≤ b + d :=
  Rat.le_trans (Rat.add_le_add_right.mpr h1) (Rat.add_le_add_left.mpr h2)

theorem rat_intCast_le {a b : Int} : ((a : Int) : Rat) ≤ ((b : Int) : Rat) ↔ a ≤ b := by
  rw [Rat.le_iff_sub_nonneg, ← Rat.intCast_sub, Rat.intCast_nonneg, Int.sub_nonneg]

theorem rat_natCast_le {a b : Nat} : ((a : Nat) : Rat) ≤ ((b : Nat) : Rat) ↔ a ≤ b := by
  have h1 : ((a : Nat) : Rat) = (((a : Int) : Rat)) := rfl
  have h2 : ((b : Nat) : Rat) = (((b : Int) : Rat)) := rfl
  rw [h1, h2, rat_intCast_le, Int.ofNat_le]

theorem rat_natCast_pos {n : Nat} (h : 0 < n) : (0 : Rat) < (n : Rat) := by
  have hge : (0 : Rat) ≤ (n : Rat) := Rat.natCast_nonneg
  have hne : (n : Rat) ≠ 0 := by
    intro heq
    have hcast : ((n : Int) : Rat) = ((0 : Int) : Rat) := heq
    have h0 : (n : Int) = 0 := Rat.intCast_inj.mp hcast
    exact Nat.ne_of_gt h (Int.ofNat_eq_zero.mp h0)
  exact Rat.lt_of_le_of_ne hge (fun e => hne e.symm)

theorem rat_zero_lt_one : (0 : Rat) < 1 := rat_natCast_pos Nat.zero_lt_one

theorem rat_one_ne_zero : (1 : Rat) ≠ 0 := Rat.ne_of_gt rat_zero_lt_one

theorem rat_div_pos {a b : Rat} (ha : 0 < a) (hb : 0 < b) : 0 < a / b := by
  rw [Rat.div_def]
  exact Rat.mul_pos ha (Rat.inv_pos.mpr hb)

theorem invNat_pos (k : Nat) : (0 : Rat) < invNat k :=
  rat_div_pos rat_zero_lt_one (rat_natCast_pos (Nat.succ_pos k))

theorem invNat_nonneg (k : Nat) : (0 : Rat) ≤ invNat k :=
  Rat.le_of_lt (invNat_pos k)

theorem invNat_zero : invNat 0 = 1 := by
  unfold invNat
  rw [Rat.div_def, Rat.one_mul]
  have h1 : ((0 + 1 : Nat) : Rat) = 1 := rfl
  rw [h1]
  have h2 : (1 : Rat) * (1 : Rat)⁻¹ = 1 := Rat.mul_inv_cancel 1 rat_one_ne_zero
  rw [Rat.one_mul] at h2
  exact h2

theorem rat_two_mul (x : Rat) : (2 : Rat) * x = x + x := by
  have h2 : (2 : Rat) = 1 + 1 := Rat.natCast_add 1 1
  rw [h2, Rat.add_mul, Rat.one_mul]

theorem rat_sub_add_sub (a b c : Rat) : (a - b) + (b - c) = a - c := by
  rw [Rat.sub_eq_add_neg, Rat.sub_eq_add_neg, Rat.sub_eq_add_neg,
      Rat.add_assoc, ← Rat.add_assoc (-b) b (-c), Rat.neg_add_cancel, Rat.zero_add]

theorem rat_add_sub_add (a b c d : Rat) : (a + b) - (c + d) = (a - c) + (b - d) := by
  rw [Rat.sub_eq_add_neg, Rat.sub_eq_add_neg, Rat.sub_eq_add_neg, Rat.neg_add,
      Rat.add_assoc a b (-c + -d), ← Rat.add_assoc b (-c) (-d), Rat.add_comm b (-c),
      Rat.add_assoc (-c) b (-d), ← Rat.add_assoc a (-c) (b + -d)]

theorem rat_neg_sub_neg (a b : Rat) : -a - -b = -(a - b) := by
  rw [Rat.sub_eq_add_neg, Rat.sub_eq_add_neg, Rat.neg_add, Rat.neg_neg]

theorem rat_mul_sub_left (a b c : Rat) : a * (b - c) = a * b - a * c := by
  rw [Rat.sub_eq_add_neg, Rat.sub_eq_add_neg, Rat.mul_add, Rat.mul_neg]

theorem rat_mul_sub_right (a b c : Rat) : (a - b) * c = a * c - b * c := by
  rw [Rat.sub_eq_add_neg, Rat.sub_eq_add_neg, Rat.add_mul, Rat.neg_mul]

theorem rat_mul_sub_mul (a b c d : Rat) : a * b - c * d = (a - c) * b + c * (b - d) := by
  rw [rat_mul_sub_right, rat_mul_sub_left, rat_sub_add_sub]

theorem invNat_add_self (k : Nat) : invNat (2 * k + 1) + invNat (2 * k + 1) = invNat k := by
  unfold invNat
  have h1 : ((2 * k + 1 + 1 : Nat) : Rat) = 2 * ((k + 1 : Nat) : Rat) := by
    have hnat : 2 * k + 1 + 1 = 2 * (k + 1) := by
      rw [Nat.mul_add, Nat.mul_one, Nat.add_assoc]
    rw [hnat, Rat.natCast_mul]
    rfl
  have hpos : (0 : Rat) < ((k + 1 : Nat) : Rat) := rat_natCast_pos (Nat.succ_pos k)
  have hne : ((k + 1 : Nat) : Rat) ≠ 0 := Rat.ne_of_gt hpos
  have h2pos : (0 : Rat) < (2 : Rat) * ((k + 1 : Nat) : Rat) :=
    Rat.mul_pos (rat_natCast_pos (Nat.succ_pos 1)) hpos
  have h2 : (2 : Rat) * ((k + 1 : Nat) : Rat) ≠ 0 := Rat.ne_of_gt h2pos
  rw [h1, Rat.div_def, Rat.div_def, Rat.one_mul, Rat.one_mul]
  have hstep : (2 * ((k + 1 : Nat) : Rat))⁻¹ * (2 * ((k + 1 : Nat) : Rat)) = 1 :=
    Rat.inv_mul_cancel _ h2
  have hstep2 : ((k + 1 : Nat) : Rat)⁻¹ * ((k + 1 : Nat) : Rat) = 1 :=
    Rat.inv_mul_cancel _ hne
  have hgoal : ((2 * ((k + 1 : Nat) : Rat))⁻¹ + (2 * ((k + 1 : Nat) : Rat))⁻¹) *
      ((k + 1 : Nat) : Rat) = ((k + 1 : Nat) : Rat)⁻¹ * ((k + 1 : Nat) : Rat) := by
    rw [hstep2, ← rat_two_mul, Rat.mul_comm (2 : Rat), Rat.mul_assoc, hstep]
  have hcancel := congrArg (· * ((k + 1 : Nat) : Rat)⁻¹) hgoal
  rw [Rat.mul_assoc, Rat.mul_inv_cancel _ hne, Rat.mul_one,
      Rat.mul_assoc, Rat.mul_inv_cancel _ hne, Rat.mul_one] at hcancel
  exact hcancel

theorem rat_eq_num_div_den (q : Rat) : q = (q.num : Rat) / (q.den : Rat) := by
  have h1 : Rat.divInt q.num (q.den : Int) = q := Rat.num_divInt_den q
  have h2 : Rat.divInt q.num (q.den : Int) = (q.num : Rat) / ((q.den : Int) : Rat) :=
    Rat.divInt_eq_div q.num (q.den : Int)
  exact h1.symm.trans h2

theorem rat_neg_nonneg_of_not_nonneg {x : Rat} (h : ¬ (0 : Rat) ≤ x) : 0 ≤ -x := by
  have hlt : x < 0 := Rat.not_le.mp h
  have hneg := Rat.neg_le_neg (Rat.le_of_lt hlt)
  rw [Rat.neg_zero] at hneg
  exact hneg

theorem rat_abs_nonneg (x : Rat) : 0 ≤ x.abs := by
  unfold Rat.abs
  by_cases h : 0 ≤ x
  · simp only [h, ite_true]
  · simp only [h, ite_false]; exact rat_neg_nonneg_of_not_nonneg h

theorem rat_abs_neg (x : Rat) : (-x).abs = x.abs := by
  unfold Rat.abs
  by_cases hx : 0 ≤ x
  · by_cases hnx : 0 ≤ -x
    · simp only [hnx, hx, ite_true]
      have hx0 : x ≤ 0 := by
        have h := Rat.neg_le_neg hnx
        rw [Rat.neg_neg, Rat.neg_zero] at h
        exact h
      have heq : x = 0 := Rat.le_antisymm hx0 hx
      rw [heq, Rat.neg_zero]
    · simp only [hnx, hx, ite_false, ite_true, Rat.neg_neg]
  · have hnx : 0 ≤ -x := rat_neg_nonneg_of_not_nonneg hx
    simp only [hnx, hx, ite_true, ite_false]

theorem rat_abs_le_iff (x b : Rat) : x.abs ≤ b ↔ -b ≤ x ∧ x ≤ b := by
  unfold Rat.abs
  by_cases hx : 0 ≤ x
  · simp only [hx, ite_true]
    constructor
    · intro hxb
      have hb0 : 0 ≤ b := Rat.le_trans hx hxb
      have hnb0 : -b ≤ 0 := by
        have h := Rat.neg_le_neg hb0
        rw [Rat.neg_zero] at h
        exact h
      exact ⟨Rat.le_trans hnb0 hx, hxb⟩
    · intro h; exact h.2
  · simp only [hx, ite_false]
    have hnx0 : 0 ≤ -x := rat_neg_nonneg_of_not_nonneg hx
    constructor
    · intro hnxb
      have hnbx : -b ≤ x := by
        have h := Rat.neg_le_neg hnxb
        rw [Rat.neg_neg] at h
        exact h
      have hb0 : 0 ≤ b := Rat.le_trans hnx0 hnxb
      have hx0 : x ≤ 0 := Rat.le_of_lt (Rat.not_le.mp hx)
      exact ⟨hnbx, Rat.le_trans hx0 hb0⟩
    · intro h
      have h1 := Rat.neg_le_neg h.1
      rw [Rat.neg_neg] at h1
      exact h1

theorem rat_abs_add (x y : Rat) : (x + y).abs ≤ x.abs + y.abs := by
  rw [rat_abs_le_iff]
  have hx := (rat_abs_le_iff x x.abs).mp Rat.le_refl
  have hy := (rat_abs_le_iff y y.abs).mp Rat.le_refl
  constructor
  · rw [Rat.neg_add]
    exact rat_add_le_add hx.1 hy.1
  · exact rat_add_le_add hx.2 hy.2

theorem rat_abs_sub_comm (x y : Rat) : (x - y).abs = (y - x).abs := by
  rw [← Rat.neg_sub, rat_abs_neg]

theorem rat_abs_of_nonneg {x : Rat} (hx : 0 ≤ x) : x.abs = x := by
  unfold Rat.abs; simp only [hx, ite_true]

theorem rat_abs_of_nonpos {x : Rat} (hx : x ≤ 0) : x.abs = -x := by
  have hnx : 0 ≤ -x := by
    have h := Rat.neg_le_neg hx
    rw [Rat.neg_zero] at h
    exact h
  rw [← rat_abs_neg x, rat_abs_of_nonneg hnx]

theorem rat_abs_mul (x y : Rat) : (x * y).abs = x.abs * y.abs := by
  by_cases hx : 0 ≤ x
  · by_cases hy : 0 ≤ y
    · rw [rat_abs_of_nonneg (Rat.mul_nonneg hx hy), rat_abs_of_nonneg hx, rat_abs_of_nonneg hy]
    · have hy0 : y ≤ 0 := Rat.le_of_lt (Rat.not_le.mp hy)
      have hny : 0 ≤ -y := rat_neg_nonneg_of_not_nonneg hy
      have hxy0 : x * y ≤ 0 := by
        have h := Rat.neg_le_neg (Rat.mul_nonneg hx hny)
        rw [Rat.mul_neg, Rat.neg_neg, Rat.neg_zero] at h
        exact h
      rw [rat_abs_of_nonpos hxy0, rat_abs_of_nonneg hx, rat_abs_of_nonpos hy0, Rat.mul_neg]
  · have hx0 : x ≤ 0 := Rat.le_of_lt (Rat.not_le.mp hx)
    have hnx : 0 ≤ -x := rat_neg_nonneg_of_not_nonneg hx
    by_cases hy : 0 ≤ y
    · have hxy0 : x * y ≤ 0 := by
        have h := Rat.neg_le_neg (Rat.mul_nonneg hnx hy)
        rw [Rat.neg_mul, Rat.neg_neg, Rat.neg_zero] at h
        exact h
      rw [rat_abs_of_nonpos hxy0, rat_abs_of_nonpos hx0, rat_abs_of_nonneg hy, Rat.neg_mul]
    · have hy0 : y ≤ 0 := Rat.le_of_lt (Rat.not_le.mp hy)
      have hny : 0 ≤ -y := rat_neg_nonneg_of_not_nonneg hy
      have hxy : 0 ≤ x * y := by
        have h := Rat.mul_nonneg hnx hny
        rw [Rat.neg_mul, Rat.mul_neg, Rat.neg_neg] at h
        exact h
      rw [rat_abs_of_nonneg hxy, rat_abs_of_nonpos hx0, rat_abs_of_nonpos hy0,
          Rat.neg_mul, Rat.mul_neg, Rat.neg_neg]

theorem rat_abs_zero : (0 : Rat).abs = 0 := rat_abs_of_nonneg Rat.le_refl

theorem rat_nat_bound (q : Rat) : ∃ B : Nat, q.abs ≤ (B : Rat) := by
  refine ⟨q.num.natAbs + 1, ?_⟩
  have hd : (1 : Rat) ≤ (q.den : Rat) := rat_natCast_le.mpr q.den_pos
  have hdpos : (0 : Rat) < (q.den : Rat) := rat_natCast_pos q.den_pos
  have habs : (q.num : Rat).abs = (q.num.natAbs : Rat) := by
    cases h : q.num with
    | ofNat n =>
      have hcast : ((Int.ofNat n : Int) : Rat) = (n : Rat) := rfl
      rw [hcast, rat_abs_of_nonneg Rat.natCast_nonneg]; rfl
    | negSucc n =>
      have hle : Int.negSucc n ≤ (0 : Int) := Int.le_of_lt (Int.negSucc_lt_zero n)
      have hleR : ((Int.negSucc n : Int) : Rat) ≤ 0 := rat_intCast_le.mpr hle
      rw [rat_abs_of_nonpos hleR, ← Rat.intCast_neg, Int.neg_negSucc]
      rfl
  have hinv : ((q.den : Rat)⁻¹).abs = (q.den : Rat)⁻¹ :=
    rat_abs_of_nonneg (Rat.le_of_lt (Rat.inv_pos.mpr hdpos))
  have hinv1 : (q.den : Rat)⁻¹ ≤ 1 := by
    have hm := Rat.mul_le_mul_of_nonneg_left hd (Rat.le_of_lt (Rat.inv_pos.mpr hdpos))
    rw [Rat.inv_mul_cancel _ (Rat.ne_of_gt hdpos), Rat.mul_one] at hm
    exact hm
  have h1 : q.abs ≤ (q.num.natAbs : Rat) := by
    have hmul : q.abs = (q.num.natAbs : Rat) * (q.den : Rat)⁻¹ := by
      have hqeq := rat_eq_num_div_den q
      have hsub := congrArg Rat.abs hqeq
      rw [Rat.div_def, rat_abs_mul, habs, hinv] at hsub
      exact hsub
    rw [hmul]
    calc (q.num.natAbs : Rat) * (q.den : Rat)⁻¹ ≤ (q.num.natAbs : Rat) * 1 :=
          Rat.mul_le_mul_of_nonneg_left hinv1 Rat.natCast_nonneg
      _ = (q.num.natAbs : Rat) := Rat.mul_one _
  have h2 : (q.num.natAbs : Rat) ≤ ((q.num.natAbs + 1 : Nat) : Rat) :=
    rat_natCast_le.mpr (Nat.le_succ _)
  exact Rat.le_trans h1 h2

def IsCauchy (f : Nat → Rat) : Prop :=
  ∀ k : Nat, ∃ N : Nat, ∀ m n : Nat, N ≤ m → N ≤ n → (f m - f n).abs ≤ invNat k

structure CSeq where
  seq : Nat → Rat
  cauchy : IsCauchy seq

def CSeq.equiv (a b : CSeq) : Prop :=
  ∀ k : Nat, ∃ N : Nat, ∀ n : Nat, N ≤ n → (a.seq n - b.seq n).abs ≤ invNat k

theorem CSeq.equiv_refl (a : CSeq) : CSeq.equiv a a := fun k =>
  ⟨0, fun n _ => by rw [Rat.sub_self, rat_abs_zero]; exact invNat_nonneg k⟩

theorem CSeq.equiv_symm {a b : CSeq} (h : CSeq.equiv a b) : CSeq.equiv b a := by
  intro k; obtain ⟨N, hN⟩ := h k
  exact ⟨N, fun n hn => by rw [rat_abs_sub_comm]; exact hN n hn⟩

theorem CSeq.equiv_trans {a b c : CSeq} (hab : CSeq.equiv a b) (hbc : CSeq.equiv b c) :
    CSeq.equiv a c := by
  intro k
  obtain ⟨N1, h1⟩ := hab (2 * k + 1)
  obtain ⟨N2, h2⟩ := hbc (2 * k + 1)
  refine ⟨max N1 N2, fun n hn => ?_⟩
  rw [← rat_sub_add_sub (a.seq n) (b.seq n) (c.seq n)]
  have htri := rat_abs_add (a.seq n - b.seq n) (b.seq n - c.seq n)
  have ha := h1 n (Nat.le_trans (Nat.le_max_left _ _) hn)
  have hb := h2 n (Nat.le_trans (Nat.le_max_right _ _) hn)
  have hsum := rat_add_le_add ha hb
  rw [invNat_add_self k] at hsum
  exact Rat.le_trans htri hsum

theorem CSeq.equiv_equivalence : Equivalence CSeq.equiv :=
  ⟨CSeq.equiv_refl, CSeq.equiv_symm, CSeq.equiv_trans⟩

instance instSetoidCSeq : Setoid CSeq where
  r := CSeq.equiv
  iseqv := CSeq.equiv_equivalence

def R : Type := Quotient instSetoidCSeq

theorem CSeq.bounded (a : CSeq) : ∃ B : Nat, 0 < B ∧ ∀ n : Nat, (a.seq n).abs ≤ (B : Rat) := by
  obtain ⟨N, hN⟩ := a.cauchy 0
  have hpref : ∀ M : Nat, ∃ B : Nat, ∀ n : Nat, n ≤ M → (a.seq n).abs ≤ (B : Rat) := by
    intro M
    induction M with
    | zero =>
      obtain ⟨B, hB⟩ := rat_nat_bound (a.seq 0)
      exact ⟨B, fun n hn => by cases hn; exact hB⟩
    | succ m ih =>
      obtain ⟨B1, hB1⟩ := ih
      obtain ⟨B2, hB2⟩ := rat_nat_bound (a.seq (m + 1))
      refine ⟨max B1 B2, fun n hn => ?_⟩
      by_cases hnm : n ≤ m
      · exact Rat.le_trans (hB1 n hnm) (rat_natCast_le.mpr (Nat.le_max_left _ _))
      · have heq : n = m + 1 := Nat.le_antisymm hn (Nat.succ_le_of_lt (Nat.lt_of_not_le hnm))
        subst heq
        exact Rat.le_trans hB2 (rat_natCast_le.mpr (Nat.le_max_right _ _))
  obtain ⟨B, hB⟩ := hpref N
  refine ⟨B + 1, Nat.succ_pos B, fun n => ?_⟩
  by_cases hn : n ≤ N
  · exact Rat.le_trans (hB n hn) (rat_natCast_le.mpr (Nat.le_succ B))
  · have hge : N ≤ n := Nat.le_of_lt (Nat.lt_of_not_le hn)
    have hdiff := hN n N hge (Nat.le_refl N)
    have hNle := hB N (Nat.le_refl N)
    have htri : (a.seq n).abs ≤ (a.seq n - a.seq N).abs + (a.seq N).abs := by
      have h1 := rat_abs_add (a.seq n - a.seq N) (a.seq N)
      rw [Rat.sub_add_cancel] at h1
      exact h1
    rw [invNat_zero] at hdiff
    have hsum := rat_add_le_add hdiff hNle
    have hB1 : (1 : Rat) + (B : Rat) = ((B + 1 : Nat) : Rat) := by
      rw [Rat.natCast_add, Rat.add_comm]; rfl
    rw [hB1] at hsum
    exact Rat.le_trans htri hsum

theorem invNat_mul_bound (M k : Nat) :
    let k' := 2 * M * (k + 1)
    invNat k' * (M : Rat) + (M : Rat) * invNat k' ≤ invNat k := by
  intro k'
  have hle : (2 * M * (k + 1) : Nat) ≤ k' + 1 := Nat.le_succ k'
  have hpos1 : (0 : Rat) < ((k' + 1 : Nat) : Rat) := rat_natCast_pos (Nat.succ_pos k')
  have hpos2 : (0 : Rat) < ((k + 1 : Nat) : Rat) := rat_natCast_pos (Nat.succ_pos k)
  have hcast : (2 : Rat) * (M : Rat) * ((k + 1 : Nat) : Rat) ≤ ((k' + 1 : Nat) : Rat) := by
    have h2' : ((2 * M * (k + 1) : Nat) : Rat) ≤ ((k' + 1 : Nat) : Rat) := rat_natCast_le.mpr hle
    rw [Rat.natCast_mul, Rat.natCast_mul] at h2'
    exact h2'
  unfold invNat
  rw [Rat.div_def, Rat.div_def, Rat.one_mul, Rat.one_mul]
  have hmul := Rat.mul_le_mul_of_nonneg_left hcast (Rat.le_of_lt (Rat.inv_pos.mpr hpos1))
  rw [Rat.inv_mul_cancel _ (Rat.ne_of_gt hpos1)] at hmul
  have hmul2 := Rat.mul_le_mul_of_nonneg_right hmul (Rat.le_of_lt (Rat.inv_pos.mpr hpos2))
  have hlhs : ((k' + 1 : Nat) : Rat)⁻¹ * (2 * (M : Rat) * ((k + 1 : Nat) : Rat)) *
      ((k + 1 : Nat) : Rat)⁻¹ =
      ((k' + 1 : Nat) : Rat)⁻¹ * (M : Rat) + (M : Rat) * ((k' + 1 : Nat) : Rat)⁻¹ := by
    have hinv := Rat.mul_inv_cancel ((k + 1 : Nat) : Rat) (Rat.ne_of_gt hpos2)
    calc ((k' + 1 : Nat) : Rat)⁻¹ * (2 * (M : Rat) * ((k + 1 : Nat) : Rat)) * ((k + 1 : Nat) : Rat)⁻¹
        = (((k' + 1 : Nat) : Rat)⁻¹ * (2 * (M : Rat))) * (((k + 1 : Nat) : Rat) * ((k + 1 : Nat) : Rat)⁻¹) := by
            rw [← Rat.mul_assoc ((k' + 1 : Nat) : Rat)⁻¹ (2 * (M : Rat)), Rat.mul_assoc]
      _ = (((k' + 1 : Nat) : Rat)⁻¹ * (2 * (M : Rat))) * 1 := by rw [hinv]
      _ = ((k' + 1 : Nat) : Rat)⁻¹ * ((M : Rat) + (M : Rat)) := by rw [Rat.mul_one, rat_two_mul]
      _ = ((k' + 1 : Nat) : Rat)⁻¹ * (M : Rat) + (M : Rat) * ((k' + 1 : Nat) : Rat)⁻¹ := by
            rw [Rat.mul_add, Rat.mul_comm ((k' + 1 : Nat) : Rat)⁻¹ (M : Rat)]
  rw [hlhs, Rat.one_mul] at hmul2
  exact hmul2

theorem CSeq.ofRat_cauchy (q : Rat) : IsCauchy (fun _ => q) := fun k =>
  ⟨0, fun _ _ _ _ => by rw [Rat.sub_self, rat_abs_zero]; exact invNat_nonneg k⟩

def CSeq.ofRat (q : Rat) : CSeq :=
  ⟨fun _ => q, CSeq.ofRat_cauchy q⟩

theorem CSeq.add_cauchy (a b : CSeq) : IsCauchy (fun n => a.seq n + b.seq n) := fun k => by
  obtain ⟨N1, h1⟩ := a.cauchy (2 * k + 1)
  obtain ⟨N2, h2⟩ := b.cauchy (2 * k + 1)
  refine ⟨max N1 N2, fun m n hm hn => ?_⟩
  rw [rat_add_sub_add]
  have htri := rat_abs_add (a.seq m - a.seq n) (b.seq m - b.seq n)
  have ha := h1 m n (Nat.le_trans (Nat.le_max_left _ _) hm) (Nat.le_trans (Nat.le_max_left _ _) hn)
  have hb := h2 m n (Nat.le_trans (Nat.le_max_right _ _) hm) (Nat.le_trans (Nat.le_max_right _ _) hn)
  have hsum := rat_add_le_add ha hb
  rw [invNat_add_self k] at hsum
  exact Rat.le_trans htri hsum

def CSeq.add (a b : CSeq) : CSeq :=
  ⟨fun n => a.seq n + b.seq n, CSeq.add_cauchy a b⟩

theorem CSeq.neg_cauchy (a : CSeq) : IsCauchy (fun n => -(a.seq n)) := fun k => by
  obtain ⟨N, hN⟩ := a.cauchy k
  refine ⟨N, fun m n hm hn => ?_⟩
  rw [rat_neg_sub_neg, rat_abs_neg]; exact hN m n hm hn

def CSeq.neg (a : CSeq) : CSeq :=
  ⟨fun n => -(a.seq n), CSeq.neg_cauchy a⟩

theorem CSeq.mul_cauchy (a b : CSeq) : IsCauchy (fun n => a.seq n * b.seq n) := fun k => by
  obtain ⟨Ba, _, hBa⟩ := a.bounded
  obtain ⟨Bb, _, hBb⟩ := b.bounded
  let M := max Ba Bb
  let k' := 2 * M * (k + 1)
  obtain ⟨N1, h1⟩ := a.cauchy k'
  obtain ⟨N2, h2⟩ := b.cauchy k'
  refine ⟨max N1 N2, fun m n hm hn => ?_⟩
  rw [rat_mul_sub_mul]
  have htri := rat_abs_add ((a.seq m - a.seq n) * b.seq m) (a.seq n * (b.seq m - b.seq n))
  rw [rat_abs_mul, rat_abs_mul] at htri
  have hda := h1 m n (Nat.le_trans (Nat.le_max_left _ _) hm) (Nat.le_trans (Nat.le_max_left _ _) hn)
  have hdb := h2 m n (Nat.le_trans (Nat.le_max_right _ _) hm) (Nat.le_trans (Nat.le_max_right _ _) hn)
  have hBm : (b.seq m).abs ≤ (M : Rat) := Rat.le_trans (hBb m) (rat_natCast_le.mpr (Nat.le_max_right _ _))
  have hAn : (a.seq n).abs ≤ (M : Rat) := Rat.le_trans (hBa n) (rat_natCast_le.mpr (Nat.le_max_left _ _))
  have ht1 : (a.seq m - a.seq n).abs * (b.seq m).abs ≤ invNat k' * (M : Rat) :=
    Rat.le_trans (Rat.mul_le_mul_of_nonneg_right hda (rat_abs_nonneg _))
      (Rat.mul_le_mul_of_nonneg_left hBm (invNat_nonneg k'))
  have ht2 : (a.seq n).abs * (b.seq m - b.seq n).abs ≤ (M : Rat) * invNat k' :=
    Rat.le_trans (Rat.mul_le_mul_of_nonneg_right hAn (rat_abs_nonneg _))
      (Rat.mul_le_mul_of_nonneg_left hdb Rat.natCast_nonneg)
  exact Rat.le_trans htri (Rat.le_trans (rat_add_le_add ht1 ht2) (invNat_mul_bound M k))

def CSeq.mul (a b : CSeq) : CSeq :=
  ⟨fun n => a.seq n * b.seq n, CSeq.mul_cauchy a b⟩

theorem CSeq.add_equiv {a1 a2 b1 b2 : CSeq} (ha : a1 ≈ a2) (hb : b1 ≈ b2) :
    CSeq.add a1 b1 ≈ CSeq.add a2 b2 := by
  intro k
  obtain ⟨N1, h1⟩ := ha (2 * k + 1)
  obtain ⟨N2, h2⟩ := hb (2 * k + 1)
  refine ⟨max N1 N2, fun n hn => ?_⟩
  change ((a1.seq n + b1.seq n) - (a2.seq n + b2.seq n)).abs ≤ invNat k
  rw [rat_add_sub_add]
  have htri := rat_abs_add (a1.seq n - a2.seq n) (b1.seq n - b2.seq n)
  have hha := h1 n (Nat.le_trans (Nat.le_max_left _ _) hn)
  have hhb := h2 n (Nat.le_trans (Nat.le_max_right _ _) hn)
  have hsum := rat_add_le_add hha hhb
  rw [invNat_add_self k] at hsum
  exact Rat.le_trans htri hsum

theorem CSeq.neg_equiv {a1 a2 : CSeq} (ha : a1 ≈ a2) : CSeq.neg a1 ≈ CSeq.neg a2 := by
  intro k; obtain ⟨N, hN⟩ := ha k
  refine ⟨N, fun n hn => ?_⟩
  change (-a1.seq n - -a2.seq n).abs ≤ invNat k
  rw [rat_neg_sub_neg, rat_abs_neg]; exact hN n hn

theorem CSeq.mul_equiv {a1 a2 b1 b2 : CSeq} (ha : a1 ≈ a2) (hb : b1 ≈ b2) :
    CSeq.mul a1 b1 ≈ CSeq.mul a2 b2 := by
  intro k
  obtain ⟨Ba, _, hBa⟩ := a2.bounded
  obtain ⟨Bb, _, hBb⟩ := b1.bounded
  let M := max Ba Bb
  let k' := 2 * M * (k + 1)
  obtain ⟨N1, h1⟩ := ha k'
  obtain ⟨N2, h2⟩ := hb k'
  refine ⟨max N1 N2, fun n hn => ?_⟩
  change (a1.seq n * b1.seq n - a2.seq n * b2.seq n).abs ≤ invNat k
  rw [rat_mul_sub_mul]
  have htri := rat_abs_add ((a1.seq n - a2.seq n) * b1.seq n) (a2.seq n * (b1.seq n - b2.seq n))
  rw [rat_abs_mul, rat_abs_mul] at htri
  have hda := h1 n (Nat.le_trans (Nat.le_max_left _ _) hn)
  have hdb := h2 n (Nat.le_trans (Nat.le_max_right _ _) hn)
  have hBm : (b1.seq n).abs ≤ (M : Rat) := Rat.le_trans (hBb n) (rat_natCast_le.mpr (Nat.le_max_right _ _))
  have hAn : (a2.seq n).abs ≤ (M : Rat) := Rat.le_trans (hBa n) (rat_natCast_le.mpr (Nat.le_max_left _ _))
  have ht1 : (a1.seq n - a2.seq n).abs * (b1.seq n).abs ≤ invNat k' * (M : Rat) :=
    Rat.le_trans (Rat.mul_le_mul_of_nonneg_right hda (rat_abs_nonneg _))
      (Rat.mul_le_mul_of_nonneg_left hBm (invNat_nonneg k'))
  have ht2 : (a2.seq n).abs * (b1.seq n - b2.seq n).abs ≤ (M : Rat) * invNat k' :=
    Rat.le_trans (Rat.mul_le_mul_of_nonneg_right hAn (rat_abs_nonneg _))
      (Rat.mul_le_mul_of_nonneg_left hdb Rat.natCast_nonneg)
  exact Rat.le_trans htri (Rat.le_trans (rat_add_le_add ht1 ht2) (invNat_mul_bound M k))

theorem CSeq.add_quot_sound (a1 b1 a2 b2 : CSeq) (ha : a1 ≈ a2) (hb : b1 ≈ b2) :
    Quotient.mk instSetoidCSeq (CSeq.add a1 b1) = Quotient.mk instSetoidCSeq (CSeq.add a2 b2) :=
  Quotient.sound (CSeq.add_equiv ha hb)

theorem CSeq.neg_quot_sound (a1 a2 : CSeq) (ha : a1 ≈ a2) :
    Quotient.mk instSetoidCSeq (CSeq.neg a1) = Quotient.mk instSetoidCSeq (CSeq.neg a2) :=
  Quotient.sound (CSeq.neg_equiv ha)

theorem CSeq.mul_quot_sound (a1 b1 a2 b2 : CSeq) (ha : a1 ≈ a2) (hb : b1 ≈ b2) :
    Quotient.mk instSetoidCSeq (CSeq.mul a1 b1) = Quotient.mk instSetoidCSeq (CSeq.mul a2 b2) :=
  Quotient.sound (CSeq.mul_equiv ha hb)

def R.ofRat (q : Rat) : R := Quotient.mk instSetoidCSeq (CSeq.ofRat q)
def R.ofInt (z : Int) : R := R.ofRat (z : Rat)
def R.ofNat (n : Nat) : R := R.ofRat (n : Rat)

instance instZeroR : Zero R := ⟨R.ofRat 0⟩
instance instOneR : One R := ⟨R.ofRat 1⟩
instance instOfNatR {n : Nat} : OfNat R n := ⟨R.ofNat n⟩
instance instAddR : Add R := ⟨Quotient.lift₂ (fun a b => Quotient.mk instSetoidCSeq (CSeq.add a b)) CSeq.add_quot_sound⟩
instance instNegR : Neg R := ⟨Quotient.lift (fun a => Quotient.mk instSetoidCSeq (CSeq.neg a)) CSeq.neg_quot_sound⟩
instance instSubR : Sub R := ⟨fun a b => a + (-b)⟩
instance instMulR : Mul R := ⟨Quotient.lift₂ (fun a b => Quotient.mk instSetoidCSeq (CSeq.mul a b)) CSeq.mul_quot_sound⟩

def CSeq.le (a b : CSeq) : Prop :=
  ∀ k : Nat, ∃ N : Nat, ∀ n : Nat, N ≤ n → a.seq n ≤ b.seq n + invNat k

theorem rat_le_of_sub_le {a b d : Rat} (h : a - b ≤ d) : a ≤ b + d := by
  have h1 : b + (a - b) ≤ b + d := Rat.add_le_add_left.mpr h
  rw [Rat.add_comm b (a - b), Rat.sub_add_cancel] at h1
  exact h1

theorem rat_le_of_neg_le_sub {a b d : Rat} (h : -d ≤ a - b) : b ≤ a + d := by
  have h1 : -d + b ≤ (a - b) + b := Rat.add_le_add_right.mpr h
  rw [Rat.sub_add_cancel] at h1
  have h2 : (-d + b) + d ≤ a + d := Rat.add_le_add_right.mpr h1
  rw [Rat.add_assoc (-d) b d, Rat.add_comm b d, ← Rat.add_assoc (-d) d b, Rat.neg_add_cancel, Rat.zero_add] at h2
  exact h2

theorem CSeq.le_congr {a1 a2 b1 b2 : CSeq} (ha : a1 ≈ a2) (hb : b1 ≈ b2) :
    CSeq.le a1 b1 ↔ CSeq.le a2 b2 := by
  have fwd : ∀ {x1 x2 y1 y2 : CSeq}, x1 ≈ x2 → y1 ≈ y2 → CSeq.le x1 y1 → CSeq.le x2 y2 := by
    intro x1 x2 y1 y2 hx hy hxy k
    let k1 := 2 * k + 1
    let k2 := 2 * k1 + 1
    obtain ⟨N1, h1⟩ := hx k2
    obtain ⟨N2, h2⟩ := hy k2
    obtain ⟨N3, h3⟩ := hxy k1
    refine ⟨max N1 (max N2 N3), fun n hn => ?_⟩
    have hn1 : N1 ≤ n := Nat.le_trans (Nat.le_max_left _ _) hn
    have hn2 : N2 ≤ n := Nat.le_trans (Nat.le_trans (Nat.le_max_left _ _) (Nat.le_max_right _ _)) hn
    have hn3 : N3 ≤ n := Nat.le_trans (Nat.le_trans (Nat.le_max_right _ _) (Nat.le_max_right _ _)) hn
    have hx21 : x2.seq n ≤ x1.seq n + invNat k2 :=
      rat_le_of_neg_le_sub ((rat_abs_le_iff _ _).mp (h1 n hn1)).1
    have hy12 : y1.seq n ≤ y2.seq n + invNat k2 :=
      rat_le_of_sub_le ((rat_abs_le_iff _ _).mp (h2 n hn2)).2
    have hxy1 : x1.seq n ≤ y1.seq n + invNat k1 := h3 n hn3
    have s1 : x2.seq n ≤ (y1.seq n + invNat k1) + invNat k2 :=
      Rat.le_trans hx21 (Rat.add_le_add_right.mpr hxy1)
    have s2 : (y1.seq n + invNat k1) + invNat k2 ≤ ((y2.seq n + invNat k2) + invNat k1) + invNat k2 :=
      Rat.add_le_add_right.mpr (Rat.add_le_add_right.mpr hy12)
    have s3 : ((y2.seq n + invNat k2) + invNat k1) + invNat k2 = y2.seq n + invNat k := by
      calc ((y2.seq n + invNat k2) + invNat k1) + invNat k2
          = y2.seq n + ((invNat k2 + invNat k2) + invNat k1) := by
              rw [Rat.add_assoc, Rat.add_assoc, Rat.add_assoc, Rat.add_comm (invNat k1) (invNat k2), ← Rat.add_assoc (invNat k2) (invNat k2)]
        _ = y2.seq n + (invNat k1 + invNat k1) := by rw [invNat_add_self k1]
        _ = y2.seq n + invNat k := by rw [invNat_add_self k]
    rw [s3] at s2
    exact Rat.le_trans s1 s2
  exact ⟨fwd ha hb, fwd (CSeq.equiv_symm ha) (CSeq.equiv_symm hb)⟩

theorem CSeq.le_congr_eq (a1 b1 a2 b2 : CSeq) (ha : a1 ≈ a2) (hb : b1 ≈ b2) :
    CSeq.le a1 b1 = CSeq.le a2 b2 :=
  propext (CSeq.le_congr ha hb)

def R.le : R → R → Prop :=
  Quotient.lift₂ CSeq.le CSeq.le_congr_eq

instance instLER : LE R := ⟨R.le⟩
instance instLTR : LT R := ⟨fun a b => a ≤ b ∧ ¬ b ≤ a⟩

def R.abs_le (x b : R) : Prop := -b ≤ x ∧ x ≤ b

/-! ## Problem-Specific Definitions (Zero `grind`/`omega`/`decide`) -/

theorem sub_one_lt_of_pos_le {k K : Nat} (h : 0 < k ∧ k ≤ K) : k - 1 < K :=
  Nat.lt_of_lt_of_le (Nat.sub_lt h.1 Nat.zero_lt_one) h.2
theorem zero_lt_one : 0 < 1 := Nat.zero_lt_one
theorem succ_lt_add_two {d : Nat} (j : Fin (d + 1)) : j.val + 1 < d + 2 := Nat.add_lt_add_right j.isLt 1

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
  if hk : 0 < k ∧ k ≤ S.K then S.T_arr ⟨k - 1, sub_one_lt_of_pos_le hk⟩ else 0

def TierSpec.rOf (S : TierSpec) (k : Nat) : Rat :=
  if hk : 0 < k ∧ k ≤ S.K then S.R_arr ⟨k - 1, sub_one_lt_of_pos_le hk⟩ else 0

def TierSpec.lOf (S : TierSpec) (k : Nat) : Rat :=
  -S.G * S.tOf k / (2 * S.W)

def TierSpec.slopeOf (S : TierSpec) (k : Nat) : Rat :=
  1 - S.rOf k

def ModOneEq (a b : R) : Prop := ∃ m : Int, a - b = R.ofInt m

def InMultiTierTower (S : TierSpec) (chooseTier : R → Nat → Nat) :
    (d : Nat) → R → Nat → Int → (Fin d → R) → Prop
  | 0, _, _, _, _ => False
  | 1, _, _, _, x =>
      R.ofRat ((1 : Rat) / 6) < x ⟨0, zero_lt_one⟩ ∧ x ⟨0, zero_lt_one⟩ < R.ofRat ((1 : Rat) / 2)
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
        InMultiTierTower S chooseTier (d + 1) z' k' σ' (fun j => x ⟨j.val + 1, succ_lt_add_two j⟩)) ∨
      (∃ (x' : Fin (d + 1) → R) (p : R),
        let σ' : Int := if k' = 0 then 0 else -2
        let U' := R.ofRat (-2) * (R.ofRat (2 * S.W) * (Y - R.ofRat ((2 : Rat) / 3)) + R.ofRat S.G * U)
        let z' := U' - R.ofInt σ' * R.ofRat (S.tOf k')
        0 ≤ p ∧ p < y ∧ y < R.ofRat ((1 : Rat) / 2) + s ∧
        R.ofRat ((1 : Rat) / 2) + p < y ∧ y < R.ofRat ((3 : Rat) / 4) + p ∧
        k' ≤ S.K ∧ (0 < k' → R.ofRat (-S.W / 3) < z' ∧ z' < R.ofRat (2 * S.W / 3)) ∧
        (∀ j : Fin (d + 1), ModOneEq (x' j) (R.ofRat ((1 : Rat) / 2) - R.ofRat 2 * x ⟨j.val + 1, succ_lt_add_two j⟩)) ∧
        InMultiTierTower S chooseTier (d + 1) z' k' σ' x')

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
def K16_slope (i : Nat) : Rat :=
  1 - (if hk : 0 < i ∧ i ≤ 16 then K16_R ⟨i - 1, sub_one_lt_of_pos_le hk⟩ else 0)

def negLogPartialRat (v : Rat) : Nat → Rat
  | 0 => 0
  | m + 1 => negLogPartialRat v m + v ^ (m + 1) / ((m + 1 : Nat) : Rat)

def taylorNegLogUpperRat (v : Rat) (M : Nat) : Rat :=
  negLogPartialRat v M + v ^ (M + 1) / (((M + 1 : Nat) : Rat) * (1 - v))

def arctanhLog2LowerRat : Nat → Rat
  | 0 => 0
  | m + 1 => arctanhLog2LowerRat m + (2 : Rat) / (((2 * m + 1) * 3 ^ (2 * m + 1) : Nat) : Rat)

def WORLD_RECORD_RATE : Rat := (14512939 : Rat) / 25000000
def WORLD_RECORD_CE_CEIL : Rat := (104291441 : Rat) / 50000000
def WORLD_RECORD_C2_CEIL : Rat := (125266787 : Rat) / 50000000
def ZACH_2026_RATE : Rat := (580517 : Rat) / 1000000
def ZACH_2026_CE_CEIL : Rat := (208583067 : Rat) / 100000000
def ZACH_2026_C2_CEIL : Rat := (25053379476 : Rat) / 10000000000


/-! ## Exact Isomorphism Bridges to Core `MultiTier4c` -/

private def toCoreCSeq (a : CSeq) : MultiTier4c.CSeq := ⟨a.seq, a.cauchy⟩
private def ofCoreCSeq (a : MultiTier4c.CSeq) : CSeq := ⟨a.seq, a.cauchy⟩

private def toCoreR : R → MultiTier4c.R :=
  Quotient.lift (fun a => Quotient.mk MultiTier4c.instSetoidCSeq (toCoreCSeq a))
    (fun _ _ h => Quotient.sound h)

private def ofCoreR : MultiTier4c.R → R :=
  Quotient.lift (fun a => Quotient.mk instSetoidCSeq (ofCoreCSeq a))
    (fun _ _ h => Quotient.sound h)

private theorem toCoreR_ofCoreR (x : MultiTier4c.R) : toCoreR (ofCoreR x) = x := by
  induction x using Quotient.ind with | _ a => rfl

private theorem ofCoreR_toCoreR (x : R) : ofCoreR (toCoreR x) = x := by
  induction x using Quotient.ind with | _ a => rfl

private theorem toCoreR_inj {x y : R} (h : toCoreR x = toCoreR y) : x = y := by
  rw [← ofCoreR_toCoreR x, ← ofCoreR_toCoreR y, h]

private theorem toCoreR_ofRat (q : Rat) : toCoreR (R.ofRat q) = MultiTier4c.R.ofRat q := rfl
private theorem toCoreR_ofInt (z : Int) : toCoreR (R.ofInt z) = MultiTier4c.R.ofInt z := rfl
private theorem toCoreR_zero : toCoreR 0 = 0 := rfl
private theorem toCoreR_one : toCoreR 1 = 1 := rfl

private theorem toCoreR_add (x y : R) : toCoreR (x + y) = toCoreR x + toCoreR y := by
  induction x using Quotient.ind with | _ a =>
  induction y using Quotient.ind with | _ b => rfl

private theorem toCoreR_neg (x : R) : toCoreR (-x) = -(toCoreR x) := by
  induction x using Quotient.ind with | _ a => rfl

private theorem toCoreR_sub (x y : R) : toCoreR (x - y) = toCoreR x - toCoreR y := by
  induction x using Quotient.ind with | _ a =>
  induction y using Quotient.ind with | _ b => rfl

private theorem toCoreR_mul (x y : R) : toCoreR (x * y) = toCoreR x * toCoreR y := by
  induction x using Quotient.ind with | _ a =>
  induction y using Quotient.ind with | _ b => rfl

private theorem toCoreR_le_iff (x y : R) : toCoreR x ≤ toCoreR y ↔ x ≤ y := by
  induction x using Quotient.ind with | _ a =>
  induction y using Quotient.ind with | _ b => exact Iff.rfl

private theorem toCoreR_lt_iff (x y : R) : toCoreR x < toCoreR y ↔ x < y := by
  change (toCoreR x ≤ toCoreR y ∧ ¬ toCoreR y ≤ toCoreR x) ↔ (x ≤ y ∧ ¬ y ≤ x)
  rw [toCoreR_le_iff, toCoreR_le_iff]

private theorem toCoreR_abs_le_iff (x b : R) :
    MultiTier4c.R.abs_le (toCoreR x) (toCoreR b) ↔ R.abs_le x b := by
  unfold MultiTier4c.R.abs_le R.abs_le
  rw [← toCoreR_neg, toCoreR_le_iff, toCoreR_le_iff]

private def toCoreTierSpec (S : TierSpec) : MultiTier4c.TierSpec :=
  { K := S.K, W := S.W, G := S.G, T_arr := S.T_arr, R_arr := S.R_arr,
    hW := S.hW, hG := S.hG, hT_pos := S.hT_pos, hR_nn := S.hR_nn,
    hL_lt := S.hL_lt, hSign := S.hSign, hWin := S.hWin, hEnc := S.hEnc,
    hSlopePos := S.hSlopePos }

private theorem modOneEq_toCore {a b : R} (h : ModOneEq a b) :
    MultiTier4c.ModOneEq (toCoreR a) (toCoreR b) := by
  obtain ⟨m, hm⟩ := h
  exact ⟨m, by rw [← toCoreR_sub, hm]; rfl⟩

private theorem inMultiTierTower_toCore (S : TierSpec) (chooseTier : R → Nat → Nat) :
    ∀ (d : Nat) (z : R) (k : Nat) (σ : Int) (x : Fin d → R),
      InMultiTierTower S chooseTier d z k σ x →
      MultiTier4c.InMultiTierTower (toCoreTierSpec S) (fun r => chooseTier (ofCoreR r))
        d (toCoreR z) k σ (fun j => toCoreR (x j))
  | 0, _, _, _, _, h => h
  | 1, _, _, _, x, h => ⟨(toCoreR_lt_iff _ _).mpr h.1, (toCoreR_lt_iff _ _).mpr h.2⟩
  | d + 2, z, k, σ, x, h => by
    unfold InMultiTierTower at h
    unfold MultiTier4c.InMultiTierTower
    rw [ofCoreR_toCoreR]
    rcases h with ⟨p, hp0, hpy, hys, hyp, hk', hzr, hrec⟩ | ⟨x', p, hp0, hpy, hys, hyp1, hyp2, hk', hzr, hmod, hrec⟩
    · left
      refine ⟨toCoreR p, ?_, ?_, ?_, ?_, hk', ?_, ?_⟩
      · exact (toCoreR_le_iff _ _).mpr hp0
      · have h' := (toCoreR_lt_iff _ _).mpr hpy
        simp only [toCoreR_sub, toCoreR_mul, toCoreR_ofRat, toCoreR_ofInt] at h'
        exact h'
      · have h' := (toCoreR_lt_iff _ _).mpr hys
        simp only [toCoreR_add, toCoreR_sub, toCoreR_mul, toCoreR_ofRat, toCoreR_ofInt] at h'
        exact h'
      · have h' := (toCoreR_lt_iff _ _).mpr hyp
        simp only [toCoreR_add, toCoreR_sub, toCoreR_mul, toCoreR_ofRat, toCoreR_ofInt] at h'
        exact h'
      · intro hkp
        have ⟨hz1, hz2⟩ := hzr hkp
        have h1 := (toCoreR_lt_iff _ _).mpr hz1
        have h2 := (toCoreR_lt_iff _ _).mpr hz2
        simp only [toCoreR_add, toCoreR_sub, toCoreR_mul, toCoreR_ofRat, toCoreR_ofInt] at h1 h2
        exact ⟨h1, h2⟩
      · have hr := inMultiTierTower_toCore S chooseTier (d + 1) _ _ _ _ hrec
        simp only [toCoreR_sub, toCoreR_add, toCoreR_mul, toCoreR_ofRat, toCoreR_ofInt] at hr
        exact hr
    · right
      refine ⟨fun j => toCoreR (x' j), toCoreR p, ?_, ?_, ?_, ?_, ?_, hk', ?_, ?_, ?_⟩
      · exact (toCoreR_le_iff _ _).mpr hp0
      · have h' := (toCoreR_lt_iff _ _).mpr hpy
        simp only [toCoreR_sub, toCoreR_mul, toCoreR_ofRat, toCoreR_ofInt] at h'
        exact h'
      · have h' := (toCoreR_lt_iff _ _).mpr hys
        simp only [toCoreR_add, toCoreR_sub, toCoreR_mul, toCoreR_ofRat, toCoreR_ofInt] at h'
        exact h'
      · have h' := (toCoreR_lt_iff _ _).mpr hyp1
        simp only [toCoreR_add, toCoreR_sub, toCoreR_mul, toCoreR_ofRat, toCoreR_ofInt] at h'
        exact h'
      · have h' := (toCoreR_lt_iff _ _).mpr hyp2
        simp only [toCoreR_add, toCoreR_sub, toCoreR_mul, toCoreR_ofRat, toCoreR_ofInt] at h'
        exact h'
      · intro hkp
        have ⟨hz1, hz2⟩ := hzr hkp
        have h1 := (toCoreR_lt_iff _ _).mpr hz1
        have h2 := (toCoreR_lt_iff _ _).mpr hz2
        simp only [toCoreR_add, toCoreR_sub, toCoreR_mul, toCoreR_ofRat, toCoreR_ofInt] at h1 h2
        exact ⟨h1, h2⟩
      · intro j
        have hm := modOneEq_toCore (hmod j)
        simp only [toCoreR_sub, toCoreR_mul, toCoreR_ofRat] at hm
        exact hm
      · have hr := inMultiTierTower_toCore S chooseTier (d + 1) _ _ _ _ hrec
        simp only [toCoreR_sub, toCoreR_add, toCoreR_mul, toCoreR_ofRat, toCoreR_ofInt] at hr
        exact hr

private theorem lipPrimitive_toCore {P f : R → R} {a b L : R} (h : LipPrimitive P f a b L) :
    MultiTier4c.LipPrimitive
      (fun r => toCoreR (P (ofCoreR r))) (fun r => toCoreR (f (ofCoreR r)))
      (toCoreR a) (toCoreR b) (toCoreR L) :=
  { hL := (toCoreR_le_iff 0 L).mpr h.hL
    h_lip := fun u v hau huv hvb => by
      have hau' : a ≤ ofCoreR u := (toCoreR_le_iff _ _).mp (by rwa [toCoreR_ofCoreR])
      have huv' : ofCoreR u ≤ ofCoreR v := (toCoreR_le_iff _ _).mp (by rwa [toCoreR_ofCoreR, toCoreR_ofCoreR])
      have hvb' : ofCoreR v ≤ b := (toCoreR_le_iff _ _).mp (by rwa [toCoreR_ofCoreR])
      have h1 := (toCoreR_abs_le_iff _ _).mpr (h.h_lip (ofCoreR u) (ofCoreR v) hau' huv' hvb')
      simp only [toCoreR_sub, toCoreR_mul, toCoreR_ofCoreR] at h1
      exact h1
    h_int_lo := fun u v hau huv hvb => by
      have hau' : a ≤ ofCoreR u := (toCoreR_le_iff _ _).mp (by rwa [toCoreR_ofCoreR])
      have huv' : ofCoreR u ≤ ofCoreR v := (toCoreR_le_iff _ _).mp (by rwa [toCoreR_ofCoreR, toCoreR_ofCoreR])
      have hvb' : ofCoreR v ≤ b := (toCoreR_le_iff _ _).mp (by rwa [toCoreR_ofCoreR])
      have h1 := (toCoreR_le_iff _ _).mpr (h.h_int_lo (ofCoreR u) (ofCoreR v) hau' huv' hvb')
      simp only [toCoreR_sub, toCoreR_mul, toCoreR_ofRat, toCoreR_ofCoreR] at h1
      exact h1
    h_int_hi := fun u v hau huv hvb => by
      have hau' : a ≤ ofCoreR u := (toCoreR_le_iff _ _).mp (by rwa [toCoreR_ofCoreR])
      have huv' : ofCoreR u ≤ ofCoreR v := (toCoreR_le_iff _ _).mp (by rwa [toCoreR_ofCoreR, toCoreR_ofCoreR])
      have hvb' : ofCoreR v ≤ b := (toCoreR_le_iff _ _).mp (by rwa [toCoreR_ofCoreR])
      have h1 := (toCoreR_le_iff _ _).mpr (h.h_int_hi (ofCoreR u) (ofCoreR v) hau' huv' hvb')
      simp only [toCoreR_add, toCoreR_sub, toCoreR_mul, toCoreR_ofRat, toCoreR_ofCoreR] at h1
      exact h1
    h_int_lo_r := fun u v hau huv hvb => by
      have hau' : a ≤ ofCoreR u := (toCoreR_le_iff _ _).mp (by rwa [toCoreR_ofCoreR])
      have huv' : ofCoreR u ≤ ofCoreR v := (toCoreR_le_iff _ _).mp (by rwa [toCoreR_ofCoreR, toCoreR_ofCoreR])
      have hvb' : ofCoreR v ≤ b := (toCoreR_le_iff _ _).mp (by rwa [toCoreR_ofCoreR])
      have h1 := (toCoreR_le_iff _ _).mpr (h.h_int_lo_r (ofCoreR u) (ofCoreR v) hau' huv' hvb')
      simp only [toCoreR_sub, toCoreR_mul, toCoreR_ofRat, toCoreR_ofCoreR] at h1
      exact h1
    h_int_hi_r := fun u v hau huv hvb => by
      have hau' : a ≤ ofCoreR u := (toCoreR_le_iff _ _).mp (by rwa [toCoreR_ofCoreR])
      have huv' : ofCoreR u ≤ ofCoreR v := (toCoreR_le_iff _ _).mp (by rwa [toCoreR_ofCoreR, toCoreR_ofCoreR])
      have hvb' : ofCoreR v ≤ b := (toCoreR_le_iff _ _).mp (by rwa [toCoreR_ofCoreR])
      have h1 := (toCoreR_le_iff _ _).mpr (h.h_int_hi_r (ofCoreR u) (ofCoreR v) hau' huv' hvb')
      simp only [toCoreR_add, toCoreR_sub, toCoreR_mul, toCoreR_ofRat, toCoreR_ofCoreR] at h1
      exact h1 }

private theorem negLogPartialRat_eq (v : Rat) (n : Nat) :
    negLogPartialRat v n = MultiTier4c.negLogPartialRat v n := by
  induction n with
  | zero => rfl
  | succ m ih => simp only [negLogPartialRat, MultiTier4c.negLogPartialRat, ih]

private theorem taylorNegLogUpperRat_eq (v : Rat) (M : Nat) :
    taylorNegLogUpperRat v M = MultiTier4c.taylorNegLogUpperRat v M := by
  unfold taylorNegLogUpperRat MultiTier4c.taylorNegLogUpperRat
  rw [negLogPartialRat_eq]

private theorem arctanhLog2LowerRat_eq (n : Nat) :
    arctanhLog2LowerRat n = MultiTier4c.arctanhLog2LowerRat n := by
  induction n with
  | zero => rfl
  | succ m ih => simp only [arctanhLog2LowerRat, MultiTier4c.arctanhLog2LowerRat, ih]

/-! ## Discharging All Five Palomar Challenge Theorems -/

theorem displacement_identity (S : TierSpec) (k : Nat) (σ : Int) (Y z : R) :
    R.ofRat (2 * S.W) * Y + R.ofRat S.G * (z + R.ofInt σ * R.ofRat (S.tOf k)) =
    R.ofRat (2 * S.W) * (Y - R.ofInt σ * R.ofRat (S.lOf k)) + R.ofRat S.G * z := by
  apply toCoreR_inj
  simp only [toCoreR_add, toCoreR_sub, toCoreR_mul, toCoreR_ofRat, toCoreR_ofInt]
  exact MultiTier4c.multitier_displacement_identity (toCoreTierSpec S) k σ (toCoreR Y) (toCoreR z)

theorem mixed_tier_lemma2 (S : TierSpec) (chooseTier : R → Nat → Nat) (d : Nat) (hd : 1 ≤ d)
    (z1 z2 z3 : R) (k1 k2 k3 : Nat) (σ1 σ2 σ3 : Int) (x1 x2 x3 : Fin d → R)
    (hU : (z1 + R.ofInt σ1 * R.ofRat (S.tOf k1)) + (z2 + R.ofInt σ2 * R.ofRat (S.tOf k2)) + (z3 + R.ofInt σ3 * R.ofRat (S.tOf k3)) = 0)
    (hdl : 0 ≤ R.ofInt σ1 * R.ofRat (S.lOf k1) + R.ofInt σ2 * R.ofRat (S.lOf k2) + R.ofInt σ3 * R.ofRat (S.lOf k3))
    (hsdl : (R.ofRat (S.slopeOf k1) * z1 + R.ofInt σ1 * R.ofRat (S.lOf k1)) +
            (R.ofRat (S.slopeOf k2) * z2 + R.ofInt σ2 * R.ofRat (S.lOf k2)) +
            (R.ofRat (S.slopeOf k3) * z3 + R.ofInt σ3 * R.ofRat (S.lOf k3)) ≤ 0)
    (h1 : InMultiTierTower S chooseTier d z1 k1 σ1 x1)
    (h2 : InMultiTierTower S chooseTier d z2 k2 σ2 x2)
    (h3 : InMultiTierTower S chooseTier d z3 k3 σ3 x3)
    (hsum : ∀ j : Fin d, ModOneEq (x1 j + x2 j + x3 j) (R.ofRat ((1 : Rat) / 2))) :
    False := by
  have hU' := congrArg toCoreR hU
  simp only [toCoreR_add, toCoreR_mul, toCoreR_ofRat, toCoreR_ofInt, toCoreR_zero] at hU'
  have hdl' := (toCoreR_le_iff _ _).mpr hdl
  simp only [toCoreR_add, toCoreR_mul, toCoreR_ofRat, toCoreR_ofInt, toCoreR_zero] at hdl'
  have hsdl' := (toCoreR_le_iff _ _).mpr hsdl
  simp only [toCoreR_add, toCoreR_mul, toCoreR_ofRat, toCoreR_ofInt, toCoreR_zero] at hsdl'
  have hsum' : ∀ j : Fin d, MultiTier4c.ModOneEq (toCoreR (x1 j) + toCoreR (x2 j) + toCoreR (x3 j))
      (MultiTier4c.R.ofRat ((1 : Rat) / 2)) := fun j => by
    have hj := modOneEq_toCore (hsum j)
    simp only [toCoreR_add, toCoreR_ofRat] at hj
    exact hj
  exact MultiTier4c.multitier_lemma2_mixed_triple_exclusion (toCoreTierSpec S)
    (fun r => chooseTier (ofCoreR r)) d hd
    (toCoreR z1) (toCoreR z2) (toCoreR z3) k1 k2 k3 σ1 σ2 σ3
    (fun j => toCoreR (x1 j)) (fun j => toCoreR (x2 j)) (fun j => toCoreR (x3 j))
    hU' hdl' hsdl'
    (inMultiTierTower_toCore S chooseTier d z1 k1 σ1 x1 h1)
    (inMultiTierTower_toCore S chooseTier d z2 k2 σ2 x2 h2)
    (inMultiTierTower_toCore S chooseTier d z3 k3 σ3 x3 h3)
    hsum'

theorem local_curvature_chord :
    (∀ {P f : R → R} {a b L : R}, LipPrimitive P f a b L →
      ∀ {x0 x1 : R}, a ≤ x0 → x0 ≤ b → a ≤ x1 → x1 ≤ b →
      ∀ {t : R}, 0 ≤ t → t ≤ 1 →
        R.abs_le (P ((1 - t) * x0 + t * x1) - ((1 - t) * P x0 + t * P x1))
          (R.ofRat ((1 : Rat) / 8) * ((x1 - x0) * (x1 - x0)) * L)) ∧
    (∀ {A fu fv lam t : R}, lam * fu ≤ A → lam * fv ≤ A → 0 ≤ t → t ≤ 1 →
      lam * ((1 - t) * fu + t * fv) ≤ A) := by
  constructor
  · intro P f a b L hP x0 x1 hx0a hx0b hx1a hx1b t ht0 ht1
    have hcore := MultiTier4c.lipPrimitive_chord_bound (lipPrimitive_toCore hP)
      ((toCoreR_le_iff _ _).mpr hx0a) ((toCoreR_le_iff _ _).mpr hx0b)
      ((toCoreR_le_iff _ _).mpr hx1a) ((toCoreR_le_iff _ _).mpr hx1b)
      ((toCoreR_le_iff _ _).mpr ht0) ((toCoreR_le_iff _ _).mpr ht1)
    dsimp only at hcore
    have hrew : (1 - toCoreR t) * toCoreR x0 + toCoreR t * toCoreR x1 =
        toCoreR ((1 - t) * x0 + t * x1) := by
      simp only [toCoreR_add, toCoreR_sub, toCoreR_mul, toCoreR_one]
    rw [hrew, ofCoreR_toCoreR, ofCoreR_toCoreR, ofCoreR_toCoreR] at hcore
    rw [← toCoreR_abs_le_iff]
    simp only [toCoreR_add, toCoreR_sub, toCoreR_mul, toCoreR_ofRat, toCoreR_one]
    exact hcore
  · intro A fu fv lam t hfu hfv ht0 ht1
    have hcore := MultiTier4c.active_cell_zero_curvature_certification
      (A := toCoreR A) (fu := toCoreR fu) (fv := toCoreR fv) (lam := toCoreR lam) (t := toCoreR t)
      (by rw [← toCoreR_mul]; exact (toCoreR_le_iff _ _).mpr hfu)
      (by rw [← toCoreR_mul]; exact (toCoreR_le_iff _ _).mpr hfv)
      ((toCoreR_le_iff _ _).mpr ht0) ((toCoreR_le_iff _ _).mpr ht1)
    rw [← toCoreR_le_iff]
    simp only [toCoreR_add, toCoreR_sub, toCoreR_mul, toCoreR_one]
    exact hcore

theorem k16_all_272_cuts_exact (i : Fin 17) (k : Fin 16) :
    let j := (K16_cut_idx.getD i.val []).getD k.val 0
    let node (m : Nat) : Rat := ((-3 : Rat) / 8) + (m : Rat) / 16000
    let sl : Rat := K16_slope i.val
    let crossing : Rat := ((1 : Rat) / 4 + K16_T k / (2 * K16_W)) / (sl + K16_G / (2 * K16_W))
    node (j - 1) < crossing ∧ crossing ≤ node j ∧ 0 < node j ∧ node j < (3 : Rat) / 8 :=
  MultiTier4c.K16_all_272_cuts_exact i k

theorem world_record_constants :
    (∀ {v : Rat}, 0 ≤ v → v < 1 → ∀ M P : Nat, negLogPartialRat v P ≤ taylorNegLogUpperRat v M) ∧
    (∀ {M P : Nat}, M ≤ P → arctanhLog2LowerRat M ≤ arctanhLog2LowerRat P) ∧
    ZACH_2026_RATE < WORLD_RECORD_RATE ∧
    WORLD_RECORD_CE_CEIL < ZACH_2026_CE_CEIL ∧
    WORLD_RECORD_C2_CEIL < ZACH_2026_C2_CEIL ∧
    8 * taylorNegLogUpperRat (1 - WORLD_RECORD_RATE) 35 < WORLD_RECORD_CE_CEIL * WORLD_RECORD_CE_CEIL ∧
    8 * taylorNegLogUpperRat (1 - WORLD_RECORD_RATE) 35 <
      (WORLD_RECORD_C2_CEIL * WORLD_RECORD_C2_CEIL) * arctanhLog2LowerRat 25 := by
  refine ⟨fun {v} hv0 hv1 M P => ?_, fun {M P} hMP => ?_, ?_⟩
  · rw [negLogPartialRat_eq, taylorNegLogUpperRat_eq]
    exact MultiTier4c.taylorNegLogUpper_bounds_all_partial_sums hv0 hv1 M P
  · rw [arctanhLog2LowerRat_eq, arctanhLog2LowerRat_eq]
    exact MultiTier4c.arctanhLog2Lower_le_all_longer_sums hMP
  · have h := MultiTier4c.world_record_behrend_constants_certified
    rw [taylorNegLogUpperRat_eq, arctanhLog2LowerRat_eq]
    exact h


end MultiTier4c.Palomar
