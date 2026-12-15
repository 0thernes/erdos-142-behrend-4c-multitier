-- SPDX-License-Identifier: Apache-2.0
module
public import Challenge
public import MultiTier4c

/-!
# Palomar Solution Module for Titan #2 (`Solution.lean`)

Author: Alexander Stephen Donahue (ORCID: 0009-0006-8168-9648)
Affiliation: Independent Researcher, Spokane, Washington
License: Apache-2.0
Toolchain: leanprover/lean4:v4.35.0
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

@[expose] public section

namespace MultiTier4cSolution

open MultiTier4c MultiTier4cChallenge

theorem solve_1_displacement_identity : Target_1_DisplacementIdentity :=
  fun S k σ Y z => multitier_displacement_identity S k σ Y z

theorem solve_2_mixed_tier_lemma2 : Target_2_MixedTierLemma2 :=
  fun S chooseTier d hd z1 z2 z3 k1 k2 k3 σ1 σ2 σ3 x1 x2 x3 hU hdl hsdl h1 h2 h3 hsum =>
    multitier_lemma2_mixed_triple_exclusion S chooseTier d hd z1 z2 z3 k1 k2 k3 σ1 σ2 σ3 x1 x2 x3 hU hdl hsdl h1 h2 h3 hsum

theorem solve_3_local_curvature_chord : Target_3_LocalCurvatureChord :=
  ⟨@lipPrimitive_chord_bound, @active_cell_zero_curvature_certification⟩

theorem solve_4_k16_all_272_cuts_exact : Target_4_K16_All272CutsExact :=
  fun i k => K16_all_272_cuts_exact i k

theorem solve_5_world_record_constants : Target_5_WorldRecordConstants :=
  ⟨@taylorNegLogUpper_bounds_all_partial_sums,
   @arctanhLog2Lower_le_all_longer_sums,
   world_record_behrend_constants_certified⟩

end MultiTier4cSolution
