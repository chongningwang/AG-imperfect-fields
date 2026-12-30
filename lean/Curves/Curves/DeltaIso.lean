/-
Copyright (c) 2026 The Curves contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Ramification contributors
-/
module

public import Curves.CompletedDelta
public import Curves.ConstantEuler
public import TauCeti.AlgebraicGeometry.Morphisms.Modification.Finite

/-! # Detecting isomorphisms of finite modifications by completed colengths -/

@[expose] public section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry MonoidalCategory
open AlgebraicGeometry.Scheme.Modules TauCeti.AlgebraicGeometry.Scheme.Modules

universe u

namespace Curves.Modification

variable {V W : Scheme.{u}} (f : V ⟶ W) (k : Type u) [Field k]
  [V.Over (Spec (.of k))] [W.Over (Spec (.of k))] [f.IsOver (Spec (.of k))]
  [IsFinite f] [IsModification f] [W.IsCurveOver k] [IsIntegral V]

theorem euler_eq_iff_isIso :
    eulerCharBelow k V (𝟙_ V.Modules) 2 = eulerCharBelow k W (𝟙_ W.Modules) 2 ↔ IsIso f := by
  rw [← eulerCharBelow_congr k (InvertibleSheaf.trivialObjIsoUnit V) 2,
    ← eulerCharBelow_congr k (InvertibleSheaf.trivialObjIsoUnit W) 2,
    Scheme.eulerCharBelow_trivial_of_isModification k f, add_eq_left, Nat.cast_eq_zero]
  exact Scheme.finrank_globalSections_cokernel_unitToPushforwardObjUnit_eq_zero_iff_isIso k f

theorem completedDelta_zero_iff_isIso (hi : Function.Injective f) :
    (∀ x : closedPoints V, completedDelta f k x.val = 0) ↔ IsIso f := by
  rw [← euler_eq_iff_isIso f k, ← sub_eq_zero, euler_sub_eq_sum_completedDelta f k hi]
  let s := (completedDelta_finite_support f k hi).toFinset
  rw [finsum_eq_sum_of_support_subset _ (s := s) (by
    intro x hx
    exact (completedDelta_finite_support f k hi).mem_toFinset.mpr
      (fun hz ↦ hx (by simp [hz])))]
  rw [Finset.sum_eq_zero_iff_of_nonneg (fun _ _ ↦ Int.natCast_nonneg _)]
  constructor
  · intro h x _
    exact_mod_cast h x
  · intro h x
    by_contra hx
    exact hx (by exact_mod_cast h x ((completedDelta_finite_support f k hi).mem_toFinset.mpr hx))

omit [IsIntegral V] in
theorem isIso_iff_regular [IsIntegral W] [IsRegular V] : IsIso f ↔ IsRegular W := by
  constructor
  · intro h
    exact IsRegular.of_isOpenImmersion (inv f)
  · intro h
    have : IsNormalScheme W := IsRegular.isNormal
    exact IsModification.isIso_of_isFinite f

theorem completedDelta_zero_iff_regular [IsRegular V] (hi : Function.Injective f) :
    (∀ x : closedPoints V, completedDelta f k x.val = 0) ↔ IsRegular W :=
  (completedDelta_zero_iff_isIso f k hi).trans (isIso_iff_regular f)

include f in
theorem euler_eq_iff_regular [IsRegular V] :
    eulerCharBelow k V (𝟙_ V.Modules) 2 = eulerCharBelow k W (𝟙_ W.Modules) 2 ↔ IsRegular W :=
  (euler_eq_iff_isIso f k).trans (isIso_iff_regular f)

end Curves.Modification
