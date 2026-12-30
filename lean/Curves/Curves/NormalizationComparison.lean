/-
Copyright (c) 2026 The Curves contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Ramification contributors
-/
module

public import Curves.BirationalCover
public import Curves.GeometricGenus

/-! # Comparing normal finite modifications with the canonical normalization -/

@[expose] public section
noncomputable section

open CategoryTheory Limits AlgebraicGeometry TauCeti.AlgebraicGeometry MonoidalCategory
open AlgebraicGeometry.Scheme.Modules

universe u

namespace Curves.Modification

variable {V W : Scheme.{u}} (ν : V ⟶ W) [IsModification ν]

theorem field_iso [IsIntegral V] [IsIntegral W] : IsIso ν.functionFieldMap := by
  obtain ⟨U, hd, hv, _⟩ := IsModification.exists_isIso_morphismRestrict (f := ν)
  have : Nonempty (ν ⁻¹ᵁ U) := Set.nonempty_coe_sort.mpr hv.nonempty
  have : IsOpenImmersion ((ν ⁻¹ᵁ U).ι ≫ ν) := by
    rw [← morphismRestrict_ι]
    infer_instance
  have hi : IsIso (ν.functionFieldMap ≫ (ν ⁻¹ᵁ U).ι.functionFieldMap) := by
    rw [← Scheme.Hom.functionFieldMap_comp]
    infer_instance
  exact IsIso.of_isIso_comp_right _ (ν ⁻¹ᵁ U).ι.functionFieldMap

variable (k : Type u) [Field k] [W.Over (Spec (.of k))] [W.IsCurveOver k]
  [IsFinite ν] [IsIntegral V] [IsNormalScheme V]

theorem normalization_iso :
    ∃ i : V ≅ (W.fromSpecStalk (genericPoint W)).normalization,
      i.hom ≫ (W.fromSpecStalk (genericPoint W)).fromNormalization = ν := by
  have := field_iso ν
  exact Cover.normalization_of_field_iso k ν

variable [V.Over (Spec (.of k))] [ν.IsOver (Spec (.of k))]

include ν in
theorem euler_normalization :
    let j := W.fromSpecStalk (genericPoint W)
    let _ : j.normalization.Over (Spec (.of k)) := ⟨j.fromNormalization ≫ W ↘ Spec (.of k)⟩
    eulerCharBelow k V (𝟙_ V.Modules) 2 =
      eulerCharBelow k j.normalization (𝟙_ j.normalization.Modules) 2 := by
  intro j _
  obtain ⟨i, hi⟩ := normalization_iso ν k
  have : i.hom.IsOver (Spec (.of k)) := by
    refine ⟨?_⟩
    change i.hom ≫ j.fromNormalization ≫ W ↘ Spec (.of k) = _
    rw [← Category.assoc, hi, comp_over]
  have : j.fromNormalization.IsOver (Spec (.of k)) := ⟨rfl⟩
  exact (euler_eq_iff_isIso i.hom k).mpr inferInstance

theorem deltas_sum_normalization :
    (deltas ν k).sum = (normalizationDeltas k W).sum := by
  let j := W.fromSpecStalk (genericPoint W)
  let _ : j.normalization.Over (Spec (.of k)) := ⟨j.fromNormalization ≫ W ↘ Spec (.of k)⟩
  have : j.fromNormalization.IsOver (Spec (.of k)) := ⟨rfl⟩
  have := isFinite_fromNormalization_fromSpecStalk_genericPoint_of_locallyOfFiniteType
    (W ↘ Spec (.of k))
  apply Nat.cast_injective (R := ℤ)
  rw [deltas_sum ν k, euler_normalization ν k]
  exact (deltas_sum j.fromNormalization k).symm

end Curves.Modification
