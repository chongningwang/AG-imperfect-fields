/-
Copyright (c) 2026 The Surfaces contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Surfaces contributors
-/
module

public import Surfaces.Geonormal.SingularLocus
import all Surfaces.Geonormal.GeometricChains
public import Surfaces.Eff.BlowupModification
import TauCeti.AlgebraicGeometry.Normalization.Modification
import TauCeti.AlgebraicGeometry.Normalization.Finite
import TauCeti.AlgebraicGeometry.Normalization.Normal
import TauCeti.AlgebraicGeometry.Morphisms.Modification.Finite
import TauCeti.AlgebraicGeometry.Blowup.Restriction

/-! # Normalized point blowups of normal surfaces -/

public section
open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry Surfaces.Eff
open AlgebraicGeometry.Scheme.IdealSheafData

namespace Surfaces.Geonormal.Taylor

universe u
variable {X W : Scheme.{u}} [IsIntegral X] [IsNormalScheme X] [IsIntegral W]
  {K : Type u} [Field K]

/-- A finite modification of a point blowup still preserves the complement of the point. -/
theorem finite_over_blowup_iso (x : X) (cl : IsClosed {x})
    (q : W ⟶ (X.fromSpecResidueField x).ker.blowup) [IsFinite q]
    [IsModification (q ≫ (X.fromSpecResidueField x).ker.blowupToBase)]
    (U : X.Opens) [Nonempty U] (away : x ∉ U) :
    IsIso ((q ≫ (X.fromSpecResidueField x).ker.blowupToBase) ∣_ U) := by
  let I := (X.fromSpecResidueField x).ker
  have : IsIso (I.blowupToBase ∣_ U) := by
    apply isIso_blowupToBase_restrict_of_disjoint_support
    rw [show (I.support : Set X) = {x} from (X.fromSpecResidueField x).support_ker.trans
      (by rw [Scheme.range_fromSpecResidueField, cl.closure_eq])]
    exact Set.disjoint_left.mpr fun y hy eq ↦ away ((show y = x from eq) ▸ hy)
  let π := q ≫ I.blowupToBase
  have : IsFinite (π ∣_ U) := by
    unfold π
    rw [morphismRestrict_comp]
    exact MorphismProperty.IsStableUnderComposition.comp_mem (P := @IsFinite)
      (q ∣_ I.blowupToBase ⁻¹ᵁ U) (I.blowupToBase ∣_ U) inferInstance inferInstance
  have : IsModification (π ∣_ U) := flat_modification (isPullback_morphismRestrict π U).flip
  exact IsModification.isIso_of_isFinite (π ∣_ U)

omit [IsNormalScheme X] in
/-- Normalize the point blowup and retain the factorization through the ordinary blowup. -/
theorem normalized_point_blowup (f : X ⟶ Spec (.of K)) [LocallyOfFiniteType f]
    [QuasiCompact f] (dim : topologicalKrullDim X = 2) (x : X) (cl : IsClosed {x}) :
    ∃ (Z : Scheme.{u}) (_ : IsIntegral Z) (_ : IsNormalScheme Z)
      (q : Z ⟶ (X.fromSpecResidueField x).ker.blowup),
      IsFinite q ∧ IsModification q ∧
      IsModification (q ≫ (X.fromSpecResidueField x).ker.blowupToBase) ∧
      topologicalKrullDim Z = 2 := by
  let _ : X.Over (Spec (.of K)) := ⟨f⟩
  have : LocallyOfFiniteType (X ↘ Spec (.of K)) := inferInstanceAs (LocallyOfFiniteType f)
  have := isNoetherian_of_finiteType f
  let I := (X.fromSpecResidueField x).ker
  have := PointBlowup.modification x cl (surface_stalk_dim K dim cl)
  have := PointBlowup.reduced I
  have := (IsModification.birational I.blowupToBase).irreducibleSpace
  have := isIntegral_of_irreducibleSpace_of_isReduced I.blowup
  have := isNoetherian_of_finiteType I.blowupToBase
  let j := I.blowup.fromSpecStalk (genericPoint I.blowup)
  have : IsFinite j.fromNormalization :=
    isFinite_fromNormalization_fromSpecStalk_genericPoint_of_locallyOfFiniteType
      (I.blowupToBase ≫ f)
  have : IsModification j.fromNormalization := by unfold j; infer_instance
  let π := j.fromNormalization ≫ I.blowupToBase
  refine ⟨j.normalization, inferInstance,
    isNormalScheme_normalization_of_field (K := I.blowup.functionField) j,
    j.fromNormalization, inferInstance, inferInstance, inferInstance, ?_⟩
  exact ((IsModification.birational π).topologicalKrullDim_eq_of_locallyOfFiniteType
    (π ≫ f) f).trans dim

/-- Outside the exceptional fiber every singular point lies over a singular point. -/
theorem singular_image_of_blowup (x : X) (cl : IsClosed {x})
    (q : W ⟶ (X.fromSpecResidueField x).ker.blowup) [IsFinite q]
    [IsModification (q ≫ (X.fromSpecResidueField x).ker.blowupToBase)]
    (w : W) (hw : Singular w) :
    (q ≫ (X.fromSpecResidueField x).ker.blowupToBase) w = x ∨
    Singular ((q ≫ (X.fromSpecResidueField x).ker.blowupToBase) w) := by
  let π := q ≫ (X.fromSpecResidueField x).ker.blowupToBase
  by_cases eq : π w = x
  · exact Or.inl eq
  let U : X.Opens := ⟨{x}ᶜ, cl.isOpen_compl⟩
  have : Nonempty U := ⟨⟨π w, eq⟩⟩
  have : IsIso (π ∣_ U) := finite_over_blowup_iso x cl q U (fun h ↦ h rfl)
  let z : (π ⁻¹ᵁ U).toScheme := ⟨w, eq⟩
  have e : U.ι ((π ∣_ U) z) = π w := by
    rw [← Scheme.Hom.comp_apply, morphismRestrict_ι, Scheme.Hom.comp_apply, Scheme.Opens.ι_apply]
  right
  intro reg
  apply hw
  exact (isRegularLocalRing_stalk_iff_of_isOpenImmersion (π ⁻¹ᵁ U).ι z).mpr
    ((isRegularLocalRing_stalk_iff_of_isOpenImmersion (π ∣_ U) z).mp
      ((isRegularLocalRing_stalk_iff_of_isOpenImmersion U.ι _).mp (e ▸ reg)))

/-- The first normalized blowup leaves only finitely many singularities, all over the
original point. The new surface need no longer be affine. -/
theorem isolated_blowup_step [PerfectField K] (f : X ⟶ Spec (.of K)) [LocallyOfFiniteType f]
    [QuasiCompact f] (dim : topologicalKrullDim X = 2) (x : X)
    (one : {y : X | Singular y} = {x}) :
    ∃ (Z : Scheme.{u}) (_ : IsIntegral Z) (_ : IsNormalScheme Z)
      (q : Z ⟶ (X.fromSpecResidueField x).ker.blowup),
      IsFinite q ∧ IsModification q ∧
      IsModification (q ≫ (X.fromSpecResidueField x).ker.blowupToBase) ∧
      topologicalKrullDim Z = 2 ∧ {z : Z | Singular z}.Finite ∧
      ∀ z : Z, Singular z → (q ≫ (X.fromSpecResidueField x).ker.blowupToBase) z = x := by
  have sing : Singular x := show x ∈ {y : X | Singular y} by rw [one]; exact rfl
  have cl := sing.isClosed f dim
  obtain ⟨Z, int, norm, q, fin, modif, comp, dz⟩ := normalized_point_blowup f dim x cl
  let π := q ≫ (X.fromSpecResidueField x).ker.blowupToBase
  refine ⟨Z, int, norm, q, fin, modif, comp, dz, singular_finite (π ≫ f) dz, ?_⟩
  intro z hz
  rcases singular_image_of_blowup x cl q z hz with h | h
  · exact h
  · exact show π z ∈ ({x} : Set X) by rw [← one]; exact h

end Surfaces.Geonormal.Taylor
