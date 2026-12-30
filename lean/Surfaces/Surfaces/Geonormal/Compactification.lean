/-
Copyright (c) 2026 The Surfaces contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Surfaces contributors
-/
module

public import Surfaces.Geonormal.LocalResolution
import Surfaces.Red.Models.Projective.ProjectiveImage
import TauCeti.AlgebraicGeometry.Chow
import TauCeti.AlgebraicGeometry.Normalization.Normal
import TauCeti.AlgebraicGeometry.Normalization.Finite
import TauCeti.AlgebraicGeometry.Scheme.KrullDimension
import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.TwistingSheaf.Ample
import Mathlib.AlgebraicGeometry.ZariskisMainTheorem

/-! # Normal projective models of affine neighborhoods -/

public section
noncomputable section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry Surfaces.Red Surfaces.Eff

namespace Surfaces.Geonormal.Taylor

universe u
variable {K : Type u} [Field K] {X Y : Scheme.{u}}

/-- On each affine chart the normalization in an affine open immersion is
finite by the Nagata property of finitely generated algebras over a field. -/
theorem finite_open_normalization (β : Y ⟶ Spec (.of K)) [LocallyOfFiniteType β]
    (j : X ⟶ Y) [IsOpenImmersion j] [IsAffineHom j] [IsReduced X] :
    IsFinite j.fromNormalization := by
  refine j.isFinite_fromNormalization_iff.mpr fun U hU ↦ ?_
  let _ := (j.app U).hom.toAlgebra
  let _ := ((Scheme.ΓSpecIso (.of K)).inv ≫ β.appLE ⊤ U le_top).hom.toAlgebra
  have : Algebra.FiniteType K Γ(Y, U) := β.finiteType_ΓSpecIso_inv_comp_appLE hU
  have := TauCeti.Ring.IsUniversallyJapanese.isNagata_of_finiteType K Γ(Y, U)
  have ft := j.finiteType_appLE hU (hU.preimage j) le_rfl
  rw [Scheme.Hom.appLE_eq_app] at ft
  have : Algebra.FiniteType Γ(Y, U) Γ(X, j ⁻¹ᵁ U) := ft
  exact TauCeti.Ring.IsNagata.finite_integralClosure (R := Γ(Y, U)) Γ(X, j ⁻¹ᵁ U)

/-- An affine normal integral variety embeds as a dense open of a normal
proper variety with an ample line bundle, preserving the ground field map. -/
theorem normal_projective_model [IsAffine X] [IsIntegral X] [IsNormalScheme X]
    (f : X ⟶ Spec (.of K)) [LocallyOfFiniteType f] :
    ∃ (Z : Scheme.{u}) (_ : IsIntegral Z) (_ : IsNormalScheme Z)
      (i : X ⟶ Z) (_ : IsOpenImmersion i) (γ : Z ⟶ Spec (.of K)),
      i ≫ γ = f ∧ IsProper γ ∧ (∃ L : LineBundleClass Z, L.IsAmple) ∧
      topologicalKrullDim Z = topologicalKrullDim X := by
  obtain ⟨σ, _, P, j, e, hj, he⟩ := TauCeti.exists_projectiveClosedModel f
  let _ : P.left.Over (Spec (.of K)) := ⟨P.hom⟩
  have : e.left.IsOver (Spec (.of K)) := ⟨Over.w e⟩
  have := Scheme.IsProjectiveOver.of_isClosedImmersion K e.left
  have proper : IsProper P.hom := inferInstanceAs (IsProper (P.left ↘ Spec (.of K)))
  let a : X ⟶ P.left := j.left
  have : IsOpenImmersion a := hj
  have : IsAffineHom a := IsAffineHom.of_comp a P.hom
  have := isNoetherian_of_finiteType f
  have := finite_open_normalization P.hom a
  obtain ⟨n, b, _, _⟩ := Scheme.IsProjectiveOver.exists_isClosedImmersion_pi
    (X := P.left) (R := K)
  let γ := a.fromNormalization ≫ P.hom
  have : IsProper γ := inferInstanceAs (IsProper (a.fromNormalization ≫ P.hom))
  refine ⟨a.normalization, inferInstance, inferInstance, a.toNormalization, inferInstance,
    γ, ?_, inferInstance, ?_, ?_⟩
  · rw [show γ = a.fromNormalization ≫ P.hom from rfl, ← Category.assoc,
      Scheme.Hom.toNormalization_fromNormalization]
    exact Over.w j
  · exact ⟨_, LinearSystem.ample_inverse (a.fromNormalization ≫ b)
      (TauCeti.SymmetricAlgebra.isAmple_twistingSheaf K (Fin (n + 2) → K) one_pos)⟩
  · exact (topologicalKrullDim_eq_of_isOpenEmbedding_of_locallyOfFiniteType γ
      a.toNormalization.isOpenEmbedding).symm

variable (K) [IsAlgClosed K] [X.Over (Spec (.of K))]
  [LocallyOfFiniteType (X ↘ Spec (.of K))] [IsIntegral X] [IsNormalScheme X] {x : X}

/-- Projective surface resolution yields a local resolution at every closed
point of a normal surface locally of finite type over the ground field. -/
theorem ReferenceResolution.exists_of_resolutionExists (resolve : ResolutionExists K)
    (dim : topologicalKrullDim X = 2) (closed : IsClosed ({x} : Set X)) :
    Nonempty (ReferenceResolution (X.presheaf.stalk x)) := by
  have : IsLocallyNoetherian X := LocallyOfFiniteType.isLocallyNoetherian (X ↘ Spec (.of K))
  obtain ⟨U, aff, hx, -⟩ := exists_isAffineOpen_mem_and_subset (show x ∈ ⊤ from trivial)
  have : Nonempty U := ⟨⟨x, hx⟩⟩
  have : IsAffine U.toScheme := aff
  have : IsNormalScheme U.toScheme := .of_isOpenImmersion U.ι
  obtain ⟨Z, int, norm, i, oi, γ, -, proper, amp, dz⟩ :=
    normal_projective_model (U.ι ≫ X ↘ Spec (.of K))
  have du := topologicalKrullDim_eq_of_isOpenEmbedding_of_locallyOfFiniteType
    (X ↘ Spec (.of K)) U.ι.isOpenEmbedding
  exact exists_of_projective_model K U hx i γ (dz.trans (du.trans dim)) amp resolve
    (surface_stalk_dim K dim closed)

/-- The local geometric genus bound using the project's projective resolution
input, without any projectivity assumption on the original surface. -/
theorem local_geometric_genus_of_resolutionExists (resolve : ResolutionExists K)
    {p : ℕ} [CharP K p] (large : 7 ≤ p) (dim : topologicalKrullDim X = 2)
    (closed : IsClosed ({x} : Set X)) (sing : ¬ IsRegularLocalRing (X.presheaf.stalk x))
    (D : Derivation K (X.presheaf.stalk x) (X.presheaf.stalk x))
    {t : X.presheaf.stalk x} (ht : t ∈ IsLocalRing.maximalIdeal _) (hit : D t = 1)
    (ci : OnePresentation K (X.presheaf.stalk x)
      ((IsLocalRing.maximalIdeal (X.presheaf.stalk x)).spanFinrank - 2)) :
    HasTypeACompletion K (X.presheaf.stalk x) ∨ p / 6 ≤ localGeometricGenus K
      (ReferenceResolution.exists_of_resolutionExists K resolve dim closed) :=
  local_geometric_genus_bound K large dim closed sing D ht hit ci _

end Surfaces.Geonormal.Taylor
