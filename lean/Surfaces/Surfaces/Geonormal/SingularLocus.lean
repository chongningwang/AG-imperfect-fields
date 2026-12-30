/-
Copyright (c) 2026 The Surfaces contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Surfaces contributors
-/
module

public import Surfaces.Geonormal.GeometricChains
public import Surfaces.Geonormal.Compactification
import all Surfaces.Geonormal.GeometricChains
import all Surfaces.Red.Models.Resolution.Minimal
import TauCeti.AlgebraicGeometry.Morphisms.Smooth.Locus.Basic
import TauCeti.AlgebraicGeometry.Morphisms.FiniteType.Basic
import TauCeti.RingTheory.RegularLocalRing.Smooth
import TauCeti.RingTheory.Smooth.Field

/-! # Isolated singularities of normal surfaces -/

public section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry Surfaces.Red

namespace Surfaces.Geonormal

universe u
variable {X : Scheme.{u}} {K : Type u} [Field K]

/-- At a point over a perfect field, regularity implies smoothness. -/
theorem smooth_at_regular [PerfectField K] (f : X ⟶ Spec (.of K)) [LocallyOfFiniteType f]
    (x : X) [IsRegularLocalRing (X.presheaf.stalk x)] : x ∈ f.smoothLocus := by
  obtain ⟨U, hU, hx, -⟩ := exists_isAffineOpen_mem_and_subset (show x ∈ ⊤ from trivial)
  rw [f.mem_smoothLocus_iff_isSmoothAt (U := ⟨U, hU⟩) hx]
  let _ := ((Scheme.ΓSpecIso (.of K)).inv ≫ f.appLE ⊤ U le_top).hom.toAlgebra
  have : Algebra.FiniteType K Γ(X, U) := f.finiteType_ΓSpecIso_inv_comp_appLE hU
  let _ := TopCat.Presheaf.algebra_section_stalk X.presheaf ⟨x, hx⟩
  have := hU.isLocalization_stalk ⟨x, hx⟩
  let p := (hU.primeIdealOf ⟨x, hx⟩).asIdeal
  have : IsRegularLocalRing (Localization.AtPrime p) :=
    IsRegularLocalRing.of_ringEquiv (IsLocalization.algEquiv p.primeCompl
      (X.presheaf.stalk x) (Localization.AtPrime p)).toRingEquiv
  exact TauCeti.formallySmooth_of_isRegularLocalRing

/-- Over a perfect field the singular points form the complement of the smooth locus. -/
theorem singular_eq_compl_smoothLocus [PerfectField K] (f : X ⟶ Spec (.of K))
    [LocallyOfFiniteType f] : {x : X | Singular x} = (f.smoothLocus : Set X)ᶜ := by
  ext x
  change (¬ IsRegularLocalRing (X.presheaf.stalk x)) ↔ x ∉ f.smoothLocus
  apply not_congr
  refine ⟨fun h ↦ smooth_at_regular f x, fun hx ↦ ?_⟩
  have := f.smooth_smoothLocus_ι_comp
  exact (isRegularLocalRing_stalk_iff_of_isOpenImmersion f.smoothLocus.ι ⟨x, hx⟩).mpr
    (isRegularLocalRing_stalk_of_smooth (f.smoothLocus.ι ≫ f) ⟨x, hx⟩)

variable [IsIntegral X] [IsNormalScheme X]

/-- Normality excludes singularities at all nonclosed points of a surface. -/
theorem Singular.isClosed (f : X ⟶ Spec (.of K)) [LocallyOfFiniteType f]
    (dim : topologicalKrullDim X = 2) {x : X} (sing : Singular x) : IsClosed {x} := by
  let _ : X.Over (Spec (.of K)) := ⟨f⟩
  have : LocallyOfFiniteType (X ↘ Spec (.of K)) := inferInstanceAs (LocallyOfFiniteType f)
  have : IsLocallyNoetherian X := LocallyOfFiniteType.isLocallyNoetherian f
  by_contra nc
  apply sing
  by_cases eq : x = genericPoint X
  · subst x
    exact inferInstanceAs (IsRegularLocalRing X.functionField)
  have := IsNormalScheme.isDiscreteValuationRing_stalk x (prime_of_dimension_two K dim eq nc)
  infer_instance

/-- The singular locus of a normal surface of finite type over a perfect field is finite. -/
theorem singular_finite [PerfectField K] (f : X ⟶ Spec (.of K)) [LocallyOfFiniteType f]
    [QuasiCompact f] (dim : topologicalKrullDim X = 2) : {x : X | Singular x}.Finite := by
  have := isNoetherian_of_finiteType f
  apply Surfaces.Red.finite_closed
  · rw [singular_eq_compl_smoothLocus f]
    exact f.smoothLocus.isOpen.isClosed_compl
  · exact fun _ h ↦ Singular.isClosed f dim h

/-- Isolate a point from all other singularities inside an affine neighbourhood. -/
theorem exists_affine_isolated [PerfectField K] (f : X ⟶ Spec (.of K))
    [LocallyOfFiniteType f] (dim : topologicalKrullDim X = 2) (x : X) :
    ∃ U : X.Opens, IsAffineOpen U ∧ x ∈ U ∧ ∀ y ∈ U, Singular y → y = x := by
  obtain ⟨V, hV, hx, -⟩ := exists_isAffineOpen_mem_and_subset (show x ∈ ⊤ from trivial)
  have : Nonempty V := ⟨⟨x, hx⟩⟩
  have : IsAffine V.toScheme := hV
  have : IsNormalScheme V.toScheme := .of_isOpenImmersion V.ι
  have dv := (topologicalKrullDim_eq_of_isOpenEmbedding_of_locallyOfFiniteType
    f V.ι.isOpenEmbedding).trans dim
  have fin := singular_finite (V.ι ≫ f) dv
  let S := {y : X | y ∈ V ∧ Singular y ∧ y ≠ x}
  have finS : S.Finite := by
    apply (fin.image V.ι).subset
    intro y hy
    refine ⟨⟨y, hy.1⟩, ?_, rfl⟩
    exact fun reg ↦ hy.2.1 ((isRegularLocalRing_stalk_iff_of_isOpenImmersion
      V.ι ⟨y, hy.1⟩).mpr reg)
  have cl : IsClosed S := by
    rw [← Set.biUnion_of_singleton S]
    exact finS.isClosed_biUnion fun _ hy ↦ Singular.isClosed f dim hy.2.1
  let O : X.Opens := ⟨Sᶜ, cl.isOpen_compl⟩
  have hx' : x ∈ V ⊓ O := ⟨hx, fun h ↦ h.2.2 rfl⟩
  obtain ⟨U, hu, mem, le⟩ := exists_isAffineOpen_mem_and_subset hx'
  refine ⟨U, hu, mem, fun y hy sing ↦ ?_⟩
  by_contra ne
  exact (le hy).2 ⟨(le hy).1, sing, ne⟩

namespace Taylor

variable (K)

/-- The affine resolution input needed at a single singularity. -/
@[expose] def IsolatedResolutionExists : Prop :=
  ∀ {Y : Scheme.{u}} [IsIntegral Y] [IsNormalScheme Y] [IsAffine Y]
    (g : Y ⟶ Spec (.of K)) [LocallyOfFiniteType g], topologicalKrullDim Y = 2 →
    ∀ y : Y, {z : Y | Singular z} = {y} →
      ∃ (W : Scheme.{u}) (_ : IsIntegral W) (_ : IsRegular W)
        (π : W ⟶ Y), IsModification π

variable [IsAlgClosed K] [X.Over (Spec (.of K))]
  [LocallyOfFiniteType (X ↘ Spec (.of K))] {x : X}

/-- Resolution on affine surfaces with exactly one singularity suffices locally. -/
theorem ReferenceResolution.exists_of_isolated (resolve : IsolatedResolutionExists K)
    (dim : topologicalKrullDim X = 2) (sing : Singular x) :
    Nonempty (ReferenceResolution (X.presheaf.stalk x)) := by
  have : IsLocallyNoetherian X := LocallyOfFiniteType.isLocallyNoetherian (X ↘ Spec (.of K))
  obtain ⟨U, aff, hx, iso⟩ := exists_affine_isolated (X ↘ Spec (.of K)) dim x
  have : Nonempty U := ⟨⟨x, hx⟩⟩
  have : IsAffine U.toScheme := aff
  have : IsNormalScheme U.toScheme := .of_isOpenImmersion U.ι
  have du := (topologicalKrullDim_eq_of_isOpenEmbedding_of_locallyOfFiniteType
    (X ↘ Spec (.of K)) U.ι.isOpenEmbedding).trans dim
  have one : {z : U.toScheme | Singular z} = {⟨x, hx⟩} := by
    ext z
    change (¬ IsRegularLocalRing (U.toScheme.presheaf.stalk z)) ↔ z = ⟨x, hx⟩
    rw [← isRegularLocalRing_stalk_iff_of_isOpenImmersion U.ι z]
    exact ⟨fun h ↦ Subtype.ext (iso z.val z.prop h), fun e ↦ by subst z; exact sing⟩
  obtain ⟨W, int, reg, π, modif⟩ := resolve (U.ι ≫ X ↘ Spec (.of K)) du ⟨x, hx⟩ one
  exact ⟨ofNeighborhood U hx π (surface_stalk_dim K dim (sing.isClosed (X ↘ Spec (.of K)) dim))⟩

/-- The genus dichotomy assuming resolution only for isolated affine singularities. -/
theorem local_geometric_genus_of_isolated (resolve : IsolatedResolutionExists K)
    {p : ℕ} [CharP K p] (large : 7 ≤ p) (dim : topologicalKrullDim X = 2)
    (sing : Singular x)
    (D : Derivation K (X.presheaf.stalk x) (X.presheaf.stalk x))
    {t : X.presheaf.stalk x} (ht : t ∈ IsLocalRing.maximalIdeal _) (hit : D t = 1)
    (ci : OnePresentation K (X.presheaf.stalk x)
      ((IsLocalRing.maximalIdeal (X.presheaf.stalk x)).spanFinrank - 2)) :
    HasTypeACompletion K (X.presheaf.stalk x) ∨ p / 6 ≤ localGeometricGenus K
      (ReferenceResolution.exists_of_isolated K resolve dim sing) :=
  local_geometric_genus_bound K large dim (sing.isClosed (X ↘ Spec (.of K)) dim) sing D ht hit ci _

end Taylor

end Surfaces.Geonormal
