/-
Copyright (c) 2026 The Surfaces contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Surfaces contributors
-/
module

public import Surfaces.Eff.CurveProjection
public import Surfaces.Eff.ExceptionalDegree

/-! # Duality on the exceptional scheme over the residue field -/

public section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry Surfaces.Red
open Scheme.Modules Scheme.IdealSheafData MonoidalCategory

namespace Surfaces.Eff

universe u

variable {X Y : Scheme.{u}} {k : Type u} [Field k]

/-- Restriction to an open containing the support still gives a closed immersion
into the original ambient scheme, including for a nonreduced divisor. -/
theorem restricted_closed (J : X.IdealSheafData) (V : X.Opens)
    (sub : (J.support : Set X) ⊆ V) :
    IsClosedImmersion ((J.comap V.ι).subschemeι ≫ V.ι) := by
  apply IsClosedImmersion.of_isPreimmersion
  have eq : Set.range ⇑((J.comap V.ι).subschemeι ≫ V.ι) = J.support := by
    rw [show ⇑((J.comap V.ι).subschemeι ≫ V.ι) = V.ι ∘ (J.comap V.ι).subschemeι from rfl,
      Set.range_comp, range_subschemeι, support_comap]
    exact Set.image_preimage_eq_of_subset (fun x hx ↦ ⟨⟨x, sub hx⟩, rfl⟩)
  rw [eq]
  exact J.support.isClosed

theorem exceptional_ample (f : X ⟶ Y) (amp : HasAmpleLine X)
    (y : Y) (cl : IsClosed {y}) (U : Y.Opens) (hy : y ∈ U) :
    HasAmpleLine ((((Y.fromSpecResidueField y).ker.comap f).comap (f ⁻¹ᵁ U).ι).subscheme) := by
  let I := (Y.fromSpecResidueField y).ker
  have eq : (I.support : Set Y) = {y} := (Y.fromSpecResidueField y).support_ker.trans
    (by rw [Scheme.range_fromSpecResidueField, cl.closure_eq])
  have sub : ((I.comap f).support : Set X) ⊆ f ⁻¹ᵁ U := by
    rw [support_comap]
    intro x hx
    change f x ∈ (I.support : Set Y) at hx
    rw [eq, Set.mem_singleton_iff] at hx
    exact show f x ∈ U from hx.symm ▸ hy
  have := restricted_closed (I.comap f) (f ⁻¹ᵁ U) sub
  obtain ⟨L, h⟩ := amp
  exact ⟨_, LinearSystem.ample_inverse
    (((I.comap f).comap (f ⁻¹ᵁ U).ι).subschemeι ≫ (f ⁻¹ᵁ U).ι) h⟩

theorem DualizingAt.no_maps [X.Over (Spec (.of k))] {W M : X.Modules} {n : ℕ}
    (can : DualizingAt k X n W) [M.IsFinitePresentation]
    (van : Subsingleton (Cohomology M n)) : Subsingleton (M ⟶ W) := by
  obtain ⟨t, ht⟩ := can
  exact Function.Injective.subsingleton (ht M inferInstance).injective

theorem DualizingAt.no_sections [X.Over (Spec (.of k))] {W : X.Modules} {n : ℕ}
    (can : DualizingAt k X n W) (van : Subsingleton (Cohomology (𝟙_ X.Modules) n)) :
    Subsingleton Γ(W, ⊤) := by
  exact @Equiv.subsingleton _ _ W.unitHomEquivTop.symm (can.no_maps van)

theorem exceptional_unit_one {B : X.IdealSheafData}
    (van : Subsingleton (Cohomology ((pullback B.subschemeι).obj (B ^ (0 : ℕ)).sheaf) 1)) :
    Subsingleton (Cohomology (𝟙_ B.subscheme.Modules) 1) := by
  rw [pow_zero, one_eq_top] at van
  let e := (pullback B.subschemeι).mapIso (asIso (⊤ : X.IdealSheafData).sheafι) ≪≫
    pullbackObjUnitIso B.subschemeι
  exact @Equiv.subsingleton _ _
    ((cohomologyFunctor _ 1).mapIso e.symm).addCommGroupIsoToAddEquiv.toEquiv van

private theorem constants_surjective (B : X.IdealSheafData)
    (van : Subsingleton (Cohomology B.sheaf 1)) :
    Function.Surjective (topRestriction B.subschemeι) := by
  intro s
  obtain ⟨t, ht⟩ := sections_surjective B.shortExact_toPushforwardSubscheme van s
  exact ⟨t, (B.toPushforwardSubscheme_app (U := ⊤) t).symm.trans ht⟩

/-- The degree formula and exact constants for the same residue field structure. -/
theorem RationalModel.exceptional_constants_degree_with_map {base : Y ⟶ Spec (.of k)}
    (h : RationalModel base)
    (y : Y) (cl : IsClosed {y}) (U : Y.affineOpens) (hy : y ∈ U.val) :
    let J := (Y.fromSpecResidueField y).ker
    let I := J.ideal U
    let f := J.blowupToBase
    let V := f ⁻¹ᵁ U.val
    let B := (J.comap f).comap V.ι
    let b : B.IsEffectiveCartier := J.isEffectiveCartier_comap_blowupToBase.comap V.ι
    let L := (InvertibleSheaf.pullback B.subschemeι).obj b.toInvertibleSheaf
    let _ : I.IsMaximal := point_maximal y cl U hy
    let _ := Ideal.Quotient.field I
    let K := Γ(Y, U.val) ⧸ I
    ∃ _ : B.subscheme.Over (Spec (.of K)),
      (∀ a, baseRingToGlobalSections K B.subscheme (Ideal.Quotient.mk I a) =
        topRestriction B.subschemeι (chartMap f U a)) ∧
      IsProper (B.subscheme ↘ Spec (.of K)) ∧ topologicalKrullDim B.subscheme = 1 ∧
      HasAmpleLine B.subscheme ∧ Function.Bijective (baseRingToGlobalSections K B.subscheme) ∧
      InvertibleSheaf.eulerDegree K L = (embeddingDim y : ℤ) - 1 ∧
      Subsingleton (Cohomology (𝟙_ B.subscheme.Modules) 1) ∧
      ∀ n : ℕ, Subsingleton (Cohomology ((pullback B.subschemeι).obj (B ^ n).sheaf) 1) := by
  intro J I f V B b L mx fieldI K
  obtain ⟨over, fac, prop, dim, deg, _, _, _⟩ := h.exceptional_degree y cl U hy
  obtain ⟨m, z⟩ := h.point y cl
  let _ : Y.Over (Spec (.of k)) := ⟨base⟩
  let _ : J.blowup.Over (Spec (.of k)) := ⟨f ≫ base⟩
  have := h.integral
  have := h.normal
  have := z.integral
  have := z.normal
  have : IsProper (Y ↘ Spec (.of k)) := h.proper
  have : IsProper (J.blowup ↘ Spec (.of k)) := z.proper
  have := isNoetherian_of_finiteType (Y ↘ Spec (.of k))
  have := isNoetherian_of_finiteType (J.blowup ↘ Spec (.of k))
  have : IsNoetherian V.toScheme := isNoetherian_of_finiteType V.ι
  have nz := point_center_nonzero (k := k) h.dim y cl
  have ample : HasAmpleLine B.subscheme := exceptional_ample f z.ample y cl U.val hy
  have van := h.exceptional_one (Y.fromSpecResidueField y) nz U
  have unit := exceptional_unit_one (B := B) (van 0)
  have one : Subsingleton (Cohomology B.sheaf 1) := restrict_ideal_one _ V
    (rational_ideal_one (k := k) f z.ample h.dim h.rational J U.val U.property)
  have := Modification.contraction f
  have := chartMap_iso f U
  have sur : Function.Surjective (baseRingToGlobalSections K B.subscheme) := by
    intro s
    obtain ⟨t, rfl⟩ := constants_surjective B one s
    obtain ⟨a, rfl⟩ := (ConcreteCategory.bijective_of_isIso (chartMap f U)).surjective t
    exact ⟨_, fac a⟩
  have : Nonempty B.subscheme := by
    by_contra! empty
    have e := topologicalKrullDim_zero_of_discreteTopology B.subscheme
    rw [dim] at e
    norm_num at e
  exact ⟨over, fac, prop, dim, ample, ⟨RingHom.injective _, sur⟩, deg, unit, van⟩

theorem RationalModel.exceptional_constants_degree {base : Y ⟶ Spec (.of k)}
    (h : RationalModel base)
    (y : Y) (cl : IsClosed {y}) (U : Y.affineOpens) (hy : y ∈ U.val) :
    let J := (Y.fromSpecResidueField y).ker
    let I := J.ideal U
    let f := J.blowupToBase
    let V := f ⁻¹ᵁ U.val
    let B := (J.comap f).comap V.ι
    let b : B.IsEffectiveCartier := J.isEffectiveCartier_comap_blowupToBase.comap V.ι
    let L := (InvertibleSheaf.pullback B.subschemeι).obj b.toInvertibleSheaf
    let _ : I.IsMaximal := point_maximal y cl U hy
    let _ := Ideal.Quotient.field I
    let K := Γ(Y, U.val) ⧸ I
    ∃ _ : B.subscheme.Over (Spec (.of K)),
      IsProper (B.subscheme ↘ Spec (.of K)) ∧ topologicalKrullDim B.subscheme = 1 ∧
      HasAmpleLine B.subscheme ∧ Function.Bijective (baseRingToGlobalSections K B.subscheme) ∧
      InvertibleSheaf.eulerDegree K L = (embeddingDim y : ℤ) - 1 ∧
      Subsingleton (Cohomology (𝟙_ B.subscheme.Modules) 1) ∧
      ∀ n : ℕ, Subsingleton (Cohomology ((pullback B.subschemeι).obj (B ^ n).sheaf) 1) := by
  obtain ⟨o, _, hrest⟩ := h.exceptional_constants_degree_with_map y cl U hy
  exact ⟨o, hrest⟩

/-- The exceptional scheme has exact constants, a coherent dualizing sheaf,
and no maps from any nonnegative exceptional twist to that sheaf. -/
theorem RationalModel.exceptional_duality {base : Y ⟶ Spec (.of k)} (h : RationalModel base)
    (y : Y) (cl : IsClosed {y}) (U : Y.affineOpens) (hy : y ∈ U.val) :
    let J := (Y.fromSpecResidueField y).ker
    let I := J.ideal U
    let f := J.blowupToBase
    let V := f ⁻¹ᵁ U.val
    let B := (J.comap f).comap V.ι
    let b : B.IsEffectiveCartier := J.isEffectiveCartier_comap_blowupToBase.comap V.ι
    let L := (InvertibleSheaf.pullback B.subschemeι).obj b.toInvertibleSheaf
    let _ : I.IsMaximal := point_maximal y cl U hy
    let _ := Ideal.Quotient.field I
    let K := Γ(Y, U.val) ⧸ I
    ∃ _ : B.subscheme.Over (Spec (.of K)),
      IsProper (B.subscheme ↘ Spec (.of K)) ∧ topologicalKrullDim B.subscheme = 1 ∧
      HasAmpleLine B.subscheme ∧ Function.Bijective (baseRingToGlobalSections K B.subscheme) ∧
      (¬ IsRegularLocalRing (Y.presheaf.stalk y) → 2 ≤ InvertibleSheaf.eulerDegree K L) ∧
      Subsingleton (Cohomology (𝟙_ B.subscheme.Modules) 1) ∧
      ∃ W : B.subscheme.Modules, W.IsFinitePresentation ∧ DualizingAt K B.subscheme 1 W ∧
        Subsingleton Γ(W, ⊤) ∧
        ∀ n : ℕ, Subsingleton ((pullback B.subschemeι).obj (B ^ n).sheaf ⟶ W) := by
  intro J I f V B b L mx fieldI K
  obtain ⟨over, prop, dim, ample, con, deg, unit, van⟩ := h.exceptional_constants_degree y cl U hy
  obtain ⟨lo, reg⟩ := h.embedding_bounds y cl
  have lower : ¬ IsRegularLocalRing (Y.presheaf.stalk y) → 2 ≤ L.eulerDegree K := by
    rw [deg, ← reg]
    omega
  have := isNoetherian_of_finiteType (B.subscheme ↘ Spec (.of K))
  obtain ⟨W, fp, dual⟩ := CanonicalExistence.curve_dualizing (k := K) ample dim
  refine ⟨over, prop, dim, ample, con, lower, unit, W, fp, dual,
    dual.no_sections unit, fun n ↦ ?_⟩
  have := (h.point y cl).2.proper
  have := isNoetherian_of_finiteType (f ≫ base)
  have : IsNoetherian V.toScheme := isNoetherian_of_finiteType V.ι
  have := ideal_coherent (B ^ n)
  exact dual.no_maps (van n)

end Surfaces.Eff
