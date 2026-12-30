/-
Copyright (c) 2026 The Surfaces contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Surfaces contributors
-/
module

public import Surfaces.Eff.PencilAdjunction
public import Surfaces.Eff.RationalGenerators
public import Surfaces.Red.Duality.Powers

/-! # Relative vanishing for powers of the exceptional ideal at a closed point -/

public section

open CategoryTheory Functor.LaxMonoidal MonoidalCategory AlgebraicGeometry
open TauCeti.AlgebraicGeometry Filter
open Scheme.Modules Surfaces.Red.Ample
open TauCeti.AlgebraicGeometry.LineBundleClass

namespace Surfaces.Eff

universe u

variable {k : Type u} [Field k] {Y : Scheme.{u}} [Y.Over (Spec (.of k))]

private theorem chart_sections (J : Y.IdealSheafData) [IsIntegral Y] [IsIntegral J.blowup]
    [IsDominant J.blowupToBase] (U : Y.affineOpens) [IsAffineHom (J.blowupToBase ⁻¹ᵁ U.val).ι] :
    let V := J.blowupToBase ⁻¹ᵁ U.val
    let L := J.isEffectiveCartier_comap_blowupToBase.toInvertibleSheaf
    let P := (InvertibleSheaf.pullback V.ι).obj L
    ∀ x : V.toScheme, ∃ t : Γ(P.obj, ⊤), x ∈ P.obj.nonvanishingLocus t ∧
      IsAffineOpen (P.obj.nonvanishingLocus t) := by
  intro V L P x
  have gen : ∀ z : V.toScheme, ∃ e : Γ(L.obj, V), V.ι z ∈ L.obj.nonvanishingLocus e := by
    intro z
    obtain ⟨s, mem, _⟩ := BlowupChart.local_sections J U.val U.property z.val z.property
    exact ⟨s, mem⟩
  obtain ⟨s, mem, aff⟩ := BlowupChart.local_sections J U.val U.property x.val x.property
  have le : ⊤ ≤ V.ι ⁻¹ᵁ V := fun z _ ↦ z.property
  let t := V.ι.pullbackSectionsLE L.obj V ⊤ le s
  have eq : P.obj.nonvanishingLocus t = V.ι ⁻¹ᵁ L.obj.nonvanishingLocus s := by
    change ((Scheme.Modules.pullback V.ι).obj L.obj).nonvanishingLocus t = _
    unfold t
    rw [Scheme.Hom.pullbackSectionsLE_apply, nonvanishingLocus_map,
      Pencil.locus L V.ι gen s aff, top_inf_eq]
  exact ⟨t, eq.symm ▸ (show x ∈ V.ι ⁻¹ᵁ L.obj.nonvanishingLocus s from mem),
    eq.symm ▸ aff.preimage V.ι⟩

private theorem restrict_power {X : Scheme.{u}} (I : X.IdealSheafData)
    (d : I.IsEffectiveCartier) (V : X.Opens) (N : X.Modules) (n : ℕ) :
    let P := (InvertibleSheaf.pullback V.ι).obj d.toInvertibleSheaf
    Nonempty (((I ^ n).sheaf ⊗ N).restrict V.ι ≅ N.restrict V.ι ⊗ (power P n).obj) := by
  intro P
  let D := (TauCeti.isEffectiveCartier_pow d n).toInvertibleSheaf
  obtain ⟨e⟩ := mk_eq_mk_iff.mp (show mk ((InvertibleSheaf.pullback V.ι).obj D) =
      mk (power P n) by
    unfold D P
    rw [← pullback_mk, mk_toInvertibleSheaf_pow d n, pullback_pow, pullback_mk, power_mk])
  let a : (I ^ n).sheaf.restrict V.ι ≅ (power P n).obj := by
    rw [← (TauCeti.isEffectiveCartier_pow d n).toInvertibleSheaf_obj]
    exact (restrictFunctorIsoPullback V.ι).app _ ≪≫ e
  exact ⟨(asIso (μ (restrictFunctor V.ι) (I ^ n).sheaf N)).symm ≪≫
    (β_ _ _) ≪≫ whiskerLeftIso (N.restrict V.ι) a⟩

/-- Relative vanishing on a rational point blowup for every coherent sheaf upstairs. -/
theorem RationalModel.point_serre (h : RationalModel (Y ↘ Spec (.of k)))
    (y : Y) (cl : IsClosed {y}) (U : Y.affineOpens) (hy : y ∈ U.val) :
    let J := (Y.fromSpecResidueField y).ker
    let f := J.blowupToBase
    let V := f ⁻¹ᵁ U.val
    let I := J.comap f
    ∀ (N : J.blowup.Modules) [N.IsFinitePresentation], ∀ᶠ n : ℕ in atTop,
      Subsingleton (Cohomology (((I ^ n).sheaf ⊗ N).restrict V.ι) 1) := by
  intro J f V I N fp
  obtain ⟨modif, z⟩ := h.point y cl
  let _ : J.blowup.Over (Spec (.of k)) := ⟨f ≫ Y ↘ Spec (.of k)⟩
  have := h.integral
  have := z.integral
  have := z.normal
  have : IsProper (Y ↘ Spec (.of k)) := h.proper
  have : IsProper (J.blowup ↘ Spec (.of k)) := z.proper
  have := isNoetherian_of_finiteType (J.blowup ↘ Spec (.of k))
  have : IsNoetherian V.toScheme := isNoetherian_of_finiteType V.ι
  have : Nonempty U.val := ⟨⟨y, hy⟩⟩
  have : IsAffine U.val.toScheme := U.property
  have : IsAffineHom U.val.ι := IsAffineHom.of_comp U.val.ι (Y ↘ Spec (.of k))
  have : IsAffineHom V.ι := MorphismProperty.of_isPullback (isPullback_morphismRestrict f U.val)
    inferInstance
  let d : I.IsEffectiveCartier := J.isEffectiveCartier_comap_blowupToBase
  let P := (InvertibleSheaf.pullback V.ι).obj d.toInvertibleSheaf
  let M := N.restrict V.ι
  filter_upwards [eventually_exists_generatingSections_tensor_tensorPow M
    (chart_sections J U)] with n gen
  obtain ⟨σ, hs⟩ := gen
  have : Finite σ.I := hs.finite
  have : Epi σ.π := σ.epi
  have := InvertibleSheaf.isFinitePresentation_obj (power P n)
  have : (M ⊗ (power P n).obj).IsFinitePresentation :=
    TauCeti.SheafOfModules.isFinitePresentation_tensorObj (R := V.toScheme.sheaf)
  have van : Subsingleton (Cohomology (M ⊗ (power P n).obj) 1) :=
    rational_generated_one (k := k) f z.ample h.dim h.rational U.val U.property σ.π
  obtain ⟨a⟩ := restrict_power I d V N n
  exact @Equiv.subsingleton _ _
    ((cohomologyFunctor _ 1).mapIso a).addCommGroupIsoToAddEquiv.toEquiv van

/-- The restriction kernels of an upstairs dualizing sheaf eventually have zero H¹. -/
theorem RationalModel.point_order_vanishing (h : RationalModel (Y ↘ Spec (.of k)))
    (y : Y) (cl : IsClosed {y}) (U : Y.affineOpens) (hy : y ∈ U.val) :
    let J := (Y.fromSpecResidueField y).ker
    let f := J.blowupToBase
    let V := f ⁻¹ᵁ U.val
    let i := ((J.comap f).comap V.ι).subschemeι ≫ V.ι
    let _ : J.blowup.Over (Spec (.of k)) := ⟨f ≫ Y ↘ Spec (.of k)⟩
    ∀ (N : J.blowup.Modules) [N.IsFinitePresentation], DualizingAt k J.blowup 2 N →
      ∀ᶠ n : ℕ in atTop,
        Subsingleton (Cohomology ((vanishingOrder i N n).restrict V.ι) 1) := by
  intro J f V i over N fp dual
  filter_upwards [h.point_serre y cl U hy N] with n van
  obtain ⟨a⟩ := (h.exceptional_sequence y cl U hy N dual).2.1 n
  let e := (restrictFunctor V.ι).mapIso a
  exact @Equiv.subsingleton _ _
    ((cohomologyFunctor _ 1).mapIso e).addCommGroupIsoToAddEquiv.toEquiv van

/-- Singular point comparison assuming only the coherent presentations for adjunction. -/
theorem RationalModel.singular_comparison_of_presentations [Infinite k]
    (h : RationalModel (Y ↘ Spec (.of k))) (y : Y) (cl : IsClosed {y})
    (sing : ¬ IsRegularLocalRing (Y.presheaf.stalk y)) (U : Y.affineOpens) (hy : y ∈ U.val)
    (M : Y.Modules) [M.IsFinitePresentation] (can : DualizingAt k Y 2 M) :
    let I := (Y.fromSpecResidueField y).ker
    let f := I.blowupToBase
    let V := f ⁻¹ᵁ U.val
    let _ : I.blowup.Over (Spec (.of k)) := ⟨f ≫ Y ↘ Spec (.of k)⟩
    (∀ F : (I.comap f).subscheme.Modules, F.IsFinitePresentation →
      ∃ (A : I.blowup.Modules) (_ : A.IsFinitePresentation)
        (p : A ⟶ (pushforward (I.comap f).subschemeι).obj F), Epi p ∧
        ∀ x, cohomologyMap p 1 x = 0) →
    ∃ (N : I.blowup.Modules) (_ : N.IsFinitePresentation) (_ : DualizingAt k I.blowup 2 N)
      (a : (Scheme.Modules.pullback f).obj M ⟶ N),
      IsIso ((pullbackPushforwardAdjunction f).homEquiv M N a) ∧
      IsIso ((restrictFunctor (f ⁻¹ᵁ f.isoLocus).ι).map a) ∧
      Subsingleton (Cohomology (N.restrict V.ι) 1) ∧ Epi a := by
  intro I f V over present
  obtain ⟨N, fp, dual, a, iso, away, test⟩ :=
    h.singular_pencil_comparison y cl sing U hy M can present
  obtain ⟨n, pos, van⟩ :=
    ((eventually_ge_atTop 1).and (h.point_order_vanishing y cl U hy N dual)).exists
  exact ⟨N, fp, dual, a, iso, away, test ⟨n, pos, van⟩⟩

end Surfaces.Eff
