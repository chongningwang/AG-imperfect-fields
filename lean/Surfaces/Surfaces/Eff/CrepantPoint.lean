/-
Copyright (c) 2026 The Surfaces contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Surfaces contributors
-/
module

public import Surfaces.Eff.CanonicalResolution
public import TauCeti.AlgebraicGeometry.LineBundle.Hom

/-! # Pullback of the canonical line bundle along singular point blowups -/

public section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry Scheme.Modules Surfaces.Red

namespace Surfaces.Eff

universe u

variable {X Y : Scheme.{u}} {k : Type u} [Field k]

/-- A surjection from a line bundle that is an isomorphism on a nonempty
open of an integral scheme is an isomorphism. -/
theorem iso_of_line_epi [IsIntegral X] {M N : X.Modules} [SheafOfModules.isInvertible X M]
    (a : M ⟶ N) [Epi a] (U : X.Opens) [Nonempty U]
    [IsIso ((restrictFunctor U.ι).map a)] : IsIso a := by
  let L : InvertibleSheaf X := ⟨M, inferInstance⟩
  have : Mono a := by
    constructor
    intro P b c eq
    let F := restrictFunctor U.ι
    have e : F.map b = F.map c := by
      rw [← cancel_mono (F.map a), ← F.map_comp, ← F.map_comp, eq]
    let u := (restrictAdjunction U.ι).unit
    have t : b ≫ u.app L.obj = c ≫ u.app L.obj := by
      exact (u.naturality b).trans ((congrArg (fun d ↦ u.app P ≫ (pushforward U.ι).map d)
        e).trans (u.naturality c).symm)
    apply L.hom_ext_of_app U
    intro V le
    have := isIso_restrictAdjunction_unit_app_app U.ι L.obj (V := V) (by simpa using le)
    rw [← cancel_mono ((u.app L.obj).app V)]
    exact congrArg (fun d ↦ Scheme.Modules.Hom.app d V) t
  exact isIso_of_mono_of_epi a

variable [Y.Over (Spec (.of k))]

/-- Blowing up a singular closed point of a rational model with a canonical
line bundle preserves the canonical line bundle by pullback. -/
theorem RationalModel.crepant_point [Infinite k] (h : RationalModel (Y ↘ Spec (.of k)))
    (L : InvertibleSheaf Y) (can : IsCanonical k Y L)
    (y : Y) (cl : IsClosed {y}) (sing : ¬ IsRegularLocalRing (Y.presheaf.stalk y)) :
    let J := (Y.fromSpecResidueField y).ker
    let f := J.blowupToBase
    let _ : J.blowup.Over (Spec (.of k)) := ⟨f ≫ Y ↘ Spec (.of k)⟩
    IsCanonical k J.blowup ((InvertibleSheaf.pullback f).obj L) := by
  intro J f over
  obtain ⟨U, aff, hy, _⟩ := exists_isAffineOpen_mem_and_subset (TopologicalSpace.Opens.mem_top y)
  obtain ⟨N, fp, dual, a, adj, away, _, epi⟩ :=
    h.singular_point_comparison y cl sing ⟨U, aff⟩ hy L.obj can
  obtain ⟨m, next⟩ := h.point y cl
  have := next.integral
  have : Nonempty (f ⁻¹ᵁ f.isoLocus) :=
    (IsModification.witness_isoLocus f).dense_preimage.nonempty.to_subtype
  have : SheafOfModules.isInvertible J.blowup ((pullback f).obj L.obj) := by
    rw [← InvertibleSheaf.pullback_obj_obj]
    exact ((InvertibleSheaf.pullback f).obj L).property
  have iso := iso_of_line_epi a (f ⁻¹ᵁ f.isoLocus)
  change DualizingAt k J.blowup 2 _
  rw [InvertibleSheaf.pullback_obj_obj]
  exact DualizingAt.iso dual (asIso a)

open MonoidalCategory in
/-- The pullback of a line bundle along a map supported over one point is trivial. -/
theorem trivial_over_point (L : InvertibleSheaf Y) (g : X ⟶ Y) (y : Y)
    (hy : ∀ x : X, g x = y) : Nonempty ((pullback g).obj L.obj ≅ 𝟙_ X.Modules) := by
  obtain ⟨U, _, mem, _, ⟨e⟩⟩ := exists_isAffineOpen_mem_trivialization_le L.obj
    (TopologicalSpace.Opens.mem_top y)
  have sub : Set.range g ⊆ Set.range U.ι := by
    rw [U.range_ι]
    rintro _ ⟨x, rfl⟩
    rw [hy x]
    exact mem
  let p := IsOpenImmersion.lift U.ι g sub
  have fac : p ≫ U.ι = g := IsOpenImmersion.lift_fac _ _ _
  rw [← fac]
  exact ⟨((pullbackComp p U.ι).app L.obj).symm ≪≫
    (pullback p).mapIso (((restrictFunctorIsoPullback U.ι).app L.obj).symm ≪≫ e.symm) ≪≫
    pullbackObjUnitIso p⟩

/-- The canonical line on every stage is the pullback from the initial model. -/
theorem RationalModel.crepant_tower [Infinite k] (h : RationalModel (Y ↘ Spec (.of k)))
    (L : InvertibleSheaf Y) (can : IsCanonical k Y L)
    {f : X ⟶ Y} (t : SingularPointTower f) :
    let _ : X.Over (Spec (.of k)) := ⟨f ≫ Y ↘ Spec (.of k)⟩
    IsCanonical k X ((InvertibleSheaf.pullback f).obj L) := by
  induction t with
  | id =>
    rw [Category.id_comp]
    change DualizingAt k Y 2 _
    rw [InvertibleSheaf.pullback_obj_obj]
    exact DualizingAt.iso (R := L.obj) can ((pullbackId Y).app L.obj)
  | @step Z f prev z cl sing ih =>
    let _ : Z.Over (Spec (.of k)) := ⟨f ≫ Y ↘ Spec (.of k)⟩
    let g := (Z.fromSpecResidueField z).ker.blowupToBase
    have model : RationalModel (Z ↘ Spec (.of k)) := (h.tower prev.closed).2
    have c := model.crepant_point ((InvertibleSheaf.pullback f).obj L) ih z cl sing
    rw [Category.assoc]
    let _ : (Z.fromSpecResidueField z).ker.blowup.Over (Spec (.of k)) :=
      ⟨g ≫ Z ↘ Spec (.of k)⟩
    change DualizingAt k _ 2 _
    rw [InvertibleSheaf.pullback_obj_obj]
    change DualizingAt k _ 2 _ at c
    rw [InvertibleSheaf.pullback_obj_obj, InvertibleSheaf.pullback_obj_obj] at c
    exact c.iso ((pullbackComp g f).app L.obj).symm

end Surfaces.Eff
