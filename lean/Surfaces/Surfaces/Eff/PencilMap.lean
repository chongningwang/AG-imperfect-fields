/-
Copyright (c) 2026 The Surfaces contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Surfaces contributors
-/
module

public import Surfaces.Eff.ExceptionalPencil
public import Surfaces.Eff.PencilQuotient

/-! # The exceptional pencil and the cohomology of its quotient -/

public section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry Scheme.Modules Surfaces.Red
open TauCeti.SymmetricAlgebra

namespace Surfaces.Eff

universe u

namespace Pencil

variable (K : Type u) [Field K] {E : Scheme.{u}} [E.Over (Spec (.of K))]

abbrev Index := ULift.{u} (Fin 2)

@[expose] noncomputable def lineIso : Coordinates.space K Index.{u} ≅ projectiveLine K :=
  Proj.symmetricAlgebraMapIso K
    (LinearEquiv.funCongrLeft K K (Equiv.ulift : Index.{u} ≃ Fin 2))

@[expose] noncomputable def chart (j : Fin 2) : (projectiveLine K).Opens :=
  (lineIso K).inv ⁻¹ᵁ Proj.basicOpen (Coordinates.grading K Index.{u}) (Coordinates.coord K ⟨j⟩)

/-- On each chart retain the actual scalar ratios and the map they induce. -/
@[expose] def Presents (L : InvertibleSheaf E) (a b : Γ(L.obj, ⊤))
    (f : E ⟶ projectiveLine K) : Prop :=
  let s : Index.{u} → Γ(L.obj, ⊤) := fun i ↦ ![a,b] i.down
  let U := fun i ↦ L.obj.nonvanishingLocus (s i)
  ∃ R : Coordinates.Ratios U,
    (∀ i j, R.r i j • L.obj.presheaf.map (U i).leTop.op (s i) =
      L.obj.presheaf.map (U i).leTop.op (s j)) ∧
    ∀ i, ∃ (F : SymmetricAlgebra K (Index.{u} → K) →+* Γ(U i, ⊤))
      (hF : (HomogeneousIdeal.irrelevant (Coordinates.grading K Index.{u})).toIdeal.map F = ⊤),
      (∀ j, F (Coordinates.coord K j) = (U i).topIso.inv (R.r i j)) ∧
      (U i).ι ≫ f = Proj.fromOfGlobalSections (Coordinates.grading K Index.{u}) F hF ≫
        (lineIso K).hom

theorem finite_map_with_ratios [IsProper (E ↘ Spec (.of K))] (L : InvertibleSheaf E)
    (a b : Γ(L.obj, ⊤)) (cov : L.obj.nonvanishingLocus a ⊔ L.obj.nonvanishingLocus b = ⊤)
    (ha : IsAffineOpen (L.obj.nonvanishingLocus a))
    (hb : IsAffineOpen (L.obj.nonvanishingLocus b)) :
    ∃ f : E ⟶ projectiveLine K, f.IsOver (Spec (.of K)) ∧ IsFinite f ∧
      f ⁻¹ᵁ chart K 0 = L.obj.nonvanishingLocus a ∧
      f ⁻¹ᵁ chart K 1 = L.obj.nonvanishingLocus b ∧ Presents K L a b f := by
  let s : Index.{u} → Γ(L.obj, ⊤) := fun i ↦ ![a,b] i.down
  let U := fun i ↦ L.obj.nonvanishingLocus (s i)
  have cover : iSup U = ⊤ := top_unique (cov.ge.trans
    (sup_le (le_iSup U ⟨0⟩) (le_iSup U ⟨1⟩)))
  have aff (i : Index.{u}) : IsAffineOpen (U i) := by
    obtain ⟨i⟩ := i
    fin_cases i
    · exact ha
    · exact hb
  obtain ⟨R, hr⟩ := Coordinates.ratios_spec L s
  obtain ⟨p, over, pre, res⟩ := R.charts_spec (k := K) cover
  have : IsAffineHom p := by
    apply isAffineHom_of_forall_exists_isAffineOpen
    intro y
    have c := iSup_basicOpen_ι_eq_top K (Index.{u} → K) (Pi.basisFun K Index.{u})
      (Pi.basisFun K Index.{u}).span_eq
    obtain ⟨i, hi⟩ := TopologicalSpace.Opens.mem_iSup.mp (c.ge (show y ∈ ⊤ from trivial))
    exact ⟨_, hi, Proj.isAffineOpen_basicOpen _ _
      (ι_mem_homogeneousSubmodule K (Index.{u} → K) _) one_pos, (pre i).symm ▸ aff i⟩
  let q := lineIso K
  have eq : q.hom ≫ projectiveLine K ↘ Spec (.of K) =
      Coordinates.space K Index.{u} ↘ Spec (.of K) :=
    Proj.symmetricAlgebraMapIso_hom_projToSpec K
      (LinearEquiv.funCongrLeft K K (Equiv.ulift : Index.{u} ≃ Fin 2))
  have comp : (p ≫ q.hom) ≫ projectiveLine K ↘ Spec (.of K) = E ↘ Spec (.of K) := by
    rw [Category.assoc, eq, HomIsOver.comp_over]
  have : IsProper ((p ≫ q.hom) ≫ projectiveLine K ↘ Spec (.of K)) := by
    rw [comp]
    infer_instance
  have loc (j : Fin 2) : (p ≫ q.hom) ⁻¹ᵁ chart K j = U ⟨j⟩ := by
    unfold chart
    rw [← Scheme.Hom.comp_preimage, Category.assoc, show q = lineIso K from rfl,
      Iso.hom_inv_id, Category.comp_id]
    exact pre _
  refine ⟨p ≫ q.hom, ⟨comp⟩, IsFinite.iff_isProper_and_isAffineHom.mpr
    ⟨IsProper.of_comp _ (projectiveLine K ↘ Spec (.of K)), inferInstance⟩, loc 0, loc 1, R, hr, ?_⟩
  intro i
  obtain ⟨F, hF, vals, eq⟩ := res i
  exact ⟨F, hF, vals, (Category.assoc _ _ _).symm.trans (congrArg (· ≫ q.hom) eq)⟩

theorem finite_map [IsProper (E ↘ Spec (.of K))] (L : InvertibleSheaf E)
    (a b : Γ(L.obj, ⊤)) (cov : L.obj.nonvanishingLocus a ⊔ L.obj.nonvanishingLocus b = ⊤)
    (ha : IsAffineOpen (L.obj.nonvanishingLocus a))
    (hb : IsAffineOpen (L.obj.nonvanishingLocus b)) :
    ∃ f : E ⟶ projectiveLine K, f.IsOver (Spec (.of K)) ∧ IsFinite f ∧
      f ⁻¹ᵁ chart K 0 = L.obj.nonvanishingLocus a ∧
      f ⁻¹ᵁ chart K 1 = L.obj.nonvanishingLocus b := by
  obtain ⟨f, over, fin, ea, eb, _⟩ := finite_map_with_ratios K L a b cov ha hb
  exact ⟨f, over, fin, ea, eb⟩

end Pencil

theorem RationalModel.exceptional_pencil {k : Type u} [Field k] [Infinite k]
    {Y : Scheme.{u}} [Y.Over (Spec (.of k))] (h : RationalModel (Y ↘ Spec (.of k)))
    (y : Y) (cl : IsClosed {y}) (U : Y.affineOpens) (hy : y ∈ U.val) :
    let J := (Y.fromSpecResidueField y).ker
    let f := J.blowupToBase
    let V := f ⁻¹ᵁ U.val
    let B := (J.comap f).comap V.ι
    let E := B.subscheme
    let i := B.subschemeι ≫ V.ι
    let L := (InvertibleSheaf.pullback i).obj
      J.isEffectiveCartier_comap_blowupToBase.toInvertibleSheaf
    let _ := point_maximal y cl U hy
    let _ := Ideal.Quotient.field (J.ideal U)
    let K := Γ(Y, U.val) ⧸ J.ideal U
    ∃ (_ : E.Over (Spec (.of K))) (p : E ⟶ projectiveLine K),
      p.IsOver (Spec (.of K)) ∧ IsFinite p ∧ IsDominant p ∧
      (∃ a b : Γ(L.obj, ⊤), p ⁻¹ᵁ Pencil.chart K 0 = L.obj.nonvanishingLocus a ∧
        p ⁻¹ᵁ Pencil.chart K 1 = L.obj.nonvanishingLocus b) ∧
      Subsingleton (Cohomology (Pencil.quotient p) 0) ∧
      Subsingleton (Cohomology (Pencil.quotient p) 1) := by
  intro J f V B E i L mx fieldI K
  obtain ⟨es, proper, dim, _, con, _, van, _⟩ := h.exceptional_duality y cl U hy
  obtain ⟨a, b, cov, ha, hb⟩ := h.exceptional_pencil_cover y cl U hy
  obtain ⟨p, over, fin, ea, eb⟩ := Pencil.finite_map K L a b cov ha hb
  exact ⟨es, p, over, fin, Pencil.dominant p dim, ⟨a, b, ea, eb⟩,
    Pencil.quotient_acyclic p dim con.surjective van⟩

end Surfaces.Eff
