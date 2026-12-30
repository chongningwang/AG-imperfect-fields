/-
Copyright (c) 2026 The Surfaces contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Surfaces contributors
-/
module

public import Surfaces.Eff.DoublePoint
import TauCeti.RingTheory.Length
import TauCeti.AlgebraicGeometry.Cohomology.Biproduct

/-! # The second layer at a rational double point -/

public section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry TauCeti.AlgebraicGeometry
open Scheme.Modules MonoidalCategory projectiveLine Surfaces.Red
open TauCeti.AlgebraicGeometry.LineBundleClass

namespace Surfaces.Eff

universe u

namespace Pencil

variable {K : Type u} [Field K] {E : Scheme.{u}} [E.Over (Spec (.of K))]
    (f : E ⟶ projectiveLine K) [IsFinite f] [f.IsOver (Spec (.of K))]

/-- The split pencil algebra twisted by two has summands O(2) and O(1). -/
theorem square_sections (s : (ShortComplex.cokernelSequence (unitMap f)).Splitting)
    (q : quotient f ≅ (twistOne K).dual.obj)
    (M : E.Modules) [M.IsQuasicoherent]
    (e : M ≅ (Scheme.Modules.pullback f).obj (line K 2).obj) :
    Module.finrank K (Cohomology M 0) = 5 := by
  let X := projectiveLine K
  let L := line K 2
  let T := tensorLeft L.obj
  let B := (pushforward f).obj (unit E)
  have : MonoidalPreadditive X.Modules := TauCeti.SheafOfModules.monoidalPreadditive X.sheaf
  let p : T.obj B ≅ (pushforward f).obj M :=
    (β_ _ _) ≪≫ asIso (FiniteDuality.projection f L.obj) ≪≫ (pushforward f).mapIso e.symm
  obtain ⟨d⟩ := mk_eq_mk_iff.mp (show mk (L.tensorProduct (twistOne K).dual) =
      mk (line K 1) by
    unfold L
    rw [mk_tensorProduct, ← inv_mk, line_class K 2, line_class K 1]
    group)
  let a : T.obj (quotient f) ≅ (line K 1).obj :=
    T.mapIso q ≪≫ (L.tensorProductObjIso (twistOne K).dual).symm ≪≫ d
  let b : (pushforward f).obj M ≅ (line K 2).obj ⊞ (line K 1).obj :=
    p.symm ≪≫ (s.map T).isoBinaryBiproduct ≪≫ biprod.mapIso (ρ_ L.obj) a
  rw [← (f.cohomologyPushforwardBaseLinearEquivOfIsAffineHom K M 0).finrank_eq,
    (cohomologyBaseLinearEquivOfIso K b 0).finrank_eq, finrank_cohomology_biprod]
  simp only [line, finrank_cohomology_zero_twistingSheaf]
  norm_num

end Pencil

private theorem length_sections {A : Type u} [CommRing A] (I : Ideal A) [I.IsMaximal]
    {X : Scheme.{u}} [X.Over (Spec (.of (A ⧸ I)))] (φ : A →+* Γ(X, ⊤))
    (fac : ∀ a, baseRingToGlobalSections (A ⧸ I) X (Ideal.Quotient.mk I a) = φ a)
    (P : X.Modules)
    (e : let _ : Module A Γ(P, ⊤) := Module.compHom _ φ
         Nonempty (PowerLayer I 2 ≃ₗ[A] Γ(P, ⊤)))
    (five : Module.finrank (A ⧸ I) (Cohomology P 0) = 5) :
    Module.length A (PowerLayer I 2) = 5 := by
  let _ := Ideal.Quotient.field I
  let _ : Module A Γ(P, ⊤) := Module.compHom _ φ
  obtain ⟨g⟩ := e
  let t : PowerLayer I 2 →ₛₗ[Ideal.Quotient.mk I] Γ(P, ⊤) :=
    { g.toLinearMap.toAddMonoidHom with
      map_smul' := by
        intro a x
        change g (a • x) = Ideal.Quotient.mk I a • g x
        rw [g.map_smul, base_smul_globalSections_eq_baseRingToStructurePresheaf_smul,
          Scheme.baseRingToStructurePresheaf_app, CommRingCat.comp_apply]
        change φ a • g x = X.presheaf.map _ (baseRingToGlobalSections (A ⧸ I) X
          (Ideal.Quotient.mk I a)) • g x
        rw [fac]
        simp }
  have : RingHomSurjective (Ideal.Quotient.mk I) := ⟨Ideal.Quotient.mk_surjective⟩
  rw [(cohomologyZeroBaseLinearEquiv (A ⧸ I) X P).finrank_eq] at five
  have : Module.Finite (A ⧸ I) Γ(P, ⊤) := Module.finite_of_finrank_pos (by omega)
  rw [t.length_eq_of_bijective g.bijective, Module.length_eq_finrank, five]
  norm_num

variable {k : Type u} [Field k] [Infinite k] {Y : Scheme.{u}} [Y.Over (Spec (.of k))]

/-- The quadratic layer of the point ideal has length five, even for a
nonreduced exceptional curve. -/
theorem RationalModel.square_length (h : RationalModel (Y ↘ Spec (.of k)))
    (M : InvertibleSheaf Y) (can : IsCanonical k Y M)
    (y : Y) (sing : ¬ IsRegularLocalRing (Y.presheaf.stalk y))
    (U : Y.affineOpens) (hy : y ∈ U.val) :
    Module.length Γ(Y, U.val) (PowerLayer ((Y.fromSpecResidueField y).ker.ideal U) 2) = 5 := by
  let cl := h.singular_closed y sing
  let J := (Y.fromSpecResidueField y).ker
  let f := J.blowupToBase
  let V := f ⁻¹ᵁ U.val
  let I := J.comap f
  let B := I.comap V.ι
  let d := J.isEffectiveCartier_comap_blowupToBase
  let b := d.comap V.ι
  let i := B.subschemeι ≫ V.ι
  let _ := point_maximal y cl U hy
  let _ := Ideal.Quotient.field (J.ideal U)
  let K := Γ(Y, U.val) ⧸ J.ideal U
  obtain ⟨es, p, fac, po, fin, dom, ⟨e⟩, ⟨s⟩, _, ⟨q⟩⟩ := h.double_pencil_with_map M can y sing U hy
  let a : ((InvertibleSheaf.pullback B.subschemeι).obj b.toInvertibleSheaf).obj ≅
      (Scheme.Modules.pullback p).obj (Pencil.twistOne K).obj := by
    refine Iso.trans ?_ e
    rw [InvertibleSheaf.pullback_obj_obj, InvertibleSheaf.pullback_obj_obj,
      d.toInvertibleSheaf_obj, b.toInvertibleSheaf_obj]
    exact (Scheme.Modules.pullback B.subschemeι).mapIso
      (asIso (I.pullbackSheafHom V.ι)).symm ≪≫ (pullbackComp B.subschemeι V.ι).app I.sheaf
  obtain ⟨t⟩ := Pencil.pullback_power p B b B.subschemeι a 2
  let P := (Scheme.Modules.pullback B.subschemeι).obj (B ^ 2).sheaf
  apply length_sections (J.ideal U) ((topRestriction B.subschemeι).hom.comp (chartMap f U).hom)
    fac P (h.point_sections y cl U 2)
  exact Pencil.square_sections p s q P t

end Surfaces.Eff
