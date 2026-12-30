/-
Copyright (c) 2026 The Surfaces contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Surfaces contributors
-/
module

public import Surfaces.Eff.PencilLayers
public import Surfaces.Eff.PointGeneration
public import TauCeti.AlgebraicGeometry.Modules.Quasicoherent.GeneratingSections

/-! # Detecting generation by the negative first twist via the finite trace -/

public section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry TauCeti.AlgebraicGeometry
open Scheme.Modules MonoidalCategory
open TauCeti.AlgebraicGeometry.LineBundleClass

namespace Surfaces.Eff

universe u

namespace Pencil

open FiniteDuality

variable {K : Type u} [Field K] {E : Scheme.{u}}

private theorem twist_generators {D W A : E.Modules} (L : InvertibleSheaf E)
    (d : L.obj ⊗ D ≅ unit E) (e : A ≅ L.obj ⊗ W)
    (gen : ∀ {Q : E.Modules} (a : W ⟶ Q), (∀ g : D ⟶ W, g ≫ a = 0) → a = 0) :
    GeneratedBySections A := by
  intro Q a kill
  have zero (b : unit E ⟶ A) : b ≫ a = 0 := by
    apply Q.unitHomEquivTop.injective
    erw [Q.unitHomEquivTop_apply (b ≫ a), Q.unitHomEquivTop_apply (0 : unit E ⟶ Q)]
    have h := kill (A.unitHomEquivTop b)
    erw [A.unitHomEquivTop_apply b] at h
    exact h
  let F := tensorLeft L.obj
  have : (tensorRight L.obj).IsEquivalence := by
    rw [← L.tensorRightDualEquivalence_inverse]
    infer_instance
  have : F.IsEquivalence :=
    Functor.isEquivalence_of_iso (BraidedCategory.tensorLeftIsoTensorRight L.obj).symm
  let q := F.objObjPreimageIso Q
  let u : F.obj W ≅ A := e.symm
  let v : F.obj D ≅ unit E := d
  let b := F.preimage (u.hom ≫ a ≫ q.inv)
  have hb : F.map b = u.hom ≫ a ≫ q.inv := F.map_preimage _
  have z : b = 0 := by
    apply gen
    intro g
    apply F.map_injective
    rw [Functor.map_comp, hb, Functor.map_zero]
    have h := zero (v.inv ≫ F.map g ≫ u.hom)
    apply (cancel_epi v.inv).mp
    simpa only [Category.assoc, comp_zero, zero_comp] using
      congrArg (fun j ↦ j ≫ q.inv) h
  rw [z, Functor.map_zero] at hb
  apply (cancel_epi u.hom).mp
  apply (cancel_mono q.inv).mp
  rw [Category.assoc, ← hb, comp_zero, zero_comp]

private theorem reverse_end (a b : (omega K).obj ⟶ (omega K).obj)
    (h : a ≫ b = 𝟙 _) : b ≫ a = 𝟙 _ := by
  have := finiteDimensional_cohomology_of_isCurveOver K (omega K).obj 1
  let F := fun g : (omega K).obj ⟶ (omega K).obj ↦
    cohomologyMapBaseLinear K (projectiveLine K) g 1
  have left : Function.LeftInverse (F b) (F a) := by
    intro x
    have eq := congrArg F h
    simp only [F, cohomologyMapBaseLinear_comp, cohomologyMapBaseLinear_id] at eq
    exact DFunLike.congr_fun eq x
  have sur := LinearMap.surjective_of_injective (f := F a) left.injective
  obtain ⟨tr, ht⟩ := line_dualizing K
  apply (ht _ inferInstance).1
  ext x
  obtain ⟨y, rfl⟩ := sur x
  simp only [LinearMap.comp_apply, cohomologyMapBaseLinear_comp, cohomologyMapBaseLinear_id]
  exact congrArg tr (congrArg (F a) (left y))

private theorem negative_hom (a : (line K (-1)).obj ⟶ (omega K).obj) : a = 0 := by
  have : Subsingleton (Cohomology (line K (-1)).obj 1) :=
    (Pi.basisFun K (Fin 2)).subsingleton_cohomology_twistingSheaf_of_neg_card_lt
      (m := -1) (by simp) one_pos
  obtain ⟨tr, ht⟩ := line_dualizing K
  apply (ht _ inferInstance).1
  ext x
  rw [Subsingleton.elim x 0, map_zero, map_zero]

private theorem affine_detect {X : Scheme.{u}} (f : E ⟶ X) [IsAffineHom f]
    {W Q : E.Modules} [W.IsQuasicoherent] (a : W ⟶ Q)
    (ha : (pushforward f).map a = 0) : a = 0 := by
  let adj := pullbackPushforwardAdjunction f
  have : Epi (adj.counit.app W) := by
    apply Hom.epi_of_forall_surjective_app (M := W) _
      (fun U : X.affineOpens ↦ U.property.preimage f)
    · rw [← Scheme.Hom.preimage_iSup, iSup_affineOpens_eq_top, Scheme.Hom.preimage_top]
    intro U x
    refine ⟨(adj.unit.app ((pushforward f).obj W)).app U.val x, ?_⟩
    exact ConcreteCategory.congr_hom
      (congrArg (fun g ↦ Hom.app g U.val) (adj.right_triangle_components W)) x
  apply (cancel_epi (adj.counit.app W)).mp
  have e := adj.counit.naturality a
  simp only [Functor.comp_map, Functor.id_map, adj, ha, Functor.map_zero, zero_comp] at e
  rw [comp_zero]
  exact e.symm

private theorem trace_test {M Q : (projectiveLine K).Modules} {I : Type u}
    (e : M ≅ (omega K).obj ⊞ (∐ fun _ : I ↦ (line K (-1)).obj))
    (t : M ⟶ (omega K).obj) (a : M ⟶ Q)
    (kill : ∀ g : (line K (-1)).obj ⟶ M, g ≫ a = 0)
    (c : (omega K).obj ⟶ M) (ct : c ≫ t = 𝟙 _) (ca : c ≫ a = 0) : a = 0 := by
  let p := e.hom ≫ biprod.fst
  let i := biprod.inl ≫ e.inv
  let j := biprod.inr ≫ e.inv
  have factor {Z : (projectiveLine K).Modules} (b : M ⟶ Z)
      (h : ∀ g : (line K (-1)).obj ⟶ M, g ≫ b = 0) : p ≫ i ≫ b = b := by
    have z : j ≫ b = 0 := by
      apply Sigma.hom_ext
      intro n
      rw [← Category.assoc, h, comp_zero]
    apply (cancel_epi e.inv).mp
    unfold j at z
    rw [Category.assoc] at z
    apply biprod.hom_ext' <;> simp [p, i, z]
  have ht := factor t (fun g ↦ negative_hom (g ≫ t))
  have ha := factor a kill
  have rev := reverse_end (c ≫ p) (i ≫ t) (by rw [Category.assoc, ht, ct])
  have z : i ≫ a = 0 := by
    rw [← Category.id_comp (i ≫ a), ← rev, Category.assoc]
    simp only [Category.assoc, ha, ca, comp_zero]
  rw [← ha, z, comp_zero]

variable [E.Over (Spec (.of K))] (f : E ⟶ projectiveLine K)
    [f.IsOver (Spec (.of K))] [IsFinite f] {W : E.Modules} [W.IsFinitePresentation]
    {I : Type u} [Finite I] [Nonempty I]

omit [E.Over (Spec (.of K))] [f.IsOver (Spec (.of K))] [IsFinite f] in
private theorem retract_negative (s : (ShortComplex.cokernelSequence (unitMap f)).Splitting)
    (e : quotient f ≅ ∐ (fun _ : I ↦ (twistOne K).dual.obj)) :
    ∃ (i : (line K (-1)).obj ⟶ algebraSheaf f) (p : algebraSheaf f ⟶ (line K (-1)).obj),
      i ≫ p = 𝟙 _ := by
  let S := ShortComplex.cokernelSequence (unitMap f)
  let F := fun _ : I ↦ (twistOne K).dual.obj
  let n := Classical.arbitrary I
  obtain ⟨d⟩ := mk_eq_mk_iff.mp (show mk (line K (-1)) = mk (twistOne K).dual by
    rw [line_class, zpow_neg_one, inv_mk])
  let r : (∐ F) ⟶ (twistOne K).dual.obj := Sigma.desc (fun _ ↦ 𝟙 _)
  let a : quotient f ⟶ algebraSheaf f := s.s
  let b : algebraSheaf f ⟶ quotient f := S.g
  refine ⟨d.hom ≫ Sigma.ι F n ≫ e.inv ≫ a, b ≫ e.hom ≫ r ≫ d.inv, ?_⟩
  have eq : a ≫ b = 𝟙 _ := s.s_g
  have hr : Sigma.ι F n ≫ r = 𝟙 _ := Sigma.ι_comp_desc _ _
  rw [Category.assoc, Category.assoc, Category.assoc, reassoc_of% eq,
    Iso.inv_hom_id_assoc, reassoc_of% hr, Iso.hom_inv_id]

omit [W.IsFinitePresentation] [E.Over (Spec (.of K))] [f.IsOver (Spec (.of K))] in
/-- One negative summand makes the trace split through a map from the pulled-back
negative first twist. This accounts for the missing unit coordinate. -/
private theorem trace_lift (t : (pushforward f).obj W ⟶ (omega K).obj)
    (rep : Represents f t)
    (s : (ShortComplex.cokernelSequence (unitMap f)).Splitting)
    (e : quotient f ≅ ∐ (fun _ : I ↦ (twistOne K).dual.obj)) :
    let A := (Scheme.Modules.pullback f).obj (line K (-1)).obj
    ∃ (g : A ⟶ W) (r : (omega K).obj ⟶ (pushforward f).obj A),
      r ≫ (pushforward f).map g ≫ t = 𝟙 _ := by
  intro A
  let D := line K (-1)
  obtain ⟨i, p, ip⟩ := retract_negative f s e
  obtain ⟨a⟩ := mk_eq_mk_iff.mp (show mk (D.tensorProduct D) = mk (line K (-2)) by
    rw [mk_tensorProduct, line_class K (-1), line_class K (-2), ← zpow_add]
    rfl)
  let d : D.obj ⊗ D.obj ≅ (omega K).obj := (D.tensorProductObjIso D).symm ≪≫ a
  let b := asIso (projection f D.obj)
  let q := b.inv ≫ (p ▷ D.obj) ≫ d.hom
  obtain ⟨g, hg⟩ := (rep A).2 q
  refine ⟨g, d.inv ≫ (i ▷ D.obj) ≫ b.hom, ?_⟩
  change (pushforward f).map g ≫ t = q at hg
  rw [hg]
  unfold q
  simp only [Category.assoc, Iso.hom_inv_id_assoc, ← comp_whiskerRight_assoc, ip,
    id_whiskerRight, Category.id_comp, Iso.inv_hom_id]

/-- All maps from the pulled-back negative first twist jointly generate the dualizing sheaf. -/
theorem negative_generators (hw : DualizingAt K E 1 W)
    (s : (ShortComplex.cokernelSequence (unitMap f)).Splitting)
    (e : quotient f ≅ ∐ (fun _ : I ↦ (twistOne K).dual.obj))
    {Q : E.Modules} (a : W ⟶ Q)
    (kill : ∀ g : (Scheme.Modules.pullback f).obj (line K (-1)).obj ⟶ W, g ≫ a = 0) :
    a = 0 := by
  obtain ⟨t, rep, iso⟩ := duality f hw
  obtain ⟨d⟩ := dual_summands f s e (asIso (comparison f t))
  obtain ⟨g, r, hr⟩ := trace_lift f t rep s e
  apply affine_detect f
  refine trace_test d t _ ?_ (r ≫ (pushforward f).map g) (by rw [Category.assoc, hr]) ?_
  · intro b
    obtain ⟨v, rfl⟩ := ((pullbackPushforwardAdjunction f).homEquiv _ W).surjective b
    rw [Adjunction.homEquiv_unit, Category.assoc, ← Functor.map_comp, kill, Functor.map_zero,
      comp_zero]
  · rw [Category.assoc, ← Functor.map_comp, kill, Functor.map_zero, comp_zero]

/-- The first adjoint twist is generated when there is at least one complementary summand. -/
theorem adjoint_generated (hw : DualizingAt K E 1 W)
    (s : (ShortComplex.cokernelSequence (unitMap f)).Splitting)
    (e : quotient f ≅ ∐ (fun _ : I ↦ (twistOne K).dual.obj))
    (L : InvertibleSheaf E) (l : L.obj ≅ (Scheme.Modules.pullback f).obj (twistOne K).obj)
    {A : E.Modules} (r : A ≅ L.obj ⊗ W) : GeneratedBySections A := by
  let D := (InvertibleSheaf.pullback f).obj (line K (-1))
  have le : mk L = mk ((InvertibleSheaf.pullback f).obj (twistOne K)) :=
    mk_eq_mk_iff.mpr ⟨l⟩
  obtain ⟨v⟩ := mk_eq_one_iff.mp (show mk (L.tensorProduct D) = 1 by
    unfold D
    rw [mk_tensorProduct, le, ← pullback_mk, ← pullback_mk, line_class K (-1),
      zpow_neg_one, pullback_inv, mul_inv_cancel])
  exact twist_generators L ((L.tensorProductObjIso D).symm ≪≫ v) r
    (fun a ↦ negative_generators f hw s e a)

end Pencil

end Surfaces.Eff
