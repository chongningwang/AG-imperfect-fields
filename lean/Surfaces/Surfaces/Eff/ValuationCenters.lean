/-
Copyright (c) 2026 The Surfaces contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Surfaces contributors
-/
module

public import Surfaces.Eff.ResidualTower
public import Surfaces.Eff.LocalElimination

/-! # Centers of divisorial valuations on singular point towers -/

public section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry Scheme

namespace Surfaces.Eff

universe u

variable {X Y Z : Scheme.{u}} [IsIntegral X] [IsIntegral Y] [IsIntegral Z]

omit [IsIntegral X] [IsIntegral Y] in
private theorem lift_on_iso (f : X ⟶ Y) {W : Scheme.{u}} (q : W ⟶ Y)
    (h : Set.range q ⊆ (f.isoLocus : Set Y)) :
    ∃! a : W ⟶ X, a ≫ f = q := by
  let U := f.isoLocus
  let V := f ⁻¹ᵁ U
  have h' : Set.range q ⊆ Set.range U.ι := by rw [U.range_ι]; exact h
  let s := IsOpenImmersion.lift U.ι q h'
  have hs : s ≫ U.ι = q := IsOpenImmersion.lift_fac _ _ _
  refine ⟨s ≫ inv (f ∣_ U) ≫ V.ι, ?_, ?_⟩
  · dsimp only
    rw [Category.assoc, Category.assoc, ← morphismRestrict_ι, IsIso.inv_hom_id_assoc, hs]
  · intro a ha
    have sub : Set.range a ⊆ Set.range V.ι := by
      rw [V.range_ι]
      rintro _ ⟨w, rfl⟩
      exact h ⟨w, by rw [← ha]; rfl⟩
    let t := IsOpenImmersion.lift V.ι a sub
    have ht : t ≫ V.ι = a := IsOpenImmersion.lift_fac _ _ _
    have eq : t ≫ (f ∣_ U) = s := by
      rw [← cancel_mono U.ι, Category.assoc, morphismRestrict_ι, ← Category.assoc, ht, ha, hs]
    rw [← eq, Category.assoc, IsIso.hom_inv_id_assoc, ht]

omit [IsIntegral X] [IsIntegral Y] in
private theorem unique_square (f : X ⟶ Y) [IsProper f] (sq : ValuativeCommSq f)
    (h : ∀ a, a ≫ f = sq.i₁ ≫ f → a = sq.i₁) :
    ∃! l, l ≫ f = sq.i₂ := by
  obtain ⟨l⟩ := ((UniversallyClosed.eq_valuativeCriterion.le _ _ f inferInstance).1
    sq).exists_lift
  refine ⟨l.l, l.fac_right, fun m hm ↦ ?_⟩
  let i := Spec.map (CommRingCat.ofHom (algebraMap sq.R sq.K))
  have : IsDominant i := by
    constructor
    change DenseRange (PrimeSpectrum.comap (algebraMap sq.R sq.K))
    rw [PrimeSpectrum.denseRange_comap_iff_ker_le_nilRadical,
      (RingHom.injective_iff_ker_eq_bot _).mp (IsFractionRing.injective sq.R sq.K)]
    exact bot_le
  apply ext_of_isDominant_of_isSeparated f (hm.trans l.fac_right.symm) i
  exact (h _ (by rw [Category.assoc, hm, sq.commSq.w])).trans l.fac_left.symm

omit [IsIntegral X] in
/-- A divisorial valuation has a unique center map on any modification. -/
theorem valuation_center (f : X ⟶ Y) [IsModification f] (g : Z ⟶ Y) [IsDominant g]
    (z : Z) [IsDiscreteValuationRing (Z.presheaf.stalk z)] :
    ∃! l : Spec (Z.presheaf.stalk z) ⟶ X, l ≫ f = Z.fromSpecStalk z ≫ g := by
  let q := Z.fromSpecStalk (genericPoint Z) ≫ g
  have sub : Set.range q ⊆ (f.isoLocus : Set Y) := by
    have : Nonempty f.isoLocus := (IsModification.dense_isoLocus f).nonempty.to_subtype
    rintro _ ⟨w, rfl⟩
    rw [Subsingleton.elim w (genericPoint _), q.genericPoint_eq_of_isDominant]
    exact Scheme.genericPoint_mem _
  obtain ⟨a, ha, uniq⟩ := lift_on_iso f q sub
  let i : Spec Z.functionField ⟶ Spec (Z.presheaf.stalk z) :=
    Spec.map (Z.presheaf.stalkSpecializes (genericPoint_specializes z))
  have hi : i ≫ Z.fromSpecStalk z ≫ g = q :=
    SpecMap_stalkSpecializes_fromSpecStalk_assoc _ _
  let sq : ValuativeCommSq f := {
    R := Z.presheaf.stalk z
    K := Z.functionField
    valuationRing := inferInstance
    i₁ := a
    i₂ := Z.fromSpecStalk z ≫ g
    commSq := ⟨ha.trans hi.symm⟩ }
  apply unique_square f sq
  intro m hm
  apply uniq
  exact hm.trans ha

open Scheme.IdealSheafData

omit [IsIntegral X] in
private theorem test_nonzero (I : Y.IdealSheafData) (nz : I ≠ ⊥)
    (g : Z ⟶ Y) [IsDominant g] (z : Z) (x : Spec (Z.presheaf.stalk z)) :
    ((I.comap (Z.fromSpecStalk z ≫ g)).stalkIdeal x) ≠ ⊥ := by
  let T := Spec (Z.presheaf.stalk z)
  let p := Z.fromSpecStalk z ≫ g
  have : IsDominant (Z.fromSpecStalk z) := by
    let i := Spec.map (Z.presheaf.stalkSpecializes (genericPoint_specializes z))
    have : IsDominant (i ≫ Z.fromSpecStalk z) := by
      rw [show i ≫ _ = _ from SpecMap_stalkSpecializes_fromSpecStalk
        (genericPoint_specializes z)]
      infer_instance
    exact IsDominant.of_comp i _
  let J := I.comap p
  intro zero
  have bot : J.stalkIdeal (genericPoint T) = ⊥ := by
    let U : T.affineOpens := ⟨⊤, isAffineOpen_top _⟩
    have eq := T.presheaf.germ_stalkSpecializes (show x ∈ U.val from trivial)
      (genericPoint_specializes x)
    change J.stalkIdeal x = ⊥ at zero
    rw [stalkIdeal_eq_map J U x trivial] at zero
    rw [stalkIdeal_eq_map J U _ trivial, ← eq, CommRingCat.hom_comp, ← Ideal.map_map,
      zero, Ideal.map_bot]
  have mem := (mem_support_iff_stalkIdeal_ne_top J (genericPoint T)).mpr
    (bot.trans_ne bot_ne_top)
  unfold J at mem
  rw [support_comap] at mem
  change p (genericPoint T) ∈ I.support at mem
  rw [p.genericPoint_eq_of_isDominant] at mem
  exact avoids_center I nz mem

omit [IsIntegral Y] in
/-- On a rational surface, finitely many divisorial valuations can simultaneously
be made to have principal pullback stalks whenever their centers are closed and
singular. Only singular closed points are blown up. -/
theorem RationalModel.principal_at_valuations {k : Type u} [Field k]
    {base : Y ⟶ Spec (.of k)} (h : RationalModel base)
    (I : Y.IdealSheafData) (nz : I ≠ ⊥)
    [IsNoetherian Z] [IsNormalScheme Z] (g : Z ⟶ Y) [IsDominant g]
    {ι : Type*} [Finite ι] (z : ι → CodimensionOnePoint Z) :
    ∃ (X : Scheme.{u}) (f : X ⟶ Y), SingularPointTower f ∧
      ∀ i (l : Spec (Z.presheaf.stalk (z i : Z)) ⟶ X),
        l ≫ f = Z.fromSpecStalk (z i : Z) ≫ g →
        let y := l (IsLocalRing.closedPoint (Z.presheaf.stalk (z i : Z)))
        IsClosed {y} → ¬ IsRegularLocalRing (X.presheaf.stalk y) →
          ((I.comap f).stalkIdeal y).IsPrincipal := by
  have := h.integral
  let T := fun i ↦ Spec (Z.presheaf.stalk (z i : Z))
  let x : ∀ i, T i := fun i ↦ IsLocalRing.closedPoint _
  let p := fun i ↦ Z.fromSpecStalk (z i : Z) ≫ g
  have noeth (i : ι) : IsNoetherianRing ((T i).presheaf.stalk (x i)) := by
    unfold T
    infer_instance
  refine principal_at_test_centers T x p I
    (fun i ↦ test_nonzero I nz g (z i : Z) (x i)) ?_
  intro X f t i
  have := (h.tower t.closed).1
  have := IsNormalScheme.isDiscreteValuationRing_stalk _ (z i).property
  exact valuation_center f g (z i : Z)

omit [IsIntegral Y] in
/-- Choose a normal principalizing modification and clear all its exceptional
divisorial centers on a single tower of singular point blowups. -/
theorem RationalModel.principal_at_exceptional_centers {k : Type u} [Field k]
    {base : Y ⟶ Spec (.of k)} (h : RationalModel base)
    (I : Y.IdealSheafData) (nz : I ≠ ⊥) :
    ∃ (Z : Scheme.{u}) (_ : IsIntegral Z) (_ : IsNormalScheme Z) (g : Z ⟶ Y),
      IsModification g ∧ (I.comap g).IsEffectiveCartier ∧
      ∃ (X : Scheme.{u}) (f : X ⟶ Y), SingularPointTower f ∧
        ∀ z : CodimensionOnePoint Z, g (z : Z) ∉ g.isoLocus →
          ∀ l : Spec (Z.presheaf.stalk (z : Z)) ⟶ X,
            l ≫ f = Z.fromSpecStalk (z : Z) ≫ g →
            let y := l (IsLocalRing.closedPoint (Z.presheaf.stalk (z : Z)))
            IsClosed {y} → ¬ IsRegularLocalRing (X.presheaf.stalk y) →
              ((I.comap f).stalkIdeal y).IsPrincipal := by
  have := h.integral
  have := h.proper
  obtain ⟨Z, int, norm, g, modif, _, cart⟩ :=
    simultaneous_cartier base (fun _ : Unit ↦ I) (fun _ ↦ nz) {()}
  have := isNoetherian_of_finiteType (g ≫ base)
  let U := g ⁻¹ᵁ g.isoLocus
  have : Nonempty U := (IsModification.witness_isoLocus g).dense_preimage.nonempty.to_subtype
  let S := {z : CodimensionOnePoint Z | (z : Z) ∉ U}
  have : Finite S := (CodimensionOnePoint.finite_setOfPred_notMem U).to_subtype
  obtain ⟨X, f, t, pr⟩ := h.principal_at_valuations I nz g (fun z : S ↦ z.val)
  exact ⟨Z, int, norm, g, modif, cart () (by simp), X, f, t, fun z hz ↦ pr ⟨z, hz⟩⟩

end Surfaces.Eff
