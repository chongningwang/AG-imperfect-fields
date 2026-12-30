/-
Copyright (c) 2026 The Curves contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Ramification contributors
-/
module

public import Curves.FiberMultiplicity
public import Curves.StageBound

/-! # Inseparability multiplicity in the length of a branch -/

@[expose] public section
noncomputable section

open CategoryTheory Limits AlgebraicGeometry TauCeti.AlgebraicGeometry MonoidalCategory
open AlgebraicGeometry.Scheme.Modules

universe u

namespace Curves.Modification

open Module

open IsLocalRing ConstantExtension

theorem quotient_length_pushout_eq {A B R S : CommRingCat} [IsLocalRing A] [IsLocalRing R]
    (f : A ⟶ B) (r : A ⟶ R) (i : B ⟶ S) (g : R ⟶ S) [IsLocalHom r.hom]
    (hf : r.hom.Flat) (sq : IsPushout f r i g) :
    let _ := f.hom.toAlgebra
    let _ := g.hom.toAlgebra
    Module.length A (B ⧸ (1 : Submodule A B)) * fiberLength r =
      Module.length R (S ⧸ (1 : Submodule R S)) := by
  intro _ _
  let _ := r.hom.toAlgebra
  let _ := i.hom.toAlgebra
  let _ := (r ≫ g).hom.toAlgebra
  have : IsScalarTower A R S := IsScalarTower.of_algebraMap_eq' rfl
  have : IsScalarTower A B S := IsScalarTower.of_algebraMap_eq'
    (congrArg CommRingCat.Hom.hom sq.w.symm)
  have : Module.Flat A R := hf
  have : IsLocalHom (algebraMap A R) := inferInstanceAs (IsLocalHom r.hom)
  have : Algebra.IsPushout A R B S := CommRingCat.isPushout_iff_isPushout.mp sq.flip
  exact (quotient_length A B R S).symm

variable {V W : Scheme.{u}} (f : V ⟶ W)

theorem branchLength_weighted {V' W' : Scheme.{u}} {g : V' ⟶ W'} {a : V' ⟶ V} {b : W' ⟶ W}
    (h : IsPullback g a b f) [Flat b] (i : Function.Injective g)
    (K : Type u) [Field K] [W'.Over (Spec (.of K))] {p e : ℕ} [ExpChar K p]
    (x : V') (hp : HasPowers (p ^ e) (f.stalkMap (a x)).hom) :
    ∀ (n : ℕ∞), (∀ r : W.presheaf.stalk (f (a x)) ⟶ W'.presheaf.stalk (g x),
      Spec.map r ≫ W.fromSpecStalk (f (a x)) = W'.fromSpecStalk (g x) ≫ b →
      n ≤ fiberLength r) →
    branchLength f (a x) * n ≤ branchLength g x := by
  have he : b (g x) = f (a x) := congrArg (fun m : V' ⟶ W ↦ m x) h.w
  let r := eqToHom (congrArg W.presheaf.stalk he.symm) ≫ b.stalkMap (g x)
  have hf : r.hom.Flat ∧ IsLocalHom r.hom := by
    unfold r
    generalize f (a x) = z at he ⊢
    subst z
    simp only [eqToHom_refl, Category.id_comp]
    exact ⟨Flat.stalkMap b _, inferInstance⟩
  have := hf.2
  have sq := stalk_pushout h x r (stalk_transport _ _ he) i K hp
  intro n hn
  exact (mul_le_mul_right (hn r (stalk_transport _ _ he)) (branchLength f (a x))).trans_eq
    (quotient_length_pushout_eq _ _ _ _ hf.1 sq)

end Curves.Modification

namespace Curves.ConstantExtension

attribute [local instance] over

variable (k K L : Type u) [Field k] [Field K] [Field L]
  [Algebra k K] [Algebra k L] [Algebra K L] (X : Scheme.{u}) [X.Over (Spec (.of k))]
  (h : (algebraMap K L).comp (algebraMap k K) = algebraMap k L)

open Modification

theorem towerProjection_square :
    IsPullback (towerProjection k K L X h) (base k L X ↘ Spec (.of L))
      (base k K X ↘ Spec (.of K)) (Spec.algebraMap K L) := by
  apply (square K L (base k K X)).of_iso (towerIso k K L X h) (Iso.refl _)
    (Iso.refl _) (Iso.refl _)
  all_goals simp [towerProjection, comp_over]

variable [IsAlgClosed L] [X.IsCurveOver k] [IsNormalScheme X]
  [(base k K X).IsCurveOver K] [(base k L X).IsCurveOver L]
  {V : Scheme.{u}} [V.Over (Spec (.of K))] [V.IsCurveOver K]
  [GeometricallyIntegral (V ↘ Spec (.of K))]
  (ν : V ⟶ base k K X) [ν.IsOver (Spec (.of K))] [IsFinite ν] [IsModification ν]
  {p e : ℕ} [ExpChar k p] (hK : HasPowers (p ^ e) (algebraMap k K))

include h hK in
theorem tower_weighted_length {n : ℕ} (hn : 0 < n)
    (hb : ∀ δ ∈ normalizationDeltas L (base k L X), 2 * δ < n) (z : closedPoints V) :
    2 * (branchLength ν z.val).toNat *
      Field.finInsepDegree K ((base k K X).residueField (ν z.val)) < n := by
  have := expChar_of_injective_algebraMap (algebraMap k K).injective p
  have := expChar_of_injective_algebraMap (algebraMap k L).injective p
  have := integral K L V
  have := curve K L V
  have := towerMap_finite k K L X h ν
  have := towerMap_modification k K L X h ν
  have := radicial_stage k K X ν hK
  have := towerProjection_flat k K L X h
  let g := towerMap k K L X h ν
  have hg : Function.Injective g := towerMap_injective k K L X h ν
  have hp := (HasPowers.of_baseChange _ ν (square k K X) hK).2
  have : FiniteDimensional K ((base k K X).residueField (ν z.val)) :=
    finite_residueField K (Cover.onClosed ν z)
  obtain ⟨y, hy, hl⟩ := exists_large_fiber K L _ (towerProjection_square k K L X h) (ν z.val)
  obtain ⟨x, hx⟩ := (closedEquiv g hg).surjective y
  subst y
  have sq := towerMap_square k K L X h ν
  have he : projection K L V x.val = z.val := by
    apply ν.injective
    exact (congrArg (fun m : base K L V ⟶ base k K X ↦ m x.val) sq.w.symm).trans hy
  change ∀ r : (base k K X).presheaf.stalk (ν z.val) ⟶ (base k L X).presheaf.stalk (g x.val),
    Spec.map r ≫ _ = _ → _ ≤ fiberLength r at hl
  rw [← he] at hl ⊢
  have hm := branchLength_weighted ν sq hg L x.val (hp _) _ hl
  have ht := (ENat.toNat_le_toNat hm (branchLength_finite g L hg _)).trans
    (branchLength_le g L hg x)
  rw [ENat.toNat_mul, ENat.toNat_natCast, ← delta_completed L g hg] at ht
  rw [mul_assoc]
  exact lt_of_le_of_lt (Nat.mul_le_mul_left _ ht)
    (delta_lt_of_normalization_bound g L hn hb (Cover.onClosed g x))

omit [IsAlgClosed L] [(base k L X).IsCurveOver L] in
include hK in
theorem stage_weighted_length [GeometricallyIntegral (X ↘ Spec (.of k))]
    (j : K →+* AlgebraicClosure k)
    (hj : j.comp (algebraMap k K) = algebraMap k (AlgebraicClosure k))
    {n : ℕ} (hn : 0 < n) (hb : ∀ δ ∈ geometricDeltas k X, 2 * δ < n) (z : closedPoints V) :
    2 * (branchLength ν z.val).toNat *
      Field.finInsepDegree K ((base k K X).residueField (ν z.val)) < n := by
  let _ := j.toAlgebra
  have := integral k (AlgebraicClosure k) X
  have := curve k (AlgebraicClosure k) X
  exact tower_weighted_length k K (AlgebraicClosure k) X hj ν hK hn hb z

end Curves.ConstantExtension
