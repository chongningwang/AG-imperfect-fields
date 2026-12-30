/-
Copyright (c) 2026 The Ramification contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Ramification contributors
-/
module

public import Ramification.TensorFormula
public import Ramification.ModelIndependence

/-! # The intrinsic global loss of a finite cover -/

@[expose] public section
noncomputable section

open CategoryTheory MonoidalCategory AlgebraicGeometry TauCeti.AlgebraicGeometry
open AlgebraicGeometry.Scheme.Modules Curves.Cover Curves.ConstantExtension

universe u

namespace Ramification.Curve

attribute [local instance] Curves.ConstantExtension.over

variable (k : Type u) [Field k] {X Y : Scheme.{u}}
  [X.Over (Spec (.of k))] [X.IsCurveOver k] [IsRegular X]
  [Y.Over (Spec (.of k))] [Y.IsCurveOver k] [IsRegular Y]
  (f : X ⟶ Y) [IsDominant f] [IsFinite f] [f.IsOver (Spec (.of k))]

/-- The weighted tensor sum from any factorization at the actual inseparable degree. -/
def IsTensorLoss [GeometricallyIntegral (X ↘ Spec (.of k))]
    (p : ℕ) [Fact p.Prime] [CharP k p] (L : ℝ → ℝ) : Prop :=
    let _ := f.functionFieldMap.hom.toAlgebra
    ∃ (d : SeparableFactor k f) (e : ℕ), Field.finInsepDegree Y.functionField X.functionField =
      p ^ e ∧
      let _ := d.overK
      let _ := d.curve
      let _ := d.regular
      let _ := d.hOver
      let _ := d.hFinite
      let _ := d.hDominant
      let _ : Algebra k k := (iterateFrobenius k p e).toAlgebra
      let _ := Curves.ConstantExtension.integral k k X
      let _ := curve k k X
      let hq := pow_pos (expChar_pos k p) e
      let hx := Scheme.natCast_eq_zero_of_hom (X ↘ Spec (.of k))
        (Scheme.natCast_spec_eq_zero (CommRingCat.of k) (p := p))
      ∃ (ν : d.Z ⟶ base k k X) (_ : ν.IsOver (Spec (.of k))) (_ : IsFinite ν)
        (_ : IsModification ν), d.π ≫ ν ≫ projection k k X = X.iterateFrobenius p hx e ∧
        ∃ (hi : Function.Injective ν) (hp : StalkPowers ν (p ^ e)),
          L = tensorLoss k d.h d.separable ν (p ^ e) hi hq hp

omit [IsRegular X] [IsFinite f] [f.IsOver (Spec (.of k))] in
theorem tensor_unique [GeometricallyIntegral (X ↘ Spec (.of k))]
    (p : ℕ) [Fact p.Prime] [CharP k p] {L M : ℝ → ℝ}
    (hL : IsTensorLoss k f p L) (hM : IsTensorLoss k f p M) : L = M := by
  obtain ⟨d, e, he, ν, hn, hf, hm, fac, hi, hp, rfl⟩ := hL
  obtain ⟨d', e', he', ν', hn', hf', hm', fac', hi', hp', rfl⟩ := hM
  have h : e = e' := Nat.pow_right_injective (Fact.out : p.Prime).two_le (he.symm.trans he')
  subst e'
  let _ : Algebra k k := (iterateFrobenius k p e).toAlgebra
  have := Curves.ConstantExtension.integral k k X
  exact tensorLoss_model k f (p ^ e) (pow_pos (expChar_pos k p) e) d d'
    ν ν' hi hi' hp hp' (fac.trans fac'.symm)

/-- The manuscript definition, with the identity convention for separable covers. -/
def IsGlobalLoss (L : ℝ → ℝ) : Prop :=
  (∃ hs : Separable f, L = separableLoss k f hs) ∨
    (¬ Separable f) ∧ ∃ (_ : GeometricallyIntegral (X ↘ Spec (.of k)))
      (p : ℕ) (_ : Fact p.Prime) (_ : CharP k p), IsTensorLoss k f p L

theorem global_unique {L M : ℝ → ℝ} (hL : IsGlobalLoss k f L) (hM : IsGlobalLoss k f M) :
    L = M := by
  rcases hL with ⟨hs, rfl⟩ | ⟨h, hg, p, hp, hc, hL⟩
  · rcases hM with ⟨_, rfl⟩ | ⟨hn, _⟩
    · rfl
    · exact (hn hs).elim
  · rcases hM with ⟨hs, _⟩ | ⟨_, _, p', _, hc', hM⟩
    · exact (h hs).elim
    · have he := CharP.eq k hc hc'
      subst p'
      exact tensor_unique k f p hL hM

omit [IsRegular X] [f.IsOver (Spec (.of k))] in
theorem positive_of_inseparable (h : ¬ Separable f) : ∃ p : ℕ, p.Prime ∧ CharP k p := by
  obtain ⟨p, hc⟩ := CharP.exists k
  rcases CharP.char_is_prime_or_zero k p with hp | rfl
  · exact ⟨p, hp, hc⟩
  · have := charP_of_injective_algebraMap (algebraMap k Y.functionField).injective 0
    have := CharP.charP_to_charZero Y.functionField
    let _ := f.functionFieldMap.hom.toAlgebra
    have := flat k f
    have := finiteExtension f
    exact (h (inferInstanceAs (Algebra.IsSeparable Y.functionField X.functionField))).elim

variable (hgeo : ¬ Separable f → GeometricallyIntegral (X ↘ Spec (.of k)))

include hgeo in
theorem exists_global_formula :
    let _ := f.functionFieldMap.hom.toAlgebra
    ∃ L : ℝ → ℝ, IsGlobalLoss k f L ∧
      (eulerCharBelow k X (𝟙_ X.Modules) 2 : ℝ) =
        (Field.finSepDegree Y.functionField X.functionField : ℝ) *
          eulerCharBelow k Y (𝟙_ Y.Modules) 2 - deriv L 0 ∧ 0 ≤ deriv L 0 := by
  intro _
  by_cases hs : Separable f
  · have : Algebra.IsSeparable Y.functionField X.functionField := hs
    refine ⟨separableLoss k f hs, Or.inl ⟨hs, rfl⟩, ?_⟩
    rw [Field.finSepDegree_eq_finrank_of_isSeparable]
    exact riemannHurwitz_separable k f hs
  · have hg := hgeo hs
    obtain ⟨p, hp, hc⟩ := positive_of_inseparable k f hs
    have hprime : Fact p.Prime := ⟨hp⟩
    obtain ⟨d, e, he, ν, hn, hf, hm, fac, hi, hw, H⟩ := riemannHurwitz_tensorLoss k f p
    refine ⟨_, Or.inr ⟨hs, hg, p, hprime, hc, d, e, he, ?_⟩, H⟩
    exact ⟨ν, hn, hf, hm, fac, hi, hw, rfl⟩

/-- The intrinsic global loss of the cover. -/
def coverLoss : ℝ → ℝ := (exists_global_formula k f hgeo).choose

theorem coverLoss_spec : IsGlobalLoss k f (coverLoss k f hgeo) :=
  (exists_global_formula k f hgeo).choose_spec.1

/-- Theorem A. Every realization gives the same global loss and its slope is
the nonnegative Euler characteristic defect. -/
theorem theoremA :
    let _ := f.functionFieldMap.hom.toAlgebra
    let L := coverLoss k f hgeo
    (∀ M, IsGlobalLoss k f M ↔ M = L) ∧
      (eulerCharBelow k X (𝟙_ X.Modules) 2 : ℝ) =
        (Field.finSepDegree Y.functionField X.functionField : ℝ) *
          eulerCharBelow k Y (𝟙_ Y.Modules) 2 - deriv L 0 ∧ 0 ≤ deriv L 0 := by
  intro _ L
  refine ⟨fun M ↦ ⟨fun h ↦ global_unique k f h (coverLoss_spec k f hgeo), ?_⟩,
    (exists_global_formula k f hgeo).choose_spec.2⟩
  rintro rfl
  exact coverLoss_spec k f hgeo

theorem coverLoss_eq_separable (hs : Separable f) :
    coverLoss k f hgeo = separableLoss k f hs :=
  global_unique k f (coverLoss_spec k f hgeo) (Or.inl ⟨hs, rfl⟩)

theorem coverLoss_eq_tensor (hs : ¬ Separable f) [hg : GeometricallyIntegral (X ↘ Spec (.of k))]
    {p : ℕ} [hp : Fact p.Prime] [hc : CharP k p] {L : ℝ → ℝ} (h : IsTensorLoss k f p L) :
    coverLoss k f hgeo = L :=
  global_unique k f (coverLoss_spec k f hgeo) (Or.inr ⟨hs, hg, p, hp, hc, h⟩)

end Ramification.Curve
