/-
Copyright (c) 2026 The Ramification contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Ramification contributors
-/
module

public import Ramification.ReducedDegree
public import Ramification.TheoremC

/-! # Theorem 6.1 for arbitrary finite covers in positive characteristic -/

@[expose] public section
noncomputable section

open CategoryTheory MonoidalCategory AlgebraicGeometry TauCeti.AlgebraicGeometry
open Curves.Modification AlgebraicGeometry.Scheme.Modules Curves.Cover Curves.ConstantExtension

universe u

namespace Ramification.Curve

attribute [local instance] Curves.ConstantExtension.over

variable (k : Type u) [Field k] {X Y : Scheme.{u}}
  [X.Over (Spec (.of k))] [X.IsCurveOver k] [IsRegular X]
  [Y.Over (Spec (.of k))] [Y.IsCurveOver k] [IsRegular Y]
  (f : X ⟶ Y) [IsDominant f] [IsFinite f] [f.IsOver (Spec (.of k))]

variable (p : ℕ) [Fact p.Prime] [CharP k p]

/-- The determinant prescription at a chosen separable factor. -/
def FactorPrescription (d : SeparableFactor k f) (L : ℝ → ℝ) : Prop :=
  let _ := f.functionFieldMap.hom.toAlgebra
  let _ := d.overK
  let _ := d.curve
  let _ := d.regular
  let _ := d.hOver
  let _ := d.hFinite
  let _ := d.hDominant
  let e := insepExponent k f p
  ∃ c : ℤ, RealizesDegree k d.π p e c ∧
    ∀ x : ℝ, L x = separableLoss k d.h d.separable x +
      ((twistLayers k X p e).loss x + (c : ℝ) * x)

variable (hs : ¬ Separable f) (d : SeparableFactor k f)

include hs in
theorem factorPrescription_iff (L : ℝ → ℝ) :
    FactorPrescription k f p d L ↔ L = generalLoss k f p := by
  let _ := f.functionFieldMap.hom.toAlgebra
  let _ := d.overK
  have := d.curve
  have := d.regular
  have := d.hOver
  have := d.hFinite
  have := d.hDominant
  constructor
  · rintro ⟨c, hc, he⟩
    funext x
    rw [he, generalLoss_degree k f p hs d c hc, separablePart_eq k f hs d]
  · rintro rfl
    have hc := linearCorrection_realized k f p hs d
    refine ⟨_, hc, fun x ↦ ?_⟩
    rw [generalLoss_degree k f p hs d _ hc, separablePart_eq k f hs d]

/-- Use the separable loss in degree one and the determinant prescription otherwise. -/
def IntrinsicLoss (L : ℝ → ℝ) : Prop :=
  (∃ h : Separable f, L = separableLoss k f h) ∨
    (¬ Separable f) ∧ ∃ d : SeparableFactor k f, FactorPrescription k f p d L

theorem intrinsicLoss_iff (L : ℝ → ℝ) : IntrinsicLoss k f p L ↔ L = generalLoss k f p := by
  constructor
  · rintro (⟨h, rfl⟩ | ⟨h, d, hd⟩)
    · exact (generalLoss_separable k f p h).symm
    · exact (factorPrescription_iff k f p h d L).mp hd
  · rintro rfl
    by_cases h : Separable f
    · exact Or.inl ⟨h, generalLoss_separable k f p h⟩
    obtain ⟨d⟩ := exists_separableFactor k f
    exact Or.inr ⟨h, d, (factorPrescription_iff k f p h d _).mpr rfl⟩

/-- Agreement with the weighted tensor sum when the twist is reduced. -/
def ReducedAgreement (d : SeparableFactor k f) (L : ℝ → ℝ) : Prop :=
    let e := insepExponent k f p
    let _ := f.functionFieldMap.hom.toAlgebra
    let _ := d.overK
    let _ := d.curve
    let _ := d.regular
    let _ := d.hOver
    let _ := d.hFinite
    let _ := d.hDominant
    let _ : Algebra k k := (iterateFrobenius k p e).toAlgebra
    let hx := Scheme.natCast_eq_zero_of_hom (X ↘ Spec (.of k))
      (Scheme.natCast_spec_eq_zero (CommRingCat.of k) (p := p))
    ∀ [IsReduced (base k k X)],
      let _ := curve_of_reduced k k X (frobenius_powers k p e)
      ∃ (μ : d.Z ⟶ base k k X) (_ : μ.IsOver (Spec (.of k))) (_ : IsFinite μ)
        (_ : IsModification μ), d.π ≫ μ ≫ projection k k X = X.iterateFrobenius p hx e ∧
        ∃ (hi : Function.Injective μ) (hp : StalkPowers μ (p ^ e)),
          L = tensorLoss k d.h d.separable μ (p ^ e) hi
            (pow_pos (expChar_pos k p) e) hp

theorem theoremSixOne :
    let _ := f.functionFieldMap.hom.toAlgebra
    ∃! L : ℝ → ℝ, IntrinsicLoss k f p L ∧
      (eulerCharBelow k X (𝟙_ X.Modules) 2 : ℝ) =
        (Field.finSepDegree Y.functionField X.functionField : ℝ) *
          eulerCharBelow k Y (𝟙_ Y.Modules) 2 - deriv L 0 ∧
      (∀ d : SeparableFactor k f, ¬ Separable f →
        let _ := d.overK
        HasDerivAt (L - separablePart k f)
          ((eulerCharBelow k d.Z (𝟙_ d.Z.Modules) 2 -
            eulerCharBelow k X (𝟙_ X.Modules) 2 : ℤ) : ℝ) 0) ∧
      (∀ h : Separable f, L = separableLoss k f h) ∧
      (∀ d : SeparableFactor k f, ¬ Separable f → ReducedAgreement k f p d L) ∧
      (let _ : Algebra k k := (iterateFrobenius k p (insepExponent k f p)).toAlgebra
       IsReduced (base k k X) → linearCorrection k f p = 0) := by
  intro _
  refine ⟨generalLoss k f p, ⟨(intrinsicLoss_iff k f p _).mpr rfl,
    general_riemannHurwitz k f p, ?_, generalLoss_separable k f p,
    fun d h ↦ reduced_tensor k f p h d _ (insepExponent_spec k f p), ?_⟩,
    fun L h ↦ (intrinsicLoss_iff k f p L).mp h.1⟩
  · intro d h _
    rw [generalLoss, add_sub_cancel_left]
    exact inseparableLoss_factor_slope k f p h d
  · intro _ ht
    by_cases h : Separable f
    · exact linearCorrection_separable k f p h
    exact reduced_correction k f p h _ (insepExponent_spec k f p) ht

end Ramification.Curve
