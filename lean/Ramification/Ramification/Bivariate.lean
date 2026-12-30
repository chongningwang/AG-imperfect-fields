/-
Copyright (c) 2026 The Ramification contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Ramification contributors
-/
module

public import Ramification.Stabilization

/-! # The two summands of the bivariate loss -/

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

open Classical in
/-- The loss of the maximal separable intermediate cover. -/
def separablePart : ℝ → ℝ :=
  if hs : Separable f then separableLoss k f hs else
    let _ := f.functionFieldMap.hom.toAlgebra
    let d := Classical.choice (exists_separableFactor k f)
    let _ := d.overK
    let _ := d.curve
    let _ := d.regular
    let _ := d.hOver
    let _ := d.hFinite
    let _ := d.hDominant
    separableLoss k d.h d.separable

variable (hgeo : ¬ Separable f → GeometricallyIntegral (X ↘ Spec (.of k)))

def normalizationPart : ℝ → ℝ := coverLoss k f hgeo - separablePart k f

def bivariateLoss (t u : ℝ) : ℝ := separablePart k f t + normalizationPart k f hgeo u

theorem bivariate_diagonal (t : ℝ) : bivariateLoss k f hgeo t t = coverLoss k f hgeo t := by
  simp [bivariateLoss, normalizationPart]

theorem separablePart_eq (hs : ¬ Separable f) (d : SeparableFactor k f) :
    let _ := f.functionFieldMap.hom.toAlgebra
    let _ := d.overK
    let _ := d.curve
    let _ := d.regular
    let _ := d.hOver
    let _ := d.hFinite
    let _ := d.hDominant
    separablePart k f = separableLoss k d.h d.separable := by
  intro _ _ _ _ _ _ _
  rw [separablePart, dite_eq_right hs]
  exact separableLoss_model k f _ d

theorem bivariate_separable (hs : Separable f) :
    separablePart k f = separableLoss k f hs ∧ normalizationPart k f hgeo = 0 := by
  have h : separablePart k f = separableLoss k f hs := by rw [separablePart, dite_eq_left hs]
  exact ⟨h, by rw [normalizationPart, h, coverLoss_eq_separable k f hgeo hs, sub_self]⟩

variable [GeometricallyIntegral (X ↘ Spec (.of k))]
  {p e : ℕ} [Fact p.Prime] [CharP k p]

theorem stableModel_part {a : ℝ → ℝ} {D : Multiset ℕ} (he : 0 < e)
    (ha : StableModel k f p e a D) : normalizationPart k f hgeo = a := by
  obtain ⟨d, hd, ν, hn, hf, hm, fac, hi, hw, _, rfl, _⟩ := ha
  let _ := f.functionFieldMap.hom.toAlgebra
  let _ := d.overK
  have := d.curve
  have := d.regular
  have := d.hOver
  have := d.hFinite
  have := d.hDominant
  let _ : Algebra k k := (iterateFrobenius k p e).toAlgebra
  have := Curves.ConstantExtension.integral k k X
  have := curve k k X
  let hq := pow_pos (expChar_pos k p) e
  have ht : IsTensorLoss k f p (tensorLoss k d.h d.separable ν (p ^ e) hi hq hw) :=
    ⟨d, e, hd, ν, hn, hf, hm, fac, hi, hw, rfl⟩
  have hs := inseparable_of_degree k f (Fact.out : p.Prime) he hd
  rw [normalizationPart, separablePart_eq k f hs d, coverLoss_eq_tensor k f hgeo hs ht,
    tensorLoss_eq_factorLoss, factorLoss_eq_add, add_sub_cancel_left]

theorem canonical_stableModel (he : 0 < e)
    (hd : let _ := f.functionFieldMap.hom.toAlgebra
          Field.finInsepDegree Y.functionField X.functionField = p ^ e)
    (hb : ∀ δ ∈ Curves.geometricDeltas k X, 2 * δ < p ^ e * (p - 1)) :
    StableModel k f p e (normalizationPart k f hgeo) (Curves.geometricDeltas k X) := by
  obtain ⟨a, ha⟩ := stableModel_bound k f he hd hb
  rwa [stableModel_part k f hgeo he ha]

end Ramification.Curve
