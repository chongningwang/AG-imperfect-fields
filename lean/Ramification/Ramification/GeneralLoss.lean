/-
Copyright (c) 2026 The Ramification contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Ramification contributors
-/
module

public import Ramification.TameComparison
public import Ramification.IntermediateEuler

/-! # Euler-corrected loss for arbitrary covers -/

@[expose] public section
noncomputable section

open CategoryTheory MonoidalCategory AlgebraicGeometry TauCeti.AlgebraicGeometry
open Curves.Modification AlgebraicGeometry.Scheme.Modules Curves.Cover Curves.ConstantExtension

universe u v

namespace Ramification.Curve

attribute [local instance] Curves.ConstantExtension.over

variable (k : Type u) [Field k] {X Y : Scheme.{u}}
  [X.Over (Spec (.of k))] [X.IsCurveOver k] [IsRegular X]
  [Y.Over (Spec (.of k))] [Y.IsCurveOver k] [IsRegular Y]
  (f : X ⟶ Y) [IsDominant f] [IsFinite f] [f.IsOver (Spec (.of k))]

variable (p : ℕ) [Fact p.Prime] [CharP k p]

def eulerDifference : ℤ := intermediateEuler k f - eulerCharBelow k X (𝟙_ X.Modules) 2

open Classical in
def inseparableLoss : ℝ → ℝ :=
  if Separable f then 0 else
    (twistLayers k X p (insepExponent k f p)).corrected (eulerDifference k f)

def generalLoss : ℝ → ℝ := separablePart k f + inseparableLoss k f p

theorem inseparableLoss_separable (hs : Separable f) : inseparableLoss k f p = 0 := by
  rw [inseparableLoss, ite_eq_left hs]

theorem inseparableLoss_eq (hs : ¬ Separable f) {e : ℕ}
    (hd : let _ := f.functionFieldMap.hom.toAlgebra
          Field.finInsepDegree Y.functionField X.functionField = p ^ e) :
    inseparableLoss k f p = (twistLayers k X p e).corrected (eulerDifference k f) := by
  rw [inseparableLoss, ite_eq_right hs, insepExponent_eq k f p hd]

theorem inseparableLoss_slope :
    HasDerivAt (inseparableLoss k f p) (eulerDifference k f : ℝ) 0 := by
  by_cases hs : Separable f
  · rw [inseparableLoss_separable k f p hs, eulerDifference, intermediateEuler, ite_eq_left hs]
    simp
  rw [inseparableLoss_eq k f p hs (insepExponent_spec k f p)]
  exact LayerTerm.corrected_slope _ _

theorem inseparableLoss_polynomial :
    HasInseparablePolynomial p (inseparableLoss k f p) := by
  by_cases hs : Separable f
  · rw [inseparableLoss_separable k f p hs]
    exact ⟨0, 1, by simp [LinearPolynomial, atExp]⟩
  rw [inseparableLoss_eq k f p hs (insepExponent_spec k f p)]
  exact LayerTerm.corrected_polynomial (Fact.out : p.Prime).pos (insepExponent_pos k f p hs) _ _

/-- The Riemann–Hurwitz identity in the Euler characteristic formulation. -/
theorem general_riemannHurwitz :
    let _ := f.functionFieldMap.hom.toAlgebra
    (eulerCharBelow k X (𝟙_ X.Modules) 2 : ℝ) =
      (Field.finSepDegree Y.functionField X.functionField : ℝ) *
        eulerCharBelow k Y (𝟙_ Y.Modules) 2 - deriv (generalLoss k f p) 0 := by
  intro _
  have h := separablePart_slope k f
  dsimp only at h
  rw [generalLoss, (h.add (inseparableLoss_slope k f p)).deriv, eulerDifference, Int.cast_sub]
  ring

end Ramification.Curve
