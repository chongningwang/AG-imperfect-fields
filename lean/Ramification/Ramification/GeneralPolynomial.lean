/-
Copyright (c) 2026 The Ramification contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Ramification contributors
-/
module

public import Ramification.SeparableLimit

/-! # Proposition 6.3 and the limiting slope of the general loss -/

@[expose] public section
noncomputable section

open CategoryTheory MonoidalCategory AlgebraicGeometry TauCeti.AlgebraicGeometry
open Curves.Modification AlgebraicGeometry.Scheme.Modules Curves.Cover Curves.ConstantExtension

open Filter Topology Polynomial

universe u

namespace Ramification.Curve

attribute [local instance] Curves.ConstantExtension.over

variable (k : Type u) [Field k] {X Y : Scheme.{u}}
  [X.Over (Spec (.of k))] [X.IsCurveOver k] [IsRegular X]
  [Y.Over (Spec (.of k))] [Y.IsCurveOver k] [IsRegular Y]
  (f : X ⟶ Y) [IsDominant f] [IsFinite f] [f.IsOver (Spec (.of k))]

variable (p : ℕ) [Fact p.Prime] [CharP k p]

/-- The polynomial data depend only on the source and the inseparable degree. -/
def sourceTerm (e : ℕ) : LayerTerm (p ^ e) :=
  if e = 0 then LayerTerm.empty _ else twistLayers k X p e

def linearCorrection : ℤ :=
  eulerDifference k f - (sourceTerm k (X := X) p (insepExponent k f p)).colength

theorem insepExponent_zero (hs : Separable f) : insepExponent k f p = 0 := by
  apply insepExponent_eq
  intro _
  have := flat k f
  have := finiteExtension f
  rw [pow_zero]
  exact (isSeparable_iff_finInsepDegree_eq_one _ _).mp hs

theorem inseparableLoss_source :
    inseparableLoss k f p =
      (sourceTerm k (X := X) p (insepExponent k f p)).corrected (eulerDifference k f) := by
  by_cases hs : Separable f
  · rw [inseparableLoss_separable k f p hs, insepExponent_zero k f p hs, sourceTerm,
      ite_eq_left rfl, eulerDifference, intermediateEuler, ite_eq_left hs]
    funext x
    simp [LayerTerm.corrected, LayerTerm.empty]
  rw [inseparableLoss_eq k f p hs (insepExponent_spec k f p), sourceTerm,
    ite_eq_right (insepExponent_pos k f p hs).ne']

theorem general_polynomial :
    LinearPolynomial (inseparableLoss k f p) (linearCorrection k f p)
      (expand ℚ (p ^ insepExponent k f p)
        (sourceTerm k (X := X) p (insepExponent k f p)).polynomial) := by
  rw [inseparableLoss_source]
  exact LayerTerm.corrected_linear _ _ (pow_pos (Fact.out : p.Prime).pos _)

theorem general_log_formula (x : ℝ) :
    inseparableLoss k f p x = linearCorrection k f p * x -
      Real.log (atExp (sourceTerm k (X := X) p (insepExponent k f p)).polynomial
        ((p ^ insepExponent k f p : ℕ) * x)) := by
  rw [(general_polynomial k f p).formula, atExp_expand]

theorem general_slope_limit :
    Tendsto (deriv (generalLoss k f p)) atTop (𝓝 (linearCorrection k f p : ℝ)) := by
  obtain ⟨ha, hz, _⟩ := separablePart_properties k f
  have hd (x : ℝ) : deriv (generalLoss k f p) x =
      deriv (separablePart k f) x + deriv (inseparableLoss k f p) x :=
    deriv_add (ha x).differentiableAt (inseparableLoss_analytic k f p x).differentiableAt
  rw [funext hd]
  unfold ZeroSlopeLimit at hz
  simpa only [zero_add] using! hz.add (general_polynomial k f p).slope_limit

end Ramification.Curve
