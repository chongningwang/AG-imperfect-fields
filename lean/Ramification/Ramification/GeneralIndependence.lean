/-
Copyright (c) 2026 The Ramification contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Ramification contributors
-/
module

public import Ramification.GeneralPolynomial

/-! # Independence for covers of fixed inseparable degree -/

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

theorem general_sameOdd : SameHigherOdd (generalLoss k f p) (inseparableLoss k f p) := by
  obtain ⟨ha, _, hv⟩ := separablePart_properties k f
  intro r hr
  rw [generalLoss, iteratedDeriv_add (ha 0).contDiffAt
    (inseparableLoss_analytic k f p 0).contDiffAt, hv r hr, zero_add]

theorem general_correction_zero (hs : Separable f) : linearCorrection k f p = 0 := by
  rw [linearCorrection, eulerDifference, intermediateEuler, ite_eq_left hs,
    insepExponent_zero k f p hs, sourceTerm, ite_eq_left rfl]
  simp [LayerTerm.empty]

variable {Z : Scheme.{u}} [Z.Over (Spec (.of k))] [Z.IsCurveOver k] [IsRegular Z]
  (g : X ⟶ Z) [IsDominant g] [IsFinite g] [g.IsOver (Spec (.of k))]
  (hd : let _ := f.functionFieldMap.hom.toAlgebra
        let _ := g.functionFieldMap.hom.toAlgebra
        Field.finInsepDegree Y.functionField X.functionField =
          Field.finInsepDegree Z.functionField X.functionField)
include hd

theorem same_exponent : insepExponent k f p = insepExponent k g p :=
  insepExponent_eq k f p (hd.trans (insepExponent_spec k g p))

theorem inseparableLoss_sub (x : ℝ) :
    inseparableLoss k f p x - inseparableLoss k g p x =
      x * ((intermediateEuler k f : ℝ) - intermediateEuler k g) := by
  rw [inseparableLoss_source, inseparableLoss_source, same_exponent k f p g hd,
    LayerTerm.corrected_sub, eulerDifference, eulerDifference, Int.cast_sub, Int.cast_sub]
  ring

theorem general_independence : SameHigherOdd (generalLoss k f p) (generalLoss k g p) := by
  intro r hr
  rw [general_sameOdd k f p r hr, general_sameOdd k g p r hr, ← sub_eq_zero,
    ← iteratedDeriv_fun_sub (inseparableLoss_analytic k f p 0).contDiffAt
      (inseparableLoss_analytic k g p 0).contDiffAt, funext (inseparableLoss_sub k f p g hd)]
  apply higherOdd_of_linear (fun x ↦ analyticAt_id.mul analyticAt_const)
    (c := 2 * ((intermediateEuler k f : ℝ) - intermediateEuler k g)) _ r hr
  intro x
  simp only [Pi.mul_apply, id_eq]
  ring

end Ramification.Curve
