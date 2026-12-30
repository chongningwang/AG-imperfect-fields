/-
Copyright (c) 2026 The Ramification contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Ramification contributors
-/
module

public import Ramification.TwistDegree
public import Ramification.GeneralPolynomial

/-! # The geometric meaning of the linear correction -/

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

theorem linearCorrection_separable (hs : Separable f) : linearCorrection k f p = 0 := by
  rw [linearCorrection, insepExponent_zero k f p hs, sourceTerm, ite_eq_left rfl,
    eulerDifference, intermediateEuler, ite_eq_left hs]
  simp [LayerTerm.empty]

variable (hs : ¬ Separable f) (d : SeparableFactor k f)

include hs

theorem linearCorrection_twist :
    let _ := f.functionFieldMap.hom.toAlgebra
    let _ := d.overK
    let _ := d.curve
    linearCorrection k f p =
      twistCorrection k (X := X) (Z := d.Z) p (insepExponent k f p) := by
  intro _ _ _
  rw [linearCorrection, sourceTerm, ite_eq_right (insepExponent_pos k f p hs).ne',
    eulerDifference, intermediateEuler_eq k f hs d]
  rfl

theorem linearCorrection_realized :
    let _ := f.functionFieldMap.hom.toAlgebra
    let _ := d.overK
    let _ := d.curve
    RealizesDegree k d.π p (insepExponent k f p) (linearCorrection k f p) := by
  intro _ _ _
  have := d.regular
  have := d.πDominant
  have := d.πFinite
  have := d.πOver
  rw [linearCorrection_twist k f p hs d]
  exact realizes_twistCorrection k d.π p _ d.purelyInseparable
    (d.insepDegree.trans (insepExponent_spec k f p))

theorem linearCorrection_iff (c : ℤ) :
    let _ := f.functionFieldMap.hom.toAlgebra
    let _ := d.overK
    let _ := d.curve
    RealizesDegree k d.π p (insepExponent k f p) c ↔ c = linearCorrection k f p := by
  intro _ _ _
  constructor
  · intro hc
    exact (RealizesDegree.eq k d.π p _ hc).trans (linearCorrection_twist k f p hs d).symm
  · rintro rfl
    exact linearCorrection_realized k f p hs d

theorem generalLoss_degree (c : ℤ) :
    let _ := f.functionFieldMap.hom.toAlgebra
    let _ := d.overK
    let _ := d.curve
    RealizesDegree k d.π p (insepExponent k f p) c →
      ∀ x : ℝ, generalLoss k f p x = separablePart k f x +
        ((twistLayers k X p (insepExponent k f p)).loss x + (c : ℝ) * x) := by
  intro _ _ _ hc x
  rw [(linearCorrection_iff k f p hs d c).mp hc, generalLoss, Pi.add_apply,
    inseparableLoss_source, linearCorrection, sourceTerm,
    ite_eq_right (insepExponent_pos k f p hs).ne']
  rfl

end Ramification.Curve
