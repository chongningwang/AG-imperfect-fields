/-
Copyright (c) 2026 The Ramification contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Ramification contributors
-/
module

public import Ramification.CoverPolynomial
public import Ramification.LayerCorrection
public import Ramification.TwistLayers

/-! # Separable Euler characteristic and inseparable exponent -/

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

open Classical in
def intermediateEuler : ℤ :=
  if Separable f then eulerCharBelow k X (𝟙_ X.Modules) 2 else
    let _ := f.functionFieldMap.hom.toAlgebra
    let d := Classical.choice (exists_separableFactor k f)
    let _ := d.overK
    eulerCharBelow k d.Z (𝟙_ d.Z.Modules) 2

theorem separablePart_slope :
    let _ := f.functionFieldMap.hom.toAlgebra
    HasDerivAt (separablePart k f)
      ((Field.finSepDegree Y.functionField X.functionField : ℝ) *
        eulerCharBelow k Y (𝟙_ Y.Modules) 2 - intermediateEuler k f) 0 := by
  intro _
  by_cases hs : Separable f
  · have : Algebra.IsSeparable Y.functionField X.functionField := hs
    rw [separablePart, dite_eq_left hs, intermediateEuler, ite_eq_left hs,
      Field.finSepDegree_eq_finrank_of_isSeparable]
    exact hasDerivAt_separableLoss k f hs
  let d := Classical.choice (exists_separableFactor k f)
  let _ := d.overK
  have := d.curve
  have := d.regular
  have := d.hOver
  have := d.hFinite
  have := d.hDominant
  let _ := d.h.functionFieldMap.hom.toAlgebra
  rw [separablePart_eq k f hs d, intermediateEuler, ite_eq_right hs, ← d.degree]
  exact hasDerivAt_separableLoss k d.h d.separable

theorem intermediateEuler_eq (hs : ¬ Separable f) (d : SeparableFactor k f) :
    let _ := f.functionFieldMap.hom.toAlgebra
    let _ := d.overK
    intermediateEuler k f = eulerCharBelow k d.Z (𝟙_ d.Z.Modules) 2 := by
  intro _ _
  have := d.curve
  have := d.regular
  have := d.hOver
  have := d.hFinite
  have := d.hDominant
  let _ := d.h.functionFieldMap.hom.toAlgebra
  have h := separablePart_slope k f
  dsimp only at h
  rw [separablePart_eq k f hs d, ← d.degree] at h
  exact_mod_cast sub_right_injective (h.unique (hasDerivAt_separableLoss k d.h d.separable))

variable (p : ℕ) [Fact p.Prime] [CharP k p]

def insepExponent : ℕ :=
  let _ := f.functionFieldMap.hom.toAlgebra
  let d := Classical.choice (exists_separableFactor k f)
  (d.degree_pow p).choose

theorem insepExponent_spec :
    let _ := f.functionFieldMap.hom.toAlgebra
    Field.finInsepDegree Y.functionField X.functionField = p ^ insepExponent k f p := by
  let _ := f.functionFieldMap.hom.toAlgebra
  let d := Classical.choice (exists_separableFactor k f)
  exact (d.degree_pow p).choose_spec.2

theorem insepExponent_eq {e : ℕ}
    (hd : let _ := f.functionFieldMap.hom.toAlgebra
          Field.finInsepDegree Y.functionField X.functionField = p ^ e) :
    insepExponent k f p = e :=
  Nat.pow_right_injective (Fact.out : p.Prime).one_lt ((insepExponent_spec k f p).symm.trans hd)

theorem insepExponent_pos (hs : ¬ Separable f) : 0 < insepExponent k f p :=
  exponent_pos k f p hs (insepExponent_spec k f p)

end Ramification.Curve
