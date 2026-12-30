/-
Copyright (c) 2026 The Ramification contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Ramification contributors
-/
module

public import Ramification.SmoothRecovery
public import Ramification.CoverResidue

/-! # The smooth direction of Theorem B(3) for arbitrary covers -/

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
  (hgeo : ¬ Separable f → GeometricallyIntegral (X ↘ Spec (.of k)))

theorem coverResidue_zero_of_vanish (hv : HigherOddVanish (coverLoss k f hgeo)) :
    coverResidue k f hgeo = 0 :=
  residue_zero_of_vanish (coverLoss_analytic k f hgeo) (coverResidue_spec k f hgeo) hv

variable [Smooth (X ↘ Spec (.of k))]

omit [IsRegular X] [IsFinite f] [f.IsOver (Spec (.of k))] in
theorem tensorLoss_vanish_of_smooth [GeometricallyIntegral (X ↘ Spec (.of k))]
    {p : ℕ} [Fact p.Prime] [CharP k p] {L : ℝ → ℝ} (h : IsTensorLoss k f p L) :
    HigherOddVanish L := by
  obtain ⟨d, e, he, ν, hn, hf, hm, fac, hi, hp, rfl⟩ := h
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
  exact tensor_vanish_of_smooth k k X ν _ hi (pow_pos (expChar_pos k p) e) hp d.h d.separable

theorem coverLoss_vanish_of_smooth : HigherOddVanish (coverLoss k f hgeo) := by
  rcases coverLoss_spec k f hgeo with ⟨hs, hl⟩ | ⟨_, hg, p, hp, hc, h⟩
  · rw [hl]
    exact separableLoss_odd k f hs
  · exact tensorLoss_vanish_of_smooth k f h

theorem coverResidue_zero_of_smooth : coverResidue k f hgeo = 0 :=
  coverResidue_zero_of_vanish k f hgeo (coverLoss_vanish_of_smooth k f hgeo)

theorem coverLoss_functional_of_smooth (t : ℝ) :
    coverLoss k f hgeo t - coverLoss k f hgeo (-t) = 2 * deriv (coverLoss k f hgeo) 0 * t :=
  linear_of_higherOdd (coverLoss_analytic k f hgeo) (coverLoss_vanish_of_smooth k f hgeo) t

end Ramification.Curve
