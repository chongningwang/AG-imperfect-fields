/-
Copyright (c) 2026 The Ramification contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Ramification contributors
-/
module

public import Ramification.NaturalResidue
public import Ramification.GlobalSymmetry
public import Ramification.SmoothCover

/-! # The functional equation of the intrinsic cover loss -/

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

variable (hgeo : ¬ Separable f → GeometricallyIntegral (X ↘ Spec (.of k)))

theorem cover_odd_iff : HigherOddVanish (coverLoss k f hgeo) ↔ coverResidue k f hgeo = 0 := by
  by_cases hs : Separable f
  · rw [coverLoss_eq_separable k f hgeo hs, coverResidue_separable k f hgeo hs]
    exact iff_of_true (separableLoss_odd k f hs) rfl
  · have := hgeo hs
    obtain ⟨p, hp, hc⟩ := positive_of_inseparable k f hs
    have : Fact p.Prime := ⟨hp⟩
    obtain ⟨d, e, he, ν, hn, hf, hm, fac, hi, hw, H⟩ := riemannHurwitz_tensorLoss k f p
    let _ := f.functionFieldMap.hom.toAlgebra
    let _ := d.overK
    have := d.curve
    have := d.regular
    have := d.hOver
    have := d.hFinite
    have := d.hDominant
    let _ : Algebra k k := (iterateFrobenius k p e).toAlgebra
    have := Curves.ConstantExtension.integral k k X
    have := Curves.ConstantExtension.curve k k X
    let hq := pow_pos (expChar_pos k p) e
    have ht : IsTensorLoss k f p (tensorLoss k d.h d.separable ν (p ^ e) hi hq hw) :=
      ⟨d, e, he, ν, hn, hf, hm, fac, hi, hw, rfl⟩
    have hK := frobenius_powers k p e
    have hr := coverResidue_spec k f hgeo
    rw [coverLoss_eq_tensor k f hgeo hs ht] at hr ⊢
    rw [tendsto_nhds_unique hr (twist_tensor_residue k k X ν hK hi hw d.h d.separable),
      Nat.cast_eq_zero]
    exact tensor_odd_iff k ν _ hi hq hw (twist_conductor k k X ν hK hi hw) d.h d.separable

theorem cover_functional_iff :
    (∀ t, coverLoss k f hgeo t - coverLoss k f hgeo (-t) =
      2 * deriv (coverLoss k f hgeo) 0 * t) ↔ coverResidue k f hgeo = 0 := by
  rw [← cover_odd_iff]
  exact ⟨higherOdd_of_linear (coverLoss_analytic k f hgeo),
    linear_of_higherOdd (coverLoss_analytic k f hgeo)⟩

theorem coverResidue_pos_iff :
    0 < coverResidue k f hgeo ↔
      ∃ r : ℕ, 1 ≤ r ∧ iteratedDeriv (2 * r + 1) (coverLoss k f hgeo) 0 ≠ 0 := by
  rw [lt_iff_le_and_ne, and_iff_right (coverResidue_nonneg k f hgeo), ne_comm, ne_eq,
    ← cover_odd_iff, HigherOddVanish]
  push Not
  rfl

theorem naturalResidue_odd_iff :
    naturalResidue k f hgeo = 0 ↔ HigherOddVanish (coverLoss k f hgeo) := by
  rw [cover_odd_iff, ← naturalResidue_eq, Nat.cast_eq_zero]

theorem nonsmooth_of_positive_residue (h : 0 < coverResidue k f hgeo) :
    ¬ Smooth (X ↘ Spec (.of k)) := by
  intro hs
  exact h.ne' ((cover_odd_iff k f hgeo).mp (coverLoss_vanish_of_smooth k f hgeo))

end Ramification.Curve
