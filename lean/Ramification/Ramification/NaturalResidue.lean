/-
Copyright (c) 2026 The Ramification contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Ramification contributors
-/
module

public import Ramification.TwistConductor
public import Ramification.CoverGenus

/-! # The natural conductor residue of a cover -/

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

theorem frobenius_powers (p e : ℕ) [Fact p.Prime] [CharP k p] :
    let _ : Algebra k k := (iterateFrobenius k p e).toAlgebra
    Curves.HasPowers (p ^ e) (algebraMap k k) :=
  fun a ↦ ⟨a, by change iterateFrobenius k p e a = _; rw [iterateFrobenius_def]⟩

variable (hgeo : ¬ Separable f → GeometricallyIntegral (X ↘ Spec (.of k)))

theorem coverResidue_natural : ∃ n : ℕ, coverResidue k f hgeo = n := by
  by_cases hs : Separable f
  · exact ⟨0, by rw [Nat.cast_zero, coverResidue_separable k f hgeo hs]⟩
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
    refine ⟨conductorResidue k ν (p ^ e) hi, tendsto_nhds_unique (coverResidue_spec k f hgeo) ?_⟩
    rw [coverLoss_eq_tensor k f hgeo hs ht]
    exact twist_tensor_residue k k X ν (frobenius_powers k p e) hi hw d.h d.separable

def naturalResidue : ℕ := (coverResidue_natural k f hgeo).choose

theorem naturalResidue_eq : (naturalResidue k f hgeo : ℝ) = coverResidue k f hgeo :=
  (coverResidue_natural k f hgeo).choose_spec.symm

theorem coverResidue_nonneg : 0 ≤ coverResidue k f hgeo := by
  rw [← naturalResidue_eq]
  exact Nat.cast_nonneg _

theorem naturalResidue_spec :
    HasResidue (coverLoss k f hgeo) (naturalResidue k f hgeo) := by
  rw [naturalResidue_eq]
  exact coverResidue_spec k f hgeo

end Ramification.Curve
