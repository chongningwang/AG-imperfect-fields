/-
Copyright (c) 2026 The Ramification contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Ramification contributors
-/
module

public import Ramification.Bivariate
public import Ramification.SmithConstant

/-! # Polynomial separation for covers with geometrically integral source -/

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

open Polynomial

variable (hgeo : ¬ Separable f → GeometricallyIntegral (X ↘ Spec (.of k)))
  (p : ℕ) [Fact p.Prime] [CharP k p]

theorem coverLoss_parts :
    coverLoss k f hgeo = separablePart k f + normalizationPart k f hgeo := by
  rw [normalizationPart, add_sub_cancel]

omit [CharP k p] [Fact p.Prime] [IsRegular X] [f.IsOver (Spec (.of k))] in
theorem exponent_pos {e : ℕ} (hs : ¬ Separable f)
    (hd : let _ := f.functionFieldMap.hom.toAlgebra
          Field.finInsepDegree Y.functionField X.functionField = p ^ e) : 0 < e := by
  let _ := f.functionFieldMap.hom.toAlgebra
  have := flat k f
  have := finiteExtension f
  by_contra! h
  rw [Nat.eq_zero_of_le_zero h, pow_zero] at hd
  exact hs ((isSeparable_iff_finInsepDegree_eq_one _ _).mpr hd)

theorem inseparable_polynomial (hs : ¬ Separable f) :
    ∃ (e : ℕ) (P : ℚ[X]), 0 < e ∧ P.eval 1 = 1 ∧
      (let _ := f.functionFieldMap.hom.toAlgebra
       Field.finInsepDegree Y.functionField X.functionField = p ^ e) ∧
      LinearPolynomial (normalizationPart k f hgeo) 0 (expand ℚ (p ^ e) P) := by
  have := hgeo hs
  let _ := f.functionFieldMap.hom.toAlgebra
  obtain ⟨d, e, hd, ν, hn, hf, hm, fac, hi, hw, _⟩ := riemannHurwitz_tensorLoss k f p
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
  refine ⟨e, _, exponent_pos k f p hs hd, normalizationPolynomial_one k ν _ hi hq hw, hd, ?_⟩
  rw [normalizationPart, separablePart_eq k f hs d, coverLoss_eq_tensor k f hgeo hs ht,
    tensorLoss_eq_factorLoss, factorLoss_eq_add, add_sub_cancel_left]
  exact normalization_linear k ν _ hi hq hw

theorem cover_polynomial :
    ∃ P : ℚ[X], LinearPolynomial (normalizationPart k f hgeo) 0 (expand ℚ p P) := by
  by_cases hs : Separable f
  · rw [(bivariate_separable k f hgeo hs).2]
    exact ⟨1, by simp [LinearPolynomial, atExp]⟩
  obtain ⟨e, P, he, _, _, h⟩ := inseparable_polynomial k f hgeo p hs
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero he.ne'
  rw [pow_succ', expand_mul] at h
  exact ⟨_, h⟩

theorem tame_presentation {s : Multiset ℕ} (hs : Tame.indices p s)
    (ht : ∀ x, atExp (Tame.polynomial s) x = Real.exp (-separablePart k f x)) :
    Tame.Presentation p (coverLoss k f hgeo) (separablePart k f)
      (normalizationPart k f hgeo) s := by
  obtain ⟨P, h⟩ := cover_polynomial k f hgeo p
  exact ⟨hs, coverLoss_parts k f hgeo, ht, 0, P, h⟩

end Ramification.Curve
