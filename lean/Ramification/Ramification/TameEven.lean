/-
Copyright (c) 2026 The Ramification contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Ramification contributors
-/
module

public import Ramification.SeparableLimit
public import Ramification.EvenData

/-! # Theorem C from the even derivatives of the general loss -/

@[expose] public section
noncomputable section

open Polynomial

namespace Ramification.Tame

variable {p : ℕ} {s : Multiset ℕ} {L H N : ℝ → ℝ}

theorem polynomial_one (hs : indices p s) : (polynomial s).eval 1 = 1 := by
  induction s using Multiset.induction_on with
  | empty => simp [polynomial]
  | cons m s ih =>
    obtain ⟨hm, hs⟩ := Multiset.forall_mem_cons.mp hs
    have hm' : (m : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    rw [show polynomial (m ::ₘ s) = factor m * polynomial s by simp [polynomial],
      eval_mul, ih hs, factor, eval_mul, eval_C, eval_finsetSum]
    simp [hm']

/-- Symmetrizing doubles the tame indices. The remaining exponential correction
can be absorbed into the linear term of the inseparable presentation. -/
theorem Presentation.even (h : Presentation p L H N s)
    (hh : ∀ t, H t - H (-t) = 2 * deriv H 0 * t) :
    Presentation p (evenSum L) (H + H) (evenSum L - (H + H)) (s + s) := by
  obtain ⟨hs, rfl, he, a, P, hz, hn⟩ := h
  refine ⟨fun m hm ↦ hs m ((Multiset.mem_add.mp hm).elim id id), by abel, ?_, ?_⟩
  · intro t
    rw [show polynomial (s + s) = polynomial s * polynomial s by simp [polynomial],
      atExp_mul, he, Pi.add_apply, neg_add, Real.exp_add]
  refine ⟨-(expand ℚ p P).natDegree - 2 * deriv H 0, P * P.reverse, ?_, fun t ↦ ?_⟩
  · rw [map_mul, ← reverse_expand, mul_coeff_zero, coeff_zero_reverse]
    exact mul_ne_zero hz (leadingCoeff_ne_zero.mpr (by intro h; simp [h] at hz))
  rw [map_mul, ← reverse_expand, atExp_mul, atExp_reverse, hn, hn,
    ← Real.exp_add, ← Real.exp_add, Pi.sub_apply, evenSum, Pi.add_apply, Pi.add_apply,
    Pi.add_apply]
  congr 1
  linarith [hh t]

end Ramification.Tame

open CategoryTheory MonoidalCategory AlgebraicGeometry TauCeti.AlgebraicGeometry
open Curves.Modification AlgebraicGeometry.Scheme.Modules Curves.Cover Curves.ConstantExtension

universe u v

namespace Ramification.Curve

attribute [local instance] Curves.ConstantExtension.over

variable (k : Type u) [Field k] {X Y : Scheme.{u}}
  [X.Over (Spec (.of k))] [X.IsCurveOver k] [IsRegular X]
  [Y.Over (Spec (.of k))] [Y.IsCurveOver k] [IsRegular Y]
  (f : X ⟶ Y) [IsDominant f] [IsFinite f] [f.IsOver (Spec (.of k))]

variable (p : ℕ) [Fact p.Prime] [CharP k p] {s : Multiset ℕ}


theorem generalLoss_zero_of_tame (ht : HasTameIndices k f s) : generalLoss k f p 0 = 0 := by
  obtain ⟨hs, hh⟩ := tame_part k f p ht
  have hz := polynomial_zero (Tame.polynomial_one hs) hh
  rw [generalLoss, Pi.add_apply, hz, zero_add, inseparableLoss]
  split
  · rfl
  simp [LayerTerm.corrected, LayerTerm.loss_zero]

theorem even_presentation (ht : HasTameIndices k f s) :
    let H := separablePart k f + separablePart k f
    let S := evenSum (generalLoss k f p)
    Tame.Presentation p S H (S - H) (s + s) := by
  obtain ⟨ha, _, ho⟩ := separablePart_properties k f
  exact (general_presentation k f p ht).even (linear_of_higherOdd ha ho)

variable (l : Type v) [Field l] [CharP l p] {U V : Scheme.{v}}
  [U.Over (Spec (.of l))] [U.IsCurveOver l] [IsRegular U]
  [V.Over (Spec (.of l))] [V.IsCurveOver l] [IsRegular V]
  (g : U ⟶ V) [IsDominant g] [IsFinite g] [g.IsOver (Spec (.of l))]
  {t : Multiset ℕ} (ht : HasTameIndices k f s) (jt : HasTameIndices l g t)

include ht jt

/-- The even derivatives alone determine the separable loss and weighted tame indices. -/
theorem theoremC_even (obs : SameEven (generalLoss k f p) (generalLoss l g p)) :
    separablePart k f = separablePart l g ∧ s = t := by
  have he := obs.sum_eq (generalLoss_analytic k f p) (generalLoss_analytic l g p)
    ((generalLoss_zero_of_tame k f p ht).trans (generalLoss_zero_of_tame l g p jt).symm)
  have h := even_presentation k f p ht
  dsimp only at h
  rw [he] at h
  obtain ⟨hh, _, hs⟩ := Tame.recover (Fact.out : p.Prime).one_lt h
    (even_presentation l g p jt)
  constructor
  · funext x
    have hx := congrFun hh x
    simp only [Pi.add_apply] at hx
    linarith
  · apply Multiset.ext.mpr
    intro i
    have hi := congrArg (Multiset.count i) hs
    simp only [Multiset.count_add] at hi
    omega

end Ramification.Curve
