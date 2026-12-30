/-
Copyright (c) 2026 The Curves contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Curves contributors
-/
module

public import Ramification.Derivatives
public import Mathlib.Analysis.Analytic.Order
public import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas

/-! # Recovering the odd part of an analytic function (Theorem 2.4(2)) -/

@[expose] public section
noncomputable section

namespace Ramification

/-- All odd derivatives of order at least three vanish at the origin. -/
def HigherOddVanish (f : ℝ → ℝ) : Prop :=
  ∀ r : ℕ, 1 ≤ r → iteratedDeriv (2 * r + 1) f 0 = 0

variable {f : ℝ → ℝ} (hf : ∀ t, AnalyticAt ℝ f t)

private theorem linear_iter (c : ℝ) (i : ℕ) :
    iteratedDeriv i (fun x : ℝ ↦ c * x) 0 = c * (if i = 0 then 0 else if i = 1 then 1 else 0) :=
  (iteratedDeriv_const_mul_field (n := i) (x := 0) c id).trans (congrArg (c * ·) iteratedDeriv_id)

include hf

private theorem odd_part_deriv (k : ℕ) :
    iteratedDeriv k (fun t ↦ f t - f (-t)) 0 =
      (1 - (-1 : ℝ) ^ k) * iteratedDeriv k f 0 := by
  have hg : AnalyticAt ℝ (fun t ↦ f (-t)) 0 :=
    (hf _).fun_comp (f := fun t ↦ -t) (by fun_prop)
  rw [iteratedDeriv_fun_sub (hf 0).contDiffAt hg.contDiffAt, iteratedDeriv_comp_neg,
    neg_zero, smul_eq_mul, sub_mul, one_mul]

theorem higherOdd_of_linear {c : ℝ} (h : ∀ t, f t - f (-t) = c * t) : HigherOddVanish f := by
  intro r hr
  have he := odd_part_deriv hf (2 * r + 1)
  rw [funext h, linear_iter,
    ite_eq_right (by omega), ite_eq_right (by omega),
    Odd.neg_one_pow (show Odd (2 * r + 1) from ⟨r, rfl⟩)]
    at he
  linarith

theorem linear_of_higherOdd (h : HigherOddVanish f) (t : ℝ) :
    f t - f (-t) = 2 * deriv f 0 * t := by
  let F := fun x ↦ f x - f (-x) - 2 * deriv f 0 * x
  have hF : AnalyticOnNhd ℝ F Set.univ := by
    intro x _
    have hg : AnalyticAt ℝ (fun y ↦ f (-y)) x :=
      (hf _).fun_comp (f := fun y ↦ -y) (by fun_prop)
    exact ((hf x).fun_sub hg).fun_sub (by fun_prop)
  have hz : analyticOrderAt F 0 = ⊤ := by
    rw [ENat.eq_top_iff_forall_ge]
    intro n
    apply (natCast_le_analyticOrderAt_iff_iteratedDeriv_eq_zero (hF 0 trivial)).mpr
    intro i _
    have hg : AnalyticAt ℝ (fun y ↦ f (-y)) 0 :=
      (hf _).fun_comp (f := fun y ↦ -y) (by fun_prop)
    unfold F
    rw [iteratedDeriv_fun_sub ((hf 0).fun_sub hg).contDiffAt (by fun_prop),
      odd_part_deriv hf, linear_iter]
    by_cases hi : i = 1
    · subst i
      rw [iteratedDeriv_one]
      norm_num
    · rw [ite_eq_right hi, ite_self, mul_zero, sub_zero]
      rcases Nat.even_or_odd i with he | ⟨r, rfl⟩
      · rw [he.neg_one_pow, sub_self, zero_mul]
      · rw [h r (by omega), mul_zero]
  have he : F = fun _ ↦ 0 :=
    hF.eq_of_eventuallyEq (fun _ _ ↦ analyticAt_const) (analyticOrderAt_eq_top.mp hz)
  exact sub_eq_zero.mp (congrFun he t)

end Ramification
