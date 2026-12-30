/-
Copyright (c) 2026 The Ramification contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Ramification contributors
-/
module

public import Ramification.EightLoss

/-! # Recovery from three odd derivatives alone -/

@[expose] public section
noncomputable section

open Polynomial Finset

namespace Ramification.Five


def observations (f : ℝ → ℝ) : Prop :=
  iteratedDeriv 3 f 0 = 132 ∧ iteratedDeriv 5 f 0 = -5520 ∧ iteratedDeriv 7 f 0 = 40992

theorem mix_deriv (x y z : ℝ) (n : ℕ) :
    iteratedDeriv n (mix x y z) 0 = x * iteratedDeriv n (ell 1) 0 +
      y * iteratedDeriv n (ell 2) 0 + z * iteratedDeriv n (ell 3) 0 := by
  have h (d c : ℝ) (hd : 0 < d) (hl : d < 8) :
      ContDiffAt ℝ n (fun t ↦ c * ell d t) 0 :=
    (analyticAt_const.mul (ell_analytic hd hl 0)).contDiffAt
  have h₁ := h 1 x (by norm_num) (by norm_num)
  have h₂ := h 2 y (by norm_num) (by norm_num)
  have h₃ := h 3 z (by norm_num) (by norm_num)
  unfold mix
  rw [iteratedDeriv_fun_add (h₁.add h₂) h₃, iteratedDeriv_fun_add h₁ h₂,
    iteratedDeriv_const_mul_field, iteratedDeriv_const_mul_field, iteratedDeriv_const_mul_field]

theorem mix_solution (x y z : ℝ) :
    observations (mix x y z) ↔ x = 2 ∧ y = 1 ∧ z = 0 := by
  obtain ⟨h₁, h₂, h₃⟩ := columns
  simp only [column, Prod.mk.injEq] at h₁ h₂ h₃
  rw [← solve_matrix]
  simp only [observations, mix_deriv, h₁.1, h₁.2.1, h₁.2.2, h₂.1, h₂.2.1, h₂.2.2,
    h₃.1, h₃.2.1, h₃.2.2]
  ring_nf

theorem recover {f a : ℝ → ℝ} {D : Multiset ℕ} (h : FiniteBranchData 2 3 f a D)
    (hb : ∀ d ∈ D, 0 < d ∧ 2 * d < 8) :
    observations f ↔ D = {1, 1, 2} := by
  have hm := loss_mix h hb
  obtain ⟨S, hs, _⟩ := h
  have he (r : ℕ) (hr : 1 ≤ r) := hs.sameOdd r hr
  unfold observations
  rw [show iteratedDeriv 3 f 0 = iteratedDeriv 3 a 0 from he 1 le_rfl,
    show iteratedDeriv 5 f 0 = iteratedDeriv 5 a 0 from he 2 (by decide),
    show iteratedDeriv 7 f 0 = iteratedDeriv 7 a 0 from he 3 (by decide), hm]
  refine (mix_solution _ _ _).trans ?_
  constructor
  · rintro ⟨h₁, h₂, h₃⟩
    norm_cast at h₁ h₂ h₃
    ext d
    by_cases hd : d = 1 ∨ d = 2 ∨ d = 3
    · rcases hd with rfl | rfl | rfl <;> norm_num [h₁, h₂, h₃, Multiset.count_cons]
    have hn : d ∉ D := fun h ↦ by have := hb d h; omega
    rw [Multiset.count_eq_zero.mpr hn, Multiset.count_eq_zero.mpr]
    simp
    omega
  · rintro rfl
    norm_num [Multiset.count_cons]


end Ramification.Five
