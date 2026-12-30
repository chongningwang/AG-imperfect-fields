/-
Copyright (c) 2026 The Ramification contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Ramification contributors
-/
module

public import Ramification.BlockSigns

/-! # Signs for a sum of geometric blocks -/

@[expose] public section
noncomputable section

open Real Finset

namespace Ramification.EvenSigns

theorem geometric_zero (b : ℕ) : geometric b 0 = b := by simp [geometric]

theorem scale_zero (b : ℕ) : (fun x : ℝ ↦ block b (0 * x)) = 0 := by
  funext x
  simp [block, geometric_zero]

theorem one_zero (c : ℝ) : (fun x : ℝ ↦ block 1 (c * x)) = 0 := by
  funext x
  simp [block, geometric]

theorem strict_or_zero {b : ℕ} (hb : 0 < b) (c : ℕ) (r : ℕ) (hr : 0 < r) :
    (fun x : ℝ ↦ block b (c * x)) = 0 ∨
      0 < (-1 : ℝ) ^ r * iteratedDeriv (2 * r) (fun x ↦ block b (c * x)) 0 := by
  by_cases h : b = 1
  · exact Or.inl (h.symm ▸ one_zero _)
  by_cases hc : c = 0
  · subst c
    left
    simpa only [Nat.cast_zero] using scale_zero b
  exact Or.inr (scaled_sign (by omega) (by positivity) _ hr)

theorem sum_sign {ι : Type*} (S : Finset ι) (b c : ι → ℕ) (hb : ∀ i ∈ S, 0 < b i)
    (hn : (fun x : ℝ ↦ ∑ i ∈ S, block (b i) (c i * x)) ≠ 0) (r : ℕ) (hr : 0 < r) :
    0 < (-1 : ℝ) ^ r * iteratedDeriv (2 * r)
      (fun x : ℝ ↦ ∑ i ∈ S, block (b i) (c i * x)) 0 := by
  let f (i : ι) (x : ℝ) := block (b i) (c i * x)
  have he : ∃ i ∈ S, f i ≠ 0 := by
    by_contra! h
    apply hn
    funext x
    exact sum_eq_zero fun i hi ↦ congrFun (h i hi) x
  obtain ⟨j, hj, hj'⟩ := he
  rw [iteratedDeriv_fun_sum (f := f)
    (fun i hi ↦ (smooth_scaled (hb i hi) (c i) _).contDiffAt), mul_sum]
  refine sum_pos' ?_ ⟨j, hj, (strict_or_zero (hb j hj) (c j) r hr).resolve_left hj'⟩
  intro i hi
  rcases strict_or_zero (hb i hi) (c i) r hr with h | h
  · change f i = 0 at h
    simp [h]
  exact h.le

end Ramification.EvenSigns
