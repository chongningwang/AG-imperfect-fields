/-
Copyright (c) 2026 The Curves contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Curves contributors
-/
module

public import Curves.RiemannHurwitz

/-! # Detecting the support of the different from a sharp degree bound -/

@[expose] public section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry Module MonoidalCategory
open AlgebraicGeometry.Scheme.Modules

namespace Curves.Cover

theorem weighted_support {ι : Type*} (w d : ι → ℕ) (hw : ∀ i, 0 < w i)
    (hf : (Function.support d).Finite) (s : Finset ι)
    (he : ∑ᶠ i, (w i : ℤ) * d i = ∑ i ∈ s, (d i : ℤ)) :
    Function.support d ⊆ s ∧ ∀ i ∈ s, d i ≠ 0 → w i = 1 := by
  classical
  let t := hf.toFinset ∪ s
  have ht : Function.support d ⊆ t :=
    fun i hi ↦ Finset.mem_union_left _ (hf.mem_toFinset.mpr hi)
  have hs : s ⊆ t := Finset.subset_union_right
  rw [finsum_eq_sum_of_support_subset _ (s := t) (by
    intro i hi
    exact ht (show d i ≠ 0 from fun h ↦ hi (by simp [h])))] at he
  have hl (i : ι) (_ : i ∈ t) : (if i ∈ s then (d i : ℤ) else 0) ≤ (w i : ℤ) * d i := by
    split
    · exact le_mul_of_one_le_left (by positivity) (by exact_mod_cast hw i)
    · positivity
  have h := (Finset.sum_eq_sum_iff_of_le hl).mp (by
    rw [Finset.sum_ite_mem, Finset.inter_eq_right.mpr hs, he])
  constructor
  · intro i hi
    by_contra hn
    have hz := h i (ht hi)
    change i ∉ s at hn
    rw [ite_eq_right hn] at hz
    have h0 : 0 < d i := Nat.pos_of_ne_zero hi
    have := hw i
    exact (by positivity : 0 < (w i : ℤ) * d i).ne hz
  · intro i hi hn
    have hz := h i (hs hi)
    rw [ite_eq_left hi] at hz
    have heq : (w i : ℤ) = 1 := mul_right_cancel₀ (by exact_mod_cast hn : (d i : ℤ) ≠ 0)
      (by rw [one_mul, ← hz])
    exact_mod_cast heq

end Curves.Cover
