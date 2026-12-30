/-
Copyright (c) 2026 The Ramification contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Ramification contributors
-/
module

public import Ramification.FourTable

/-! # Choosing the marked constants -/

@[expose] public section
noncomputable section

open TauCeti TauCeti.Place IntermediateField

universe u

namespace Ramification.Four

variable {k : Type u} [Field k]


theorem product_value {K : Type u} [Field K] [Algebra k K] (T : Finset k) (b : k) :
    evalProduct (extend K T) (algebraMap k K b) = algebraMap k K (evalProduct T b) := by
  simp [evalProduct, extend, Finset.prod_map, map_prod]

theorem plus_constant (b : k) (x : RatFunc k) :
    x ^ 2 + (RatFunc.X + algebraMap k (RatFunc k) b) ≠ 0 := by
  intro he
  apply Curves.Infinity.not_power (n := 1) (p := 2) _ (by decide) x
    (eq_neg_of_add_eq_zero_left he)
  change (-(RatFunc.X + RatFunc.C b)).intDegree = _
  rw [RatFunc.intDegree_neg, Curves.Infinity.dominant_add _ _] <;>
    simp [RatFunc.intDegree_X, RatFunc.intDegree_C]

open Classical in
theorem marks [IsAlgClosed k] {S T : Finset k} (hd : Disjoint S T) :
    Marks RatFunc.X (extend (RatFunc k) S) (extend (RatFunc k) T) := by
  constructor
  · apply Finset.disjoint_left.mpr
    intro b hb ht
    obtain ⟨c, hc, rfl⟩ := Finset.mem_map.mp hb
    exact Finset.disjoint_left.mp hd hc (by simpa [extend] using ht)
  · intro b hb
    obtain ⟨c, _, rfl⟩ := Finset.mem_map.mp hb
    exact split_value S c
  · intro b hb d
    rw [extend, extend, ← Finset.map_union] at hb
    obtain ⟨c, _, rfl⟩ := Finset.mem_map.mp hb
    simp only [Function.Embedding.coeFn_mk, product_value, ← map_pow, ← map_mul]
    exact plus_constant _ d

end Ramification.Four
