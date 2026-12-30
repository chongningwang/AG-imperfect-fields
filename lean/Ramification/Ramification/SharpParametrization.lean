/-
Copyright (c) 2026 The Ramification contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Ramification contributors
-/
module

public import Ramification.SharpGenus
public import Curves.CompositumGenerators
public import TauCeti.FieldTheory.FunctionField.RiemannRoch.Equiv
import TauCeti.FieldTheory.FunctionField.RiemannRoch.RatFunc

/-! # Rationality of the first field over enlarged constants -/

@[expose] public section
noncomputable section

open IntermediateField TauCeti
open scoped TensorProduct

universe u

namespace Ramification.Sharp

variable {k : Type u} [Field k] {p e : ℕ} [Fact p.Prime] [CharP k p]

variable {E : Type u} [Field E] [Algebra k E]

theorem parametrization {x y : E} {b : k} (he : 0 < e) (ht : Transcendental k x)
    (hy : y ^ p = algebraMap k E (b ^ p) + x ^ (p ^ e + 1)) :
    ∃ t : E, t ^ p = x ∧ y = algebraMap k E b + t ^ (p ^ e + 1) := by
  have : CharP E p := charP_of_injective_algebraMap (algebraMap k E).injective p
  let t := (y - algebraMap k E b) / x ^ (p ^ (e - 1))
  have hm : p ^ (e - 1) * p = p ^ e := by rw [← pow_succ, Nat.sub_add_cancel he]
  have h : t ^ p = x := by
    unfold t
    rw [div_pow, sub_pow_char, hy, map_pow, add_sub_cancel_left, ← pow_mul, hm,
      div_eq_iff (pow_ne_zero _ ht.ne_zero), pow_succ']
  refine ⟨t, h, ?_⟩
  rw [pow_succ', ← hm, mul_comm _ p, pow_mul, h]
  exact (eq_add_of_sub_eq' (div_mul_cancel₀ (y - algebraMap k E b)
    (pow_ne_zero (p ^ (e - 1)) ht.ne_zero)).symm)

theorem rational_first {x y : E} {b : k} (he : 0 < e) (ht : Transcendental k x)
    (hy : y ^ p = algebraMap k E (b ^ p) + x ^ (p ^ e + 1)) (hg : adjoin k {x, y} = ⊤) :
    genus k E = 0 := by
  obtain ⟨t, rfl, hy'⟩ := parametrization he ht hy
  have ht' : Transcendental k t := fun ha ↦ ht (ha.pow p)
  have hg' : adjoin k {t} = ⊤ := by
    apply top_unique
    rw [← hg]
    have h : t ∈ adjoin k {t} := subset_adjoin _ _ (Set.mem_singleton _)
    refine adjoin_le_iff.mpr (Set.insert_subset_iff.mpr
      ⟨pow_mem h _, Set.singleton_subset_iff.mpr ?_⟩)
    rw [hy']
    exact (adjoin k {t}).add_mem ((adjoin k {t}).algebraMap_mem _) (pow_mem h _)
  obtain ⟨i, _⟩ := coordinate_equiv ht' hg'
  exact (genus_eq_of_ringEquiv (RingEquiv.refl k) i.toRingEquiv i.commutes).trans
    (genus_ratFunc k)

end Ramification.Sharp
