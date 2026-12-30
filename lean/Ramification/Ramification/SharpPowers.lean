/-
Copyright (c) 2026 The Ramification contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Ramification contributors
-/
module

public import Ramification.SharpGenus
public import Curves.PowerGenerators
public import TauCeti.FieldTheory.FunctionField.RiemannRoch.Equiv
import TauCeti.FieldTheory.FunctionField.RiemannRoch.RatFunc

/-! # The relative power field of the first curve -/

@[expose] public section
noncomputable section

open IntermediateField TauCeti
open Curves

universe u

namespace Ramification.Sharp

variable {k : Type u} [Field k] {p e : ℕ} [Fact p.Prime] [CharP k p]

variable {E : Type u} [Field E] [Algebra k E]

theorem first_power_field {a : k} {x y : E} (he : 0 < e) (ht : Transcendental k x)
    (hy : y ^ p = algebraMap k E a + x ^ (p ^ e + 1)) (hg : adjoin k {x, y} = ⊤) :
    relativePowers k E (p ^ e) = adjoin k {x ^ p ^ (e - 1)} := by
  have : CharP E p := charP_of_injective_algebraMap (algebraMap k E).injective p
  let z := x ^ p ^ (e - 1)
  have hm : p * p ^ (e - 1) = p ^ e := by rw [← pow_succ', Nat.sub_add_cancel he]
  have hx : x ^ p ^ e = z ^ p := by unfold z; rw [← pow_mul, mul_comm, hm]
  have hy' : y ^ p ^ e = algebraMap k E (a ^ p ^ (e - 1)) + z ^ (p ^ e + 1) := by
    rw [← hm, pow_mul, hy, add_pow_char_pow, map_pow, ← pow_mul,
      mul_comm (p ^ e + 1), pow_mul, hm]
  rw [relativePowers_pair hg, hx, hy']
  let L := adjoin k {z}
  let M := adjoin k {z ^ p, algebraMap k E (a ^ p ^ (e - 1)) + z ^ (p ^ e + 1)}
  have hz : z ∈ L := mem_adjoin_simple_self k z
  apply le_antisymm
  · exact adjoin_le_iff.mpr (Set.insert_subset_iff.mpr ⟨pow_mem hz _,
      Set.singleton_subset_iff.mpr (L.add_mem (L.algebraMap_mem _) (pow_mem hz _))⟩)
  · have hp : z ^ p ∈ M := subset_adjoin _ _ (by simp)
    have hu : z ^ (p ^ e + 1) ∈ M := by
      have hb : algebraMap k E (a ^ p ^ (e - 1)) + z ^ (p ^ e + 1) ∈ M :=
        subset_adjoin _ _ (by simp)
      simpa only [add_sub_cancel_left] using M.sub_mem hb (M.algebraMap_mem (a ^ p ^ (e - 1)))
    have hq : z ^ p ^ e ∈ M := by rw [← hm, pow_mul]; exact pow_mem hp _
    apply adjoin_simple_le_iff.mpr
    have hd := M.div_mem hu hq
    rw [pow_succ', mul_div_cancel_right₀ _ (pow_ne_zero _ (pow_ne_zero _ ht.ne_zero))] at hd
    exact hd

end Ramification.Sharp
