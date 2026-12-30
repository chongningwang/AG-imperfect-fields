/-
Copyright (c) 2026 The Ramification contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Ramification contributors
-/
module

public import Ramification.SharpTower

/-! # Equations of the two source fields at the sharp modulus -/

@[expose] public section
noncomputable section

open IntermediateField Module

universe u

namespace Ramification.Sharp

variable {k E : Type u} [Field k] [Field E] [Algebra k E] [Algebra (RatFunc k) E]
  [IsScalarTower k (RatFunc k) E] {p e : ℕ} [Fact p.Prime] [CharP k p]

def First (a : k) (p e : ℕ) (E : Type u) [Field E] [Algebra k E] [Algebra (RatFunc k) E] :
    Prop :=
  ∃ x y z : E, y ^ p = algebraMap k E a + x ^ (p ^ e + 1) ∧
    z = x ^ (p ^ (e - 1)) ∧ z ^ p - z = algebraMap (RatFunc k) E RatFunc.X ∧
    adjoin (RatFunc k) {z, y} = ⊤

def Second (k : Type u) [Field k] (p e : ℕ) (E : Type u) [Field E]
    [Algebra (RatFunc k) E] : Prop :=
  ∃ u w : E, w ^ p - w = u + (u ^ (p ^ e - 1))⁻¹ ∧
    u ^ (p ^ e) = algebraMap (RatFunc k) E RatFunc.X ∧
    adjoin (RatFunc k) {w ^ (p ^ e), u} = ⊤

omit [IsScalarTower k (RatFunc k) E] in
theorem first_coordinates (a : k) (he : 0 < e) {z y : E}
    (hz : z ^ p - z = algebraMap (RatFunc k) E RatFunc.X)
    (hy : y ^ p ^ e = algebraMap k E (a ^ p ^ (e - 1)) + z ^ (p ^ e + 1))
    (hg : adjoin (RatFunc k) {z, y} = ⊤) : First a p e E := by
  have : CharP E p := charP_of_injective_algebraMap (algebraMap k E).injective p
  have h0 : z ≠ 0 := by
    intro h
    rw [h, zero_pow (Fact.out : p.Prime).ne_zero, sub_zero] at hz
    exact RatFunc.X_ne_zero ((algebraMap (RatFunc k) E).injective (by rw [map_zero, hz]))
  let x := (y ^ p - algebraMap k E a) / z ^ p
  have hm : p * p ^ (e - 1) = p ^ e := by
    rw [← pow_succ', Nat.sub_add_cancel he]
  have hx : x ^ p ^ (e - 1) = z := by
    unfold x
    rw [div_pow, sub_pow_char_pow, ← pow_mul, hm, hy, map_pow, add_sub_cancel_left]
    rw [← pow_mul, hm, div_eq_iff (pow_ne_zero _ h0), pow_succ']
  refine ⟨x, y, z, ?_, hx.symm, hz, hg⟩
  have hxq : x ^ p ^ e = z ^ p := by rw [← hx, ← pow_mul, mul_comm _ p, hm]
  rw [pow_succ, hxq, show z ^ p * x = y ^ p - algebraMap k E a from
    mul_div_cancel₀ _ (pow_ne_zero _ h0), add_sub_cancel]

theorem frobenius_lift [CharP E p] (e : ℕ) {z r : E} (hz : z ^ p - z = r ^ p ^ e) :
    ∃ w : E, w ^ p - w = r ∧ w ^ p ^ e = z := by
  induction e generalizing z with
  | zero => exact ⟨z, by simpa using hz, by simp⟩
  | succ e ih =>
    have h : (z - r ^ p ^ e) ^ p = z := by
      rw [sub_pow_char, ← pow_mul, ← pow_succ, ← hz, sub_sub_cancel]
    obtain ⟨w, hw, he⟩ := ih (z := z - r ^ p ^ e) (by rw [h, sub_sub_cancel])
    exact ⟨w, hw, by rw [pow_succ, pow_mul, he, h]⟩

omit [Algebra k E] [IsScalarTower k (RatFunc k) E] in
theorem second_coordinates {z u : E}
    (hz : z ^ p - z = algebraMap (RatFunc k) E
      (RatFunc.X + (RatFunc.X ^ (p ^ e - 1))⁻¹))
    (hu : u ^ p ^ e = algebraMap (RatFunc k) E RatFunc.X)
    (hg : adjoin (RatFunc k) {z, u} = ⊤) : Second k p e E := by
  have : CharP E p := charP_of_injective_algebraMap (algebraMap (RatFunc k) E).injective p
  have he : z ^ p - z = (u + (u ^ (p ^ e - 1))⁻¹) ^ p ^ e := by
    rw [hz, map_add, map_inv₀, map_pow, add_pow_char_pow, inv_pow,
      ← pow_mul, mul_comm (p ^ e - 1), pow_mul, hu]
  obtain ⟨w, hw, hw'⟩ := frobenius_lift e he
  exact ⟨u, w, hw, hu, by rw [hw', hg]⟩

end Ramification.Sharp
