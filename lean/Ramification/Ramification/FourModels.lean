/-
Copyright (c) 2026 The Ramification contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Ramification contributors
-/
module

public import Ramification.FourGenus

/-! # Regular degree-four covers with prescribed simple poles -/

@[expose] public section
noncomputable section

open TauCeti TauCeti.Place IntermediateField

universe u

namespace Ramification.Four

variable {k : Type u} [Field k]

open Sharp Curves.Infinity

def product (T : Finset k) : RatFunc k := ∏ b ∈ T, (RatFunc.X - RatFunc.C b)

def radicand (a : k) (T : Finset k) : RatFunc k :=
  RatFunc.C a + RatFunc.X * product T ^ 2

theorem product_ne (T : Finset k) : product T ≠ 0 :=
  Finset.prod_ne_zero_iff.mpr fun b _ ↦ RatFunc.X_sub_C_ne_zero b

theorem product_degree (T : Finset k) : (product T).intDegree = T.card := by
  classical
  induction T using Finset.induction_on with
  | empty => simp [product]
  | @insert b T hb ih =>
    have h := term_infty b
    rw [term, ord_inv, ord_infty, neg_neg] at h
    rw [show product (insert b T) = (RatFunc.X - RatFunc.C b) * product T by
      rw [product, Finset.prod_insert hb, product], RatFunc.intDegree_mul
        (RatFunc.X_sub_C_ne_zero b) (product_ne T), h, ih, Finset.card_insert_of_notMem hb,
      Nat.cast_add, Nat.cast_one, add_comm]

theorem radicand_degree (a : k) (T : Finset k) :
    (radicand a T).intDegree = ↑(2 * T.card + 1 : ℕ) := by
  have h : (RatFunc.X * product T ^ 2).intDegree = ↑(2 * T.card + 1 : ℕ) := by
    rw [RatFunc.intDegree_mul RatFunc.X_ne_zero (pow_ne_zero _ (product_ne T)),
      degree_pow, product_degree, RatFunc.intDegree_X, Nat.cast_add, Nat.cast_mul,
      Nat.cast_one, add_comm]
  rw [radicand, add_comm, dominant_add _ _, h]
  · rw [h, RatFunc.intDegree_C]; positivity
  · rw [h]; positivity

theorem nonsquare (a : k) (T : Finset k) (x : RatFunc k) : x ^ 2 ≠ radicand a T :=
  not_power (radicand_degree a T) (by omega) x

def Equations (a : k) (S T : Finset k) (E : Type u) [Field E] [Algebra (RatFunc k) E] : Prop :=
  ∃ z y : E, z ^ 2 - z = algebraMap (RatFunc k) E (rhs S) ∧
    y ^ 2 = algebraMap (RatFunc k) E (radicand a T) ∧ adjoin (RatFunc k) {z, y} = ⊤

variable [CharP k 2]

theorem models (a : k) (S T : Finset k) : ∃ s : Source k 2 1, Equations a S T s.E := by
  obtain ⟨K, _, _, _, _, _, _, z, hz, hg, hd⟩ := artin_field (rhs_degree S) 2
  obtain ⟨E, _, _, _, _, _, _, _, _, y, hy, hy', hs, hi⟩ :=
    radical_field (k := k) (K := K) (Curves.Radical.persists (nonsquare a T)) 1
  rw [pow_one, ← IsScalarTower.algebraMap_apply] at hy
  refine ⟨⟨E, hs.trans hd, hi⟩, algebraMap K E z, y, ?_, hy, tower_generators hg hy'⟩
  rw [← map_pow, ← map_sub, hz, ← IsScalarTower.algebraMap_apply]

end Ramification.Four
