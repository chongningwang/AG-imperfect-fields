/-
Copyright (c) 2026 The Ramification contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Ramification contributors
-/
module

public import Ramification.EightCompletion

/-! # The simple and double roots of the example in characteristic two -/

@[expose] public section
noncomputable section

open CategoryTheory AlgebraicGeometry TauCeti TauCeti.AlgebraicGeometry Module IsLocalRing
open Curves Curves.Cover Curves.Modification Ramification.Curve

universe u

namespace Ramification.Five

variable {k : Type u} [Field k]

open Four Place

def Q {B : Type*} [CommRing B] (b t : B) := t * (t - 1) * (t - b) ^ 2

def rad (a b : k) := RatFunc.C a + RatFunc.X * Q (RatFunc.C b) RatFunc.X ^ 2

theorem q_degree (b : k) : (Q (RatFunc.C b) RatFunc.X).intDegree = 4 := by
  have h (c : k) : (RatFunc.X - RatFunc.C c).intDegree = 1 := by
    have he := term_infty c
    rwa [term, ord_inv, ord_infty, neg_neg] at he
  have h1 : (RatFunc.X : RatFunc k) - 1 ≠ 0 := by simpa using RatFunc.X_sub_C_ne_zero (1 : k)
  rw [Q, RatFunc.intDegree_mul (mul_ne_zero RatFunc.X_ne_zero h1)
    (pow_ne_zero _ (RatFunc.X_sub_C_ne_zero b)),
    RatFunc.intDegree_mul RatFunc.X_ne_zero h1, Infinity.degree_pow, h,
    RatFunc.intDegree_X, show (RatFunc.X - 1 : RatFunc k).intDegree = 1 by simpa using h 1]
  norm_num

theorem q_ne (b : k) : Q (RatFunc.C b) RatFunc.X ≠ 0 := by
  intro h
  have he := q_degree b
  simp [h] at he

theorem rad_degree (a b : k) : (rad a b).intDegree = 9 := by
  have h : (RatFunc.X * Q (RatFunc.C b) RatFunc.X ^ 2).intDegree = 9 := by
    rw [RatFunc.intDegree_mul RatFunc.X_ne_zero (pow_ne_zero _ (q_ne b)), Infinity.degree_pow,
      q_degree, RatFunc.intDegree_X]
    norm_num
  rw [rad, add_comm, Infinity.dominant_add _ _, h]
  · rw [h, RatFunc.intDegree_C]; decide
  · rw [h]; decide

theorem roots {B : Type u} [CommRing B] [IsLocalRing B] [Algebra k B] {b c : k}
    (hb : b ≠ 0) (hb' : b ≠ 1) {t : B} (hn : ¬ IsUnit (t - algebraMap k B c))
    {d : ℕ} (hc : ((c = 0 ∨ c = 1) ∧ d = 1) ∨ (c = b ∧ d = 2)) :
    ∃ v : B, IsUnit v ∧ Q (algebraMap k B b) t = (t - algebraMap k B c) ^ d * v := by
  have h0 (h : (0 : k) ≠ c) : IsUnit t := by simpa using other_unit hn h
  have h1 (h : (1 : k) ≠ c) : IsUnit (t - 1) := by simpa using other_unit hn h
  unfold Q
  rcases hc with ⟨rfl | rfl, rfl⟩ | ⟨rfl, rfl⟩
  · refine ⟨_, (h1 one_ne_zero).mul ((other_unit hn hb).pow 2), ?_⟩
    simp [mul_assoc]
  · refine ⟨_, (h0 zero_ne_one).mul ((other_unit hn hb').pow 2), ?_⟩
    rw [map_one, pow_one]; ring
  · exact ⟨_, (h0 hb.symm).mul (h1 hb'.symm), mul_comm _ _⟩

variable {V W : Scheme.{u}} [V.Over (Spec (.of k))] [V.IsCurveOver k] [IsRegular V]
  [W.Over (Spec (.of k))] [W.IsCurveOver k]
  [Algebra (RatFunc k) V.functionField] [IsScalarTower k (RatFunc k) V.functionField]
  [FiniteDimensional (RatFunc k) V.functionField]
  (ν : V ⟶ W) [IsFinite ν] [IsModification ν] [ν.IsOver (Spec (.of k))]
  (hi : Function.Injective ν) (w : closedPoints V)
  (hd : finrank (RatFunc k) V.functionField = 1)

include hd

omit [IsScalarTower k (RatFunc k) V.functionField] in
theorem index_one : (pointPlace k w).ramificationIdx (RatFunc k) = 1 := by
  have := ramificationIdx_pos (RatFunc k) (pointPlace k w)
  have := ramificationIdx_le_finrank (RatFunc k) (pointPlace k w)
  omega

theorem rational (hr : (below k w).degree = 1) : finrank k (V.residueField w.val) = 1 := by
  have he := finrank_mul_degree_eq_relativeDegree_mul_degree_restrict k (RatFunc k) (pointPlace k w)
  rw [finrank_self, one_mul, pointPlace_degree, show _ = 1 from hr, mul_one] at he
  have := relativeDegree_le_finrank k (RatFunc k) (pointPlace k w)
  have := Curves.finite_residueField k w
  have := finrank_pos (R := k) (M := V.residueField w.val)
  omega

end Ramification.Five
