/-
Copyright (c) 2026 The Ramification contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Ramification contributors
-/
module

public import Ramification.TameLocalLoss
public import Ramification.BranchProducts

/-! # Residue-weighted ramification indices of a tame cover -/

@[expose] public section
noncomputable section

open CategoryTheory MonoidalCategory AlgebraicGeometry TauCeti.AlgebraicGeometry
open AlgebraicGeometry.Scheme.Modules Curves.Cover Module

universe u

namespace Ramification

theorem count_copies {ι α : Type*} [DecidableEq α] (s : Finset ι) (w : ι → ℕ)
    (a : ι → α) (m : α) :
    (copies s w a).count m = ∑ i ∈ s, if a i = m then w i else 0 := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [copies]
  | @insert i s hi ih =>
    unfold copies at *
    rw [Finset.sum_insert hi, Finset.sum_insert hi, Multiset.count_add, ih]
    simp [Multiset.count_replicate, eq_comm]

end Ramification

namespace Ramification.Curve

variable (k : Type u) [Field k] {X Y : Scheme.{u}}
  [X.Over (Spec (.of k))] [X.IsCurveOver k] [IsNormalScheme X]
  [Y.Over (Spec (.of k))] [Y.IsCurveOver k] [∀ y : Y, IsRegularLocalRing (Y.presheaf.stalk y)]
  (f : X ⟶ Y) [IsDominant f] [IsFinite f] [f.IsOver (Spec (.of k))] (hs : Separable f)

def separableIndices : Multiset ℕ :=
  copies (differentExponent_finite_support k f hs).toFinset
    (fun x ↦ finrank k (X.residueField x.val)) (ramificationIndex k f hs)

theorem count_separableIndices (m : ℕ) :
    (separableIndices k f hs).count m =
      ∑ x ∈ (differentExponent_finite_support k f hs).toFinset,
        if ramificationIndex k f hs x = m then finrank k (X.residueField x.val) else 0 :=
  count_copies _ _ _ _

variable (ht : IsTame k f hs)
include ht

theorem mem_separableIndices (m : ℕ) :
    m ∈ separableIndices k f hs ↔ 1 < m ∧ ∃ x, ramificationIndex k f hs x = m := by
  rw [separableIndices, mem_copies]
  constructor
  · rintro ⟨x, hx, _, rfl⟩
    exact ⟨(tameAt_ramified k f hs x (ht x)).mp
      ((differentExponent_finite_support k f hs).mem_toFinset.mp hx), x, rfl⟩
  · rintro ⟨hm, x, rfl⟩
    have := Curves.finite_residueField k x
    exact ⟨x, (differentExponent_finite_support k f hs).mem_toFinset.mpr
      ((tameAt_ramified k f hs x (ht x)).mpr hm), finrank_pos.ne', rfl⟩

theorem indices_tame (p : ℕ) [CharP k p] : Tame.indices p (separableIndices k f hs) := by
  intro m hm
  obtain ⟨h, x, rfl⟩ := (mem_separableIndices k f hs ht m).mp hm
  exact ⟨h, tameAt_not_dvd k f hs x p (ht x)⟩

open Polynomial

theorem separableIndices_loss (t : ℝ) :
    atExp (Tame.polynomial (separableIndices k f hs)) t = Real.exp (-separableLoss k f hs t) := by
  rw [Tame.polynomial, separableIndices, copies_map, copies_prod, atExp,
    eval₂_finsetProd, separableLoss_eq_sum, ← Finset.sum_neg_distrib, Real.exp_sum]
  refine Finset.prod_congr rfl fun x _ ↦ ?_
  rw [eval₂_pow, ← mul_neg, Real.exp_natCast_mul]
  exact congrArg (· ^ finrank k (X.residueField x.val)) (tame_local_loss k f hs x (ht x) t)

end Ramification.Curve
