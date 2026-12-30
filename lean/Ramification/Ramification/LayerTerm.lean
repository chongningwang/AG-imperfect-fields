/-
Copyright (c) 2026 The Ramification contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Ramification contributors
-/
module

public import Ramification.LayerLoss

/-! # Finite sums of weighted layer losses -/

@[expose] public section
noncomputable section

open Module IsLocalRing PowerSeries

namespace Ramification

open Polynomial

structure LayerTerm (q : ℕ) where
  loss : ℝ → ℝ
  polynomial : ℚ[X]
  colength : ℕ
  constant_pos : 0 < polynomial.coeff 0
  normalized : polynomial.eval 1 = 1
  identity : ∀ x : ℝ, atExp polynomial (q * x) = Real.exp (-loss x)
  slope : HasDerivAt loss (colength : ℝ) 0

namespace LayerTerm

variable {q : ℕ}

def empty (q : ℕ) : LayerTerm q where
  loss := 0
  polynomial := 1
  colength := 0
  constant_pos := by simp
  normalized := by simp
  identity := by simp [atExp]
  slope := by simp

def sum {ι : Type*} (s : Finset ι) (a : ι → LayerTerm q) : LayerTerm q where
  loss x := ∑ i ∈ s, (a i).loss x
  polynomial := ∏ i ∈ s, (a i).polynomial
  colength := ∑ i ∈ s, (a i).colength
  constant_pos := by
    rw [coeff_zero_eq_eval_zero, eval_prod]
    exact Finset.prod_pos fun i _ ↦ by rw [← coeff_zero_eq_eval_zero]; exact (a i).constant_pos
  normalized := by rw [eval_prod]; exact Finset.prod_eq_one fun i _ ↦ (a i).normalized
  identity x := by
    rw [atExp, eval₂_finsetProd, ← Finset.sum_neg_distrib, Real.exp_sum]
    exact Finset.prod_congr rfl fun i _ ↦ (a i).identity x
  slope := by
    rw [Nat.cast_sum]
    exact HasDerivAt.fun_sum (A := fun i ↦ (a i).loss) fun i _ ↦ (a i).slope

theorem linear (a : LayerTerm q) (hq : 0 < q) :
    LinearPolynomial a.loss 0 (expand ℚ q a.polynomial) := by
  refine ⟨by rw [Tame.expand_constant hq]; exact a.constant_pos.ne', fun x ↦ ?_⟩
  rw [atExp_expand, a.identity, zero_mul, zero_sub]

theorem loss_zero (a : LayerTerm q) : a.loss 0 = 0 := by
  have h := a.identity 0
  rw [atExp, mul_zero, neg_zero, Real.exp_zero, ← map_one (algebraMap ℚ ℝ),
    ← eval_map, eval_map_apply, a.normalized, map_one] at h
  rw [← Real.exp_zero] at h
  exact neg_eq_zero.mp (Real.exp_injective h.symm)

end LayerTerm

end Ramification

namespace Ramification.Normalization

variable {k B E : Type*} [Field k] [CommRing B] [IsDomain B] [IsDiscreteValuationRing B]
  [Algebra k B] [AddCommGroup E] [Module B E] [Module k E] [IsScalarTower k B E]
  {A : Subalgebra k B} {q : ℕ}

namespace Layer

variable (G : Layer A E) (p : Parameter A q)

variable [FiniteDimensional k (B ⧸ A.toSubmodule)]
  [FiniteDimensional k (ResidueField B)] [Free B E] [Module.Finite B E] [Nontrivial E]

omit [IsScalarTower k B E] in
theorem factor_pos : 0 < (smithFactor (G.polynomial p)).coeff 0 := by
  rw [smithFactor_coeff]
  have := G.polynomial_constant p
  have := G.polynomial_one_pos p
  positivity

def term : Ramification.LayerTerm q where
  loss := G.weighted p
  polynomial := smithFactor (G.polynomial p) ^ (finrank k (ResidueField B) * finrank B E)
  colength := finrank k (E ⧸ G.toSubmodule)
  constant_pos := by
    rw [Polynomial.coeff_zero_eq_eval_zero, Polynomial.eval_pow,
      ← Polynomial.coeff_zero_eq_eval_zero]
    exact pow_pos (G.factor_pos p) _
  normalized := by rw [Polynomial.eval_pow, smithFactor_one (G.polynomial_one_pos p), one_pow]
  identity x := by
    rw [weighted, ← mul_neg, Real.exp_natCast_mul, atExp, Polynomial.eval₂_pow]
    exact congrArg (· ^ (finrank k (ResidueField B) * finrank B E)) (G.factor_loss p x)
  slope := G.weighted_slope p

theorem term_eq (p' : Parameter A q) : G.term p = G.term p' := by
  have h : G.weighted p = G.weighted p' := by
    funext x
    rw [weighted, weighted, G.loss_eq p p']
  unfold term
  simp only [h, G.polynomial_eq p p']

end Layer

end Ramification.Normalization
