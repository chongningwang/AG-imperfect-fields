/-
Copyright (c) 2026 The Ramification contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Ramification contributors
-/
module

public import Ramification.BranchPolynomial
public import Ramification.SeparableSymmetry
public import Ramification.DeltaRecovery

/-! # Polynomial presentation of the normalization loss and the odd quotient -/

@[expose] public section
noncomputable section

open CategoryTheory MonoidalCategory AlgebraicGeometry TauCeti.AlgebraicGeometry
open AlgebraicGeometry.Scheme.Modules Curves.Modification Module IsLocalRing

universe u

namespace Ramification.Curve

variable (k : Type u) [Field k] {V W : Scheme.{u}}
  [V.Over (Spec (.of k))] [V.IsCurveOver k] [IsRegular V]
  [W.Over (Spec (.of k))] [W.IsCurveOver k]
  (ν : V ⟶ W) [IsFinite ν] [IsModification ν] [ν.IsOver (Spec (.of k))]
  (q : ℕ) (hi : Function.Injective ν) (hq : 0 < q) (hp : StalkPowers ν q)

open Polynomial

theorem localSmith_pos (x : closedPoints V) : 0 < (localSmith k ν q hi hq hp x).eval 1 := by
  have := Curves.finite_residueField k x
  rw [localSmith_one]
  exact mul_pos hq finrank_pos

def normalizationPolynomial : ℚ[X] :=
  ∏ x ∈ (completedDelta_finite_support ν k hi).toFinset,
    smithFactor (localSmith k ν q hi hq hp x) ^ finrank k (V.residueField x.val)

theorem normalizationPolynomial_one :
    (normalizationPolynomial k ν q hi hq hp).eval 1 = 1 := by
  rw [normalizationPolynomial, eval_prod]
  exact Finset.prod_eq_one fun x _ ↦ by
    rw [eval_pow, smithFactor_one (localSmith_pos k ν q hi hq hp x), one_pow]

theorem normalizationPolynomial_degree :
    (normalizationPolynomial k ν q hi hq hp).natDegree = conductorSum k ν q hi := by
  rw [normalizationPolynomial, natDegree_prod, conductorSum]
  · refine Finset.sum_congr rfl fun x _ ↦ ?_
    rw [natDegree_pow, smithFactor_degree (localSmith_pos k ν q hi hq hp x), localSmith_degree]
  · intro x _
    apply pow_ne_zero
    intro he
    have h := smithFactor_one (localSmith_pos k ν q hi hq hp x)
    rw [he, eval_zero] at h
    exact zero_ne_one h

theorem normalizationPolynomial_loss (t : ℝ) :
    atExp (normalizationPolynomial k ν q hi hq hp) (q * t) =
      Real.exp (-normalizationLoss ν q k hi hq hp t) := by
  rw [normalizationPolynomial, atExp, eval₂_finsetProd, normalizationLoss_eq_sum,
    ← Finset.sum_neg_distrib, Real.exp_sum]
  refine Finset.prod_congr rfl fun x _ ↦ ?_
  rw [eval₂_pow]
  symm
  rw [← mul_neg, Real.exp_natCast_mul]
  symm
  exact congrArg (· ^ finrank k (V.residueField x.val)) (localSmith_loss k ν q hi hq hp x t)

theorem normalizationPolynomial_residue :
    HasResidue (normalizationLoss ν q k hi hq hp)
      ((normalizationPolynomial k ν q hi hq hp).natDegree * (q : ℝ) -
        2 * deriv (normalizationLoss ν q k hi hq hp) 0) := by
  rw [normalizationPolynomial_degree, deltaSum_slope k, mul_comm _ (q : ℝ)]
  exact normalizationLoss_formula k ν q hi hq hp

theorem normalizationPolynomial_unique {P : ℚ[X]}
    (hP : ∀ t, atExp P (q * t) = Real.exp (-normalizationLoss ν q k hi hq hp t)) :
    P = normalizationPolynomial k ν q hi hq hp := by
  apply atExp_injective
  funext t
  have ht := (hP (t / q)).trans (normalizationPolynomial_loss k ν q hi hq hp (t / q)).symm
  rwa [mul_div_cancel₀ _ (by exact_mod_cast hq.ne' : (q : ℝ) ≠ 0)] at ht

variable {Y : Scheme.{u}} [Y.Over (Spec (.of k))] [Y.IsCurveOver k] [IsRegular Y]
  (f : V ⟶ Y) [IsFinite f] [IsDominant f] [f.IsOver (Spec (.of k))] (hs : Curves.Cover.Separable f)

theorem tensor_rational (t : ℝ) :
    let P := expand ℚ q (normalizationPolynomial k ν q hi hq hp)
    oddQuotient (tensorLoss k f hs ν q hi hq hp) t * atExp P.reverse t =
      Real.exp (-(((q : ℝ) * conductorSum k ν q hi - 2 * deltaSum k ν hi) * t)) * atExp P t := by
  intro P
  rw [tensor_quotient]
  apply oddQuotient_formula
  · intro x
    rw [atExp_expand, normalizationPolynomial_loss]
  · rw [natDegree_expand, normalizationPolynomial_degree, deltaSum_slope k, Nat.cast_mul,
      mul_comm (conductorSum k ν q hi : ℝ)]

theorem tensor_geometric {p e : ℕ} (he : q = p ^ e) {S : Multiset ℚ[X]}
    (hS : ∀ P ∈ S, IsDeltaFactor p P) (h : S.prod = normalizationPolynomial k ν q hi hq hp) :
    GeometricFactors p e (tensorLoss k f hs ν q hi hq hp) (normalizationLoss ν q k hi hq hp) S := by
  refine ⟨hS, tensorLoss_analytic k f ν q hi hq hp hs, tensor_sameOdd k f hs ν q hi hq hp,
    normalizationLoss_analytic k ν q hi hq hp, ?_, ?_⟩
  · intro t
    rw [h, ← Nat.cast_pow, ← he, normalizationPolynomial_loss]
  · rw [h, ← Nat.cast_pow, ← he]
    exact normalizationPolynomial_residue k ν q hi hq hp

theorem tensor_bivariate (t u : ℝ) :
    separableLoss k f hs t + normalizationLoss ν q k hi hq hp u =
      tensorLoss k f hs ν q hi hq hp t - normalizationLoss ν q k hi hq hp t +
        normalizationLoss ν q k hi hq hp u := by
  rw [tensorLoss_eq_factorLoss, factorLoss_eq_add, Pi.add_apply, add_sub_cancel_right]

theorem tensor_recovery {p e d : ℕ} (hprime : 1 < p) (he : q = p ^ e)
    {S T : Multiset ℚ[X]} (hS : ∀ P ∈ S, IsDeltaFactor p P)
    (h : S.prod = normalizationPolynomial k ν q hi hq hp) {g b : ℝ → ℝ}
    (hg : GeometricFactors p d g b T) (obs : SameHigherOdd (tensorLoss k f hs ν q hi hq hp) g) :
    normalizationLoss ν q k hi hq hp = b ∧ deltaValues q S = deltaValues (p ^ d) T ∧
      (S ≠ 0 → e = d) ∧
      ∀ t u, separableLoss k f hs t + normalizationLoss ν q k hi hq hp u =
        tensorLoss k f hs ν q hi hq hp t - b t + b u := by
  obtain ⟨hb, hv, hd⟩ := (tensor_geometric k ν q hi hq hp f hs he hS h).recover hg hprime obs
  exact ⟨hb, by rw [he]; exact hv, hd, fun t u ↦ by
    rw [← hb, tensor_bivariate]⟩

end Ramification.Curve
