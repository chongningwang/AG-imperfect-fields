/-
Copyright (c) 2026 The Ramification contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Ramification contributors
-/
module

public import Ramification.SlopeLimits
public import Ramification.OddRecovery

/-! # Limiting residues of finite sums of Smith losses -/

@[expose] public section
noncomputable section

open Filter Topology Module

namespace Ramification

namespace HasResidue

variable {f g : ℝ → ℝ} {r s : ℝ}

theorem add (h : HasResidue f r) (h' : HasResidue g s)
    (hf : Differentiable ℝ f) (hg : Differentiable ℝ g) : HasResidue (f + g) (r + s) := by
  have H : oddSlope (f + g) = oddSlope f + oddSlope g := by
    funext t
    simp only [oddSlope, deriv_add (hf _) (hg _), Pi.add_apply]
    ring
  unfold HasResidue
  rw [H]
  exact Tendsto.add h h'

theorem const_mul (h : HasResidue f r) (hf : Differentiable ℝ f) (c : ℝ) :
    HasResidue (fun t ↦ c * f t) (c * r) := by
  have H : oddSlope (fun t ↦ c * f t) = fun t ↦ c * oddSlope f t := by
    funext t
    simp only [oddSlope, deriv_const_mul _ (hf _)]
    ring
  unfold HasResidue
  rw [H]
  exact Tendsto.const_mul c h

theorem scale (h : HasResidue f r) (hf : Differentiable ℝ f) {c : ℝ} (hc : 0 < c) :
    HasResidue (fun t ↦ f (c * t)) (c * r) := by
  have hd (x : ℝ) : deriv (fun t ↦ f (c * t)) x = deriv f (c * x) * c := by
    simpa only [mul_one] using! ((hf _).hasDerivAt.comp x ((hasDerivAt_id' x).const_mul c)).deriv
  have H : oddSlope (fun t ↦ f (c * t)) = fun t ↦ c * oddSlope f (c * t) := by
    funext t
    simp only [oddSlope, hd, mul_neg, mul_zero]
    ring
  unfold HasResidue at *
  rw [H]
  exact (h.comp (tendsto_id.const_mul_atTop hc)).const_mul c

theorem sum {ι : Type*} (u : Finset ι) (F : ι → ℝ → ℝ) (R : ι → ℝ)
    (h : ∀ i, HasResidue (F i) (R i)) (hd : ∀ i, Differentiable ℝ (F i)) :
    HasResidue (fun t ↦ ∑ i ∈ u, F i t) (∑ i ∈ u, R i) := by
  classical
  induction u using Finset.induction_on with
  | empty =>
    simp [HasResidue, show oddSlope (fun _ ↦ 0) = (fun _ ↦ 0) by funext t; simp [oddSlope]]
  | @insert i u hi ih =>
    simp only [Finset.sum_insert hi]
    exact (h i).add ih (hd i) (Differentiable.fun_sum fun j _ ↦ hd j)

end HasResidue

theorem residue_loss {ι : Type*} [Fintype ι] [Nonempty ι] (a : ι → ℕ)
    (i j : ι) (hi : ∀ l, a i ≤ a l) (hj : ∀ l, a l ≤ a j) :
    HasResidue (loss a) ((a i : ℝ) + a j - 2 * mean a) := by
  rw [← (hasDerivAt_loss_zero a).deriv]
  exact ((tendsto_deriv_min a i hi).add (tendsto_deriv_max a j hj)).sub_const _

namespace DVR

variable {R M N : Type*} [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
  [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N] [Free R N] [Module.Finite R N]
  (φ : M →ₗ[R] N)

theorem residue_scaledLoss {κ : Type*} {n : ℕ} (h : 0 < finrank R (LinearMap.range φ))
    (s : Basis.SmithNormalForm (LinearMap.range φ) κ n) {c : ℝ} (hc : 0 < c)
    (i j : Fin n) (hi : ∀ l, exponent s i ≤ exponent s l) (hj : ∀ l, exponent s l ≤ exponent s j) :
    HasResidue (scaledLoss φ c)
      (c * ((exponent s i : ℝ) + exponent s j - 2 * mean (exponent s))) := by
  have : Nonempty (Fin n) := ⟨i⟩
  have H : HasResidue (loss φ) ((exponent s i : ℝ) + exponent s j - 2 * mean (exponent s)) := by
    rw [funext (loss_smith φ h s)]
    exact residue_loss _ _ _ hi hj
  exact H.scale (fun t ↦ (loss_analytic φ h t).differentiableAt) hc

theorem exists_residue_scaledLoss {c : ℝ} (hc : 0 < c) :
    ∃ r, HasResidue (scaledLoss φ c) r := by
  by_cases h : 0 < finrank R (LinearMap.range φ)
  · obtain ⟨n, s⟩ := (LinearMap.range φ).smithNormalForm (finBasis R N)
    have : Nonempty (Fin n) := Fintype.card_pos_iff.mp (finrank_eq_card_basis s.bN ▸ h)
    obtain ⟨i, _, hi⟩ := Finset.exists_min_image Finset.univ (exponent s) Finset.univ_nonempty
    obtain ⟨j, _, hj⟩ := Finset.exists_max_image Finset.univ (exponent s) Finset.univ_nonempty
    exact ⟨_, residue_scaledLoss φ h s hc i j (fun l ↦ hi l (Finset.mem_univ _))
      (fun l ↦ hj l (Finset.mem_univ _))⟩
  · have he : oddSlope (scaledLoss φ c) = fun _ ↦ 0 := by
      funext x
      have hz : scaledLoss φ c = fun _ ↦ 0 := by
        funext y
        simp [scaledLoss, loss, hilbertPolynomial_one, Nat.eq_zero_of_not_pos h]
      simp [hz, oddSlope]
    exact ⟨0, by rw [HasResidue, he]; exact tendsto_const_nhds⟩

end DVR

theorem exists_residue_sum {ι : Type*} (u : Finset ι) (F : ι → ℝ → ℝ) (w : ι → ℝ)
    (h : ∀ i, ∃ r, HasResidue (F i) r) (hd : ∀ i t, AnalyticAt ℝ (F i) t) :
    ∃ r, HasResidue (fun t ↦ ∑ i ∈ u, w i * F i t) r := by
  choose R hR using h
  have H (i) : Differentiable ℝ (F i) := fun t ↦ (hd i t).differentiableAt
  exact ⟨_, HasResidue.sum u (fun i t ↦ w i * F i t) (fun i ↦ w i * R i)
    (fun i ↦ (hR i).const_mul (H i) _) (fun i ↦ (H i).const_mul _)⟩

end Ramification
