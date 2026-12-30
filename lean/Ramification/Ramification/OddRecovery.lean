/-
Copyright (c) 2026 The Ramification contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Ramification contributors
-/
module

public import Ramification.AnalyticLoss

/-! # Recovery of the even function H from higher odd derivatives -/

@[expose] public section
noncomputable section

open Filter Topology

namespace Ramification

/-- The observations in Theorem B begin with the third derivative. -/
def SameHigherOdd (f g : ℝ → ℝ) : Prop :=
  ∀ r : ℕ, 1 ≤ r → iteratedDeriv (2 * r + 1) f 0 = iteratedDeriv (2 * r + 1) g 0

/-- The even function H of Section 4. -/
def oddSlope (f : ℝ → ℝ) (t : ℝ) : ℝ :=
  deriv f t + deriv f (-t) - 2 * deriv f 0

/-- The residue in Proposition 4.1 is the limit at positive infinity. -/
def HasResidue (f : ℝ → ℝ) (R : ℝ) : Prop := Tendsto (oddSlope f) atTop (𝓝 R)

variable {f g : ℝ → ℝ} (hf : ∀ t, AnalyticAt ℝ f t) (hg : ∀ t, AnalyticAt ℝ g t)

include hf hg in
theorem SameHigherOdd.sub_vanish (h : SameHigherOdd f g) : HigherOddVanish (fun x ↦ f x - g x) := by
  intro r hr
  rw [iteratedDeriv_fun_sub (hf 0).contDiffAt (hg 0).contDiffAt, h r hr, sub_self]

include hf hg in
theorem SameHigherOdd.slope_eq (h : SameHigherOdd f g) : oddSlope f = oddSlope g := by
  let F := fun t ↦ f t - g t
  have ha (t : ℝ) : AnalyticAt ℝ F t := (hf t).fun_sub (hg t)
  have hl := funext (linear_of_higherOdd ha (h.sub_vanish hf hg))
  have hd (t : ℝ) : deriv F t = deriv f t - deriv g t :=
    ((hf t).differentiableAt.hasDerivAt.sub (hg t).differentiableAt.hasDerivAt).deriv
  funext t
  have hn : HasDerivAt (fun x : ℝ ↦ -x) (-1) t := (hasDerivAt_id' t).neg
  have H := (ha t).differentiableAt.hasDerivAt.sub
    ((ha (-t)).differentiableAt.hasDerivAt.comp t hn)
  change HasDerivAt (fun x ↦ F x - F (-x)) (deriv F t - deriv F (-t) * -1) t at H
  rw [hl] at H
  have he := H.unique ((hasDerivAt_id' t).const_mul (2 * deriv F 0))
  rw [hd, hd, hd] at he
  unfold oddSlope
  linarith

include hf hg in
theorem SameHigherOdd.residue_eq (h : SameHigherOdd f g) {R S : ℝ}
    (hr : HasResidue f R) (hs : HasResidue g S) : R = S := by
  unfold HasResidue at hr hs
  rw [h.slope_eq hf hg] at hr
  exact tendsto_nhds_unique hr hs

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry Curves.Cover

universe u v

namespace Curve

variable (k : Type u) [Field k] {X Y : Scheme.{u}}
  [X.Over (Spec (.of k))] [X.IsCurveOver k] [IsRegular X]
  [Y.Over (Spec (.of k))] [Y.IsCurveOver k] [IsRegular Y]
  (φ : X ⟶ Y) [IsDominant φ] [IsFinite φ] [φ.IsOver (Spec (.of k))]
  (hφ : ¬ Separable φ → GeometricallyIntegral (X ↘ Spec (.of k)))
  (l : Type v) [Field l] {U V : Scheme.{v}}
  [U.Over (Spec (.of l))] [U.IsCurveOver l] [IsRegular U]
  [V.Over (Spec (.of l))] [V.IsCurveOver l] [IsRegular V]
  (ψ : U ⟶ V) [IsDominant ψ] [IsFinite ψ] [ψ.IsOver (Spec (.of l))]
  (hψ : ¬ Separable ψ → GeometricallyIntegral (U ↘ Spec (.of l)))

theorem oddSlope_eq (h : SameHigherOdd (coverLoss k φ hφ) (coverLoss l ψ hψ)) :
    oddSlope (coverLoss k φ hφ) = oddSlope (coverLoss l ψ hψ) :=
  h.slope_eq (coverLoss_analytic k φ hφ) (coverLoss_analytic l ψ hψ)

theorem residue_eq (h : SameHigherOdd (coverLoss k φ hφ) (coverLoss l ψ hψ))
    {R S : ℝ} (hr : HasResidue (coverLoss k φ hφ) R) (hs : HasResidue (coverLoss l ψ hψ) S) :
    R = S := h.residue_eq (coverLoss_analytic k φ hφ) (coverLoss_analytic l ψ hψ) hr hs

end Curve

/-- Arithmetic form of the conductor identity, with the Tate divisibility factor retained. -/
theorem genus_modEq {p q D R C : ℕ} (hq : p - 1 ∣ q - 1)
    (hqpos : 0 < q) (ht : p - 1 ∣ 2 * D) (hc : R + 2 * D = q * C)
    (hcop : Nat.Coprime q (p - 1)) :
    2 * D / (p - 1) ≡ (q - 1) / (p - 1) * R [MOD q] := by
  apply Nat.ModEq.cancel_left_of_coprime hcop
  rw [Nat.mul_div_cancel' ht, ← mul_assoc, Nat.mul_div_cancel' hq]
  have h₁ : 2 * D + R ≡ 0 [MOD q] := by
    rw [add_comm, hc]
    exact Nat.modEq_zero_iff_dvd.mpr (dvd_mul_right _ _)
  have h₂ : (q - 1) * R + R ≡ 0 [MOD q] := by
    rw [← Nat.succ_mul, Nat.succ_eq_add_one, Nat.sub_add_cancel hqpos]
    exact Nat.modEq_zero_iff_dvd.mpr (dvd_mul_right _ _)
  exact Nat.ModEq.add_right_cancel (Nat.ModEq.refl R) (h₁.trans h₂.symm)

end Ramification
