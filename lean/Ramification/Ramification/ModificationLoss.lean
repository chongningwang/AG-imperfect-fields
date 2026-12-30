/-
Copyright (c) 2026 The Ramification contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Ramification contributors
-/
module

public import Curves.CompletedDelta
public import Ramification.NormalizationLoss

/-! # The normalization contribution to the Euler characteristic -/

@[expose] public section
noncomputable section

open CategoryTheory MonoidalCategory AlgebraicGeometry TauCeti.AlgebraicGeometry
open AlgebraicGeometry.Scheme.Modules Curves.Modification Module IsLocalRing

universe u

namespace Ramification.Normalization

/-- Power containment passes to the completed image. A conductor bound lets us
test membership using just one sufficiently accurate approximation. -/
theorem pow_mem_of_dense {k B : Type*} [Field k] [CommRing B] [IsDomain B]
    [IsDiscreteValuationRing B] [Algebra k B] (A : Subalgebra k B)
    [FiniteDimensional k (B ⧸ A.toSubmodule)] {q : ℕ}
    (h : ∀ n : ℕ, ∀ b : B, ∃ a : B, b - a ∈ maximalIdeal B ^ n ∧ a ^ q ∈ A) (b : B) :
    b ^ q ∈ A := by
  obtain ⟨t, ht⟩ := IsDiscreteValuationRing.exists_irreducible B
  obtain ⟨n, hn⟩ := exists_conductor A ht
  let I := maximalIdeal B ^ n
  obtain ⟨a, ha, hq⟩ := h n b
  have hd : b ^ q - a ^ q ∈ I := by
    rw [← Ideal.Quotient.eq, map_pow, map_pow, Ideal.Quotient.eq.mpr ha]
  rw [show I = _ from congrArg (fun J : Ideal B ↦ J ^ n) ht.maximalIdeal_eq,
    Ideal.span_singleton_pow, Ideal.mem_span_singleton] at hd
  obtain ⟨c, hc⟩ := hd
  rw [sub_eq_iff_eq_add.mp hc]
  exact A.add_mem (hn c) hq

end Ramification.Normalization

namespace Ramification.Curve

variable {V W : Scheme.{u}} (f : V ⟶ W) (q : ℕ)

/-- Every q-th power on the source comes from the corresponding target stalk. -/
def StalkPowers : Prop :=
  ∀ x : closedPoints V, ∀ b : V.presheaf.stalk x.val,
    ∃ a : W.presheaf.stalk (f x.val), f.stalkMap x.val a = b ^ q

variable (k : Type u) [Field k] [V.Over (Spec (.of k))] [V.IsCurveOver k]
  [∀ x : V, IsRegularLocalRing (V.presheaf.stalk x)]
  [W.Over (Spec (.of k))] [W.IsCurveOver k] [f.IsOver (Spec (.of k))]
  [IsFinite f] [IsModification f] (hi : Function.Injective f) (hq : 0 < q)
  (hp : StalkPowers f q)

include hi hp in
theorem completed_powers (x : closedPoints V) (b : completedStalk x.val) :
    b ^ q ∈ completedBase f k x.val := by
  have := Curves.closedPoint_dvr k x
  have := (completed_spec f k x.val (fun _ h ↦ hi h)).1
  apply Normalization.pow_mem_of_dense _ _ b
  intro n z
  let B := V.presheaf.stalk x.val
  obtain ⟨y, hy⟩ := AdicCompletion.exists_sub_algebraMap_mem_map_pow
    (maximalIdeal B).fg_of_isNoetherianRing n z
  obtain ⟨a, ha⟩ := hp x y
  refine ⟨algebraMap B (completedStalk x.val) y, ?_, ?_⟩
  · rw [AdicCompletion.maximalIdeal_eq_map, ← Ideal.map_pow]
    exact hy
  · rw [← map_pow, ← ha]
    exact of_mem_completedBase f k x.val a

/-- The contribution at one closed point of the normalization. -/
def normalizationLocalLoss (x : closedPoints V) : ℝ → ℝ := by
  have := Curves.closedPoint_dvr k x
  have : Module.Finite k (ResidueField (V.presheaf.stalk x.val)) :=
    Curves.finite_residueField k x
  have := (completed_spec f k x.val (fun _ h ↦ hi h)).1
  have := Module.Finite.equiv (residueEquiv k (V.presheaf.stalk x.val)).toLinearEquiv
  exact Normalization.loss hq (completed_powers f q k hi hp x)

/-- The residue-degree weighted local slope is exactly the completed colength. -/
theorem normalizationLocalLoss_spec (x : closedPoints V) :
    HasDerivAt (fun t ↦ (finrank k (V.residueField x.val) : ℝ) *
      normalizationLocalLoss f q k hi hq hp x t) (completedDelta f k x.val : ℝ) 0 ∧
      (normalizationLocalLoss f q k hi hq hp x = 0 ↔ completedDelta f k x.val = 0) := by
  have := Curves.closedPoint_dvr k x
  have : Module.Finite k (ResidueField (V.presheaf.stalk x.val)) :=
    Curves.finite_residueField k x
  have := (completed_spec f k x.val (fun _ h ↦ hi h)).1
  have := Module.Finite.equiv (residueEquiv k (V.presheaf.stalk x.val)).toLinearEquiv
  have he : finrank k (V.residueField x.val) = finrank k (ResidueField (completedStalk x.val)) :=
    (residueEquiv k (V.presheaf.stalk x.val)).toLinearEquiv.finrank_eq
  let H := completed_powers f q k hi hp x
  refine ⟨?_, Normalization.loss_eq_zero_iff hq H⟩
  rw [he]
  have h := Normalization.hasDerivAt_loss hq H
  rw [← h.deriv] at h
  exact (h.const_mul _).congr_deriv (Normalization.weighted_slope hq H)

theorem finite_support_normalizationLocalLoss :
    (Function.support (normalizationLocalLoss f q k hi hq hp)).Finite := by
  apply (completedDelta_finite_support f k hi).subset
  intro x hx h
  exact hx ((normalizationLocalLoss_spec f q k hi hq hp x).2.mpr h)

/-- The normalization contribution, summed with the absolute residue degrees. -/
def normalizationLoss (t : ℝ) : ℝ :=
  ∑ᶠ x : closedPoints V, (finrank k (V.residueField x.val) : ℝ) *
    normalizationLocalLoss f q k hi hq hp x t

theorem normalizationLoss_eq_sum (t : ℝ) :
    normalizationLoss f q k hi hq hp t =
      ∑ x ∈ (completedDelta_finite_support f k hi).toFinset,
        (finrank k (V.residueField x.val) : ℝ) * normalizationLocalLoss f q k hi hq hp x t := by
  apply finsum_eq_sum_of_support_subset
  intro x hx
  rw [Set.Finite.coe_toFinset]
  intro h
  have hz := (normalizationLocalLoss_spec f q k hi hq hp x).2.mpr h
  exact hx (by simp [hz])

/-- The normalization term in Proposition 2.11, before specializing to a change of
constants. The target may be singular. -/
theorem hasDerivAt_normalizationLoss :
    HasDerivAt (normalizationLoss f q k hi hq hp)
      ((eulerCharBelow k V (𝟙_ V.Modules) 2 : ℝ) - eulerCharBelow k W (𝟙_ W.Modules) 2) 0 := by
  let s := (completedDelta_finite_support f k hi).toFinset
  rw [funext (normalizationLoss_eq_sum f q k hi hq hp), ← Int.cast_sub,
    euler_sub_eq_sum_completedDelta f k hi,
    finsum_eq_sum_of_support_subset _ (s := s) ?_, Int.cast_sum]
  · refine HasDerivAt.fun_sum (A := fun x t ↦ (finrank k (V.residueField x.val) : ℝ) *
      normalizationLocalLoss f q k hi hq hp x t) fun x _ ↦ ?_
    rw [Int.cast_natCast]
    exact (normalizationLocalLoss_spec f q k hi hq hp x).1
  · intro x hx
    apply (completedDelta_finite_support f k hi).mem_toFinset.mpr
    intro h
    exact hx (by simp [h])

/-- The normalization term in the pointwise form of Proposition 2.11. -/
theorem euler_sub_eq_sum_normalization_slope :
    (eulerCharBelow k V (𝟙_ V.Modules) 2 : ℝ) - eulerCharBelow k W (𝟙_ W.Modules) 2 =
      ∑ᶠ x : closedPoints V, (finrank k (V.residueField x.val) : ℝ) *
        deriv (normalizationLocalLoss f q k hi hq hp x) 0 := by
  rw [← Int.cast_sub, euler_sub_eq_sum_completedDelta f k hi]
  refine ((Int.castAddHom ℝ).map_finsum_of_injective Int.cast_injective _).trans ?_
  refine finsum_congr fun x ↦ ?_
  rw [← deriv_const_mul_field, (normalizationLocalLoss_spec f q k hi hq hp x).1.deriv]
  simp

theorem normalization_slope_nonneg : 0 ≤ deriv (normalizationLoss f q k hi hq hp) 0 := by
  rw [(hasDerivAt_normalizationLoss f q k hi hq hp).deriv, ← Int.cast_sub,
    euler_sub_eq_sum_completedDelta f k hi]
  apply Int.cast_nonneg
  exact finsum_nonneg fun _ ↦ Int.natCast_nonneg _

end Ramification.Curve
