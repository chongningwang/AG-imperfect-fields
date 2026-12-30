/-
Copyright (c) 2026 The Ramification contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Ramification contributors
-/
module

public import Ramification.ModificationLoss
public import Curves.ReducedExtension

/-! # The normalization identity with a correction for reduction -/

@[expose] public section
noncomputable section

open CategoryTheory MonoidalCategory AlgebraicGeometry TauCeti.AlgebraicGeometry
open AlgebraicGeometry.Scheme.Modules Curves Module

universe u

namespace Ramification.Curve

section Modification

variable {V W : Scheme.{u}} (ν : V ⟶ W) (q : ℕ) (K : Type u) [Field K]
  [V.Over (Spec (.of K))] [V.IsCurveOver K] [IsRegular V]
  [W.Over (Spec (.of K))] [W.IsCurveOver K] [ν.IsOver (Spec (.of K))]
  [IsFinite ν] [IsModification ν] (hq : 0 < q) (χ nil : ℤ)

/-- The conclusion of Proposition 2.11 with original Euler characteristic χ
and nilradical Euler characteristic nil. The local functions are the intrinsic
losses of the completed inclusions at the closed points of V. -/
def NormalizationIdentity : Prop :=
  ∃ (hi : Function.Injective ν) (hp : StalkPowers ν q),
    (Function.support (normalizationLocalLoss ν q K hi hq hp)).Finite ∧
    (eulerCharBelow K V (𝟙_ V.Modules) 2 : ℝ) - χ =
      (∑ᶠ x : closedPoints V, (finrank K (V.residueField x.val) : ℝ) *
        deriv (normalizationLocalLoss ν q K hi hq hp x) 0) - nil ∧
    HasDerivAt (normalizationLoss ν q K hi hq hp)
      ((eulerCharBelow K V (𝟙_ V.Modules) 2 : ℝ) - χ + nil) 0 ∧
    0 ≤ deriv (normalizationLoss ν q K hi hq hp) 0

theorem normalizationIdentity_of_powers
    (powers : Function.Injective ν ∧ ∀ x, HasPowers q (ν.stalkMap x).hom)
    (hχ : χ = nil + eulerCharBelow K W (𝟙_ W.Modules) 2) :
    NormalizationIdentity ν q K hq χ nil := by
  obtain ⟨hi, h⟩ := powers
  have hp : StalkPowers ν q := fun x ↦ h x.val
  refine ⟨hi, hp, finite_support_normalizationLocalLoss ν q K hi hq hp, ?_, ?_,
    normalization_slope_nonneg ν q K hi hq hp⟩
  · rw [← euler_sub_eq_sum_normalization_slope ν q K hi hq hp, hχ, Int.cast_add,
      add_comm, sub_add_eq_sub_sub]
  · rw [hχ, Int.cast_add, add_comm (nil : ℝ), sub_add_eq_sub_sub, sub_add_cancel]
    exact hasDerivAt_normalizationLoss ν q K hi hq hp

end Modification

variable (K : Type u) [Field K] (W : Scheme.{u}) [W.Over (Spec (.of K))] [W.IsCurveOver K]
  (q : ℕ) (hq : 0 < q) (χ nil : ℤ)

/-- Use the normalization of W in its function field, with its canonical
structure map to Spec K. -/
def CanonicalNormalizationIdentity : Prop :=
  let V := (W.fromSpecStalk (genericPoint W)).normalization
  let ν : V ⟶ W := (W.fromSpecStalk (genericPoint W)).fromNormalization
  let _ : V.Over (Spec (.of K)) := ⟨ν ≫ W ↘ Spec (.of K)⟩
  let _ : ν.IsOver (Spec (.of K)) := ⟨rfl⟩
  let _ : IsFinite ν :=
    isFinite_fromNormalization_fromSpecStalk_genericPoint_of_locallyOfFiniteType
      (W ↘ Spec (.of K))
  let _ : IsRegular V := Scheme.IsCurveOver.isRegular_normalization (X := W) K
  NormalizationIdentity ν q K hq χ nil

theorem canonicalNormalizationIdentity_of_powers
    (h : ∀ {V : Scheme.{u}} [IsIntegral V] (ν : V ⟶ W) [IsFinite ν] [IsModification ν],
      Function.Injective ν ∧ ∀ x, HasPowers q (ν.stalkMap x).hom)
    (hχ : χ = nil + eulerCharBelow K W (𝟙_ W.Modules) 2) :
    CanonicalNormalizationIdentity K W q hq χ nil := by
  unfold CanonicalNormalizationIdentity
  intro V ν _ _ _ _
  exact normalizationIdentity_of_powers ν q K hq χ nil (h ν) hχ

end Ramification.Curve
