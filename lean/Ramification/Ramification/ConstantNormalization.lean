/-
Copyright (c) 2026 The Ramification contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Ramification contributors
-/
module

public import Curves.ConstantEuler
public import Ramification.NormalizationIdentity
public import Ramification.FactorLoss

/-! # Proposition 2.11 and its specialization to Frobenius twists -/

@[expose] public section
noncomputable section

open CategoryTheory MonoidalCategory AlgebraicGeometry TauCeti.AlgebraicGeometry
open AlgebraicGeometry.Scheme.Modules Curves Curves.ConstantExtension

universe u

namespace Ramification.Curve

attribute [local instance] ConstantExtension.over

variable (k K : Type u) [Field k] [Field K] [Algebra k K]
  (C : Scheme.{u}) [C.Over (Spec (.of k))] [C.IsCurveOver k] [IsRegular C]
  {p e : ℕ} [ExpChar k p] (hK : HasPowers (p ^ e) (algebraMap k K))

/-- Proposition 2.11 for a regular proper integral curve. First reduce the extended
curve, then normalize in its function field. The nilradical contributes with a
minus sign to the difference of Euler characteristics. -/
theorem constant_normalization :
    let X := base k K C
    let _ := reduction_curve k K C hK
    CanonicalNormalizationIdentity K X.nilradical.subscheme (p ^ e)
      (pow_pos (expChar_pos k p) e) (eulerCharBelow k C (𝟙_ C.Modules) 2)
      (eulerCharBelow K X X.nilradical.sheaf 2) := by
  intro X _
  exact canonicalNormalizationIdentity_of_powers K _ _ _ _ _
    (fun ν ↦ reduction_powers k K C hK ν) (euler_reduction k K C hK)

/-- When the change of constants is reduced, use its own normalization directly. -/
theorem constant_normalization_reduced [IsReduced (base k K C)] :
    let _ := curve_of_reduced k K C hK
    CanonicalNormalizationIdentity K (base k K C) (p ^ e)
      (pow_pos (expChar_pos k p) e) (eulerCharBelow k C (𝟙_ C.Modules) 2) 0 := by
  intro _
  refine canonicalNormalizationIdentity_of_powers K _ _ _ _ _
    (fun ν ↦ HasPowers.of_baseChange _ ν (square k K C) hK) ?_
  rw [zero_add, euler k K C]

/-- For Theorem A, present the twist using the e-fold Frobenius on the base
field. The identity holds for any regular finite modification of the twist. -/
theorem frobenius_normalization [GeometricallyIntegral (C ↘ Spec (.of k))] (e : ℕ) :
    let _ : Algebra k k := (iterateFrobenius k p e).toAlgebra
    let _ := ConstantExtension.integral k k C
    let _ := curve k k C
    ∀ {V : Scheme.{u}} [V.Over (Spec (.of k))] [V.IsCurveOver k] [IsRegular V]
      (ν : V ⟶ base k k C) [ν.IsOver (Spec (.of k))] [IsFinite ν] [IsModification ν],
      NormalizationIdentity ν (p ^ e) k (pow_pos (expChar_pos k p) e)
        (eulerCharBelow k C (𝟙_ C.Modules) 2) 0 := by
  intro _ _ _ V _ _ _ ν _ _ _
  have h : HasPowers (p ^ e) (algebraMap k k) := fun x ↦ ⟨x, rfl⟩
  refine normalizationIdentity_of_powers ν _ k _ _ _
    (HasPowers.of_baseChange _ ν (square k k C) h) ?_
  rw [zero_add, euler k k C]

/-- The numerical identity of Theorem A given the two morphisms out of the
intermediate curve. The construction of these morphisms from a cover, and
identification with its tensor loss, are separate steps. -/
theorem riemannHurwitz_twist [GeometricallyIntegral (C ↘ Spec (.of k))] (e : ℕ)
    {Z Y : Scheme.{u}} [Z.Over (Spec (.of k))] [Z.IsCurveOver k] [IsRegular Z]
    [Y.Over (Spec (.of k))] [Y.IsCurveOver k] [IsRegular Y]
    (h : Z ⟶ Y) [IsDominant h] [IsFinite h] [h.IsOver (Spec (.of k))]
    (hs : Cover.Separable h) :
    let _ : Algebra k k := (iterateFrobenius k p e).toAlgebra
    let _ := ConstantExtension.integral k k C
    let _ := curve k k C
    let _ := h.functionFieldMap.hom.toAlgebra
    let hq := pow_pos (expChar_pos k p) e
    ∀ (ν : Z ⟶ base k k C) [ν.IsOver (Spec (.of k))] [IsFinite ν] [IsModification ν],
      ∃ (hi : Function.Injective ν) (hp : StalkPowers ν (p ^ e)),
        (eulerCharBelow k C (𝟙_ C.Modules) 2 : ℝ) =
          (Module.finrank Y.functionField Z.functionField : ℝ) *
            eulerCharBelow k Y (𝟙_ Y.Modules) 2 -
            deriv (factorLoss k h hs ν (p ^ e) hi hq hp) 0 ∧
        0 ≤ deriv (factorLoss k h hs ν (p ^ e) hi hq hp) 0 := by
  intro _ _ _ _ hq ν _ _ _
  obtain ⟨hi, hp, -⟩ := frobenius_normalization k C (p := p) e ν
  refine ⟨hi, hp, ?_⟩
  have H := riemannHurwitz_factors k h hs ν (p ^ e) hi hq hp
  rw [euler k k C] at H
  exact H

end Ramification.Curve
