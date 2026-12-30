/-
Copyright (c) 2026 The Ramification contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Ramification contributors
-/
module

public import Ramification.NormalizationResidue
public import Ramification.GenusCongruence

/-! # The nonnegative conductor residue and the genus congruence -/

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

/-- The sum of the weighted rounding errors in Proposition 4.1. -/
def conductorResidue : ℕ :=
  ∑ x ∈ (completedDelta_finite_support ν k hi).toFinset,
    finrank k (V.residueField x.val) *
      (q * (localConductor k ν hi x ⌈/⌉ q) - localConductor k ν hi x)

theorem rounding_zero_iff {q : ℕ} (hq : 0 < q) (c : ℕ) :
    q * (c ⌈/⌉ q) - c = 0 ↔ q ∣ c := by
  constructor
  · intro h
    exact ⟨_, le_antisymm ((ceilDiv_le_iff_le_mul hq).mp le_rfl) (Nat.sub_eq_zero_iff_le.mp h)⟩
  · rintro ⟨m, rfl⟩
    exact Nat.sub_eq_zero_iff_le.mpr
      (Nat.mul_le_mul_left q ((ceilDiv_le_iff_le_mul hq).mpr le_rfl))

variable (hst : ∀ x : closedPoints V,
  finrank k (V.residueField x.val) * localConductor k ν hi x = 2 * completedDelta ν k x.val)

include hst hq in
theorem conductorResidue_zero_iff :
    conductorResidue k ν q hi = 0 ↔ ∀ x : closedPoints V, q ∣ localConductor k ν hi x := by
  rw [conductorResidue, Finset.sum_eq_zero_iff_of_nonneg (fun _ _ ↦ Nat.zero_le _)]
  constructor
  · intro H x
    have := Curves.finite_residueField k x
    have hw : 0 < finrank k (V.residueField x.val) := finrank_pos
    by_cases hx : completedDelta ν k x.val = 0
    · have h := hst x
      rw [hx, mul_zero] at h
      rw [((mul_eq_zero.mp h).resolve_left hw.ne')]
      exact dvd_zero _
    · have hm := (completedDelta_finite_support ν k hi).mem_toFinset.mpr hx
      exact (rounding_zero_iff hq _).mp ((mul_eq_zero.mp (H x hm)).resolve_left hw.ne')
  · intro H x _
    rw [(rounding_zero_iff hq _).mpr (H x), mul_zero]

include hst hq in
theorem conductorResidue_eq :
    (conductorResidue k ν q hi : ℝ) = (q : ℝ) * conductorSum k ν q hi - 2 * deltaSum k ν hi := by
  apply eq_sub_iff_add_eq.mpr
  exact_mod_cast conductor_remainder k ν q hi hst hq

include hst in
theorem normalization_hasResidue :
    HasResidue (normalizationLoss ν q k hi hq hp) (conductorResidue k ν q hi) := by
  rw [conductorResidue_eq k ν q hi hq hst]
  exact normalizationLoss_formula k ν q hi hq hp

include hst in
theorem deltaSum_modEq {p e : ℕ} (hprime : p.Prime) (he : q = p ^ e)
    (ht : p - 1 ∣ 2 * deltaSum k ν hi) :
    2 * deltaSum k ν hi / (p - 1) ≡
      (q - 1) / (p - 1) * conductorResidue k ν q hi [MOD q] := by
  subst q
  exact genus_modEq_pow hprime ht (conductor_remainder k ν _ hi hst (pow_pos hprime.pos e))

end Ramification.Curve
