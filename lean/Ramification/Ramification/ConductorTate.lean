/-
Copyright (c) 2026 The Ramification contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Ramification contributors
-/
module

public import Ramification.ConductorParity
public import Curves.TwistTate

/-! # Tate divisibility of conductor exponents before stabilization -/

@[expose] public section
noncomputable section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry MonoidalCategory
open Curves.Modification Curves.ConstantExtension Module

universe u

namespace Ramification.Curve

attribute [local instance] Curves.ConstantExtension.over

variable (k K : Type u) [Field k] [Field K] [Algebra k K]
  (X : Scheme.{u}) [X.Over (Spec (.of k))] [X.IsCurveOver k] [IsRegular X]
  [(base k K X).IsCurveOver K]
  {V : Scheme.{u}} [V.Over (Spec (.of K))] [V.IsCurveOver K] [IsRegular V]
  (ν : V ⟶ base k K X) [IsFinite ν] [IsModification ν] [ν.IsOver (Spec (.of K))]
  {p e : ℕ} [Fact p.Prime] [CharP k p] (hK : Curves.HasPowers (p ^ e) (algebraMap k K))
  (hi : Function.Injective ν) (hp : StalkPowers ν (p ^ e))

include hK hp in
theorem conductor_tate (x : closedPoints V) : p - 1 ∣ localConductor K ν hi x := by
  obtain ⟨m, hm⟩ := conductor_length_power k K X ν hK hi hp x
  have hc := (Nat.coprime_self_sub_right (Fact.out : p.Prime).pos).mpr (Nat.coprime_one_right p)
  apply (hc.symm.pow_right m).dvd_of_dvd_mul_left
  rw [hm]
  exact tate_branch k K X hK ν hi x (hp x)

include hK hp in
theorem conductor_modulus (hz : conductorResidue K ν (p ^ e) hi = 0)
    (x : closedPoints V) : p ^ e * (p - 1) ∣ localConductor K ν hi x := by
  have hc := (Nat.coprime_self_sub_right (Fact.out : p.Prime).pos).mpr (Nat.coprime_one_right p)
  exact (hc.pow_left e).mul_dvd_of_dvd_of_dvd
    ((twist_residue_zero k K X ν hK hi hp).mp hz x) (conductor_tate k K X ν hK hi hp x)

include hK hp in
theorem regular_of_conductor_bound (hz : conductorResidue K ν (p ^ e) hi = 0)
    (hb : ∀ x, localConductor K ν hi x < p ^ e * (p - 1)) : IsRegular (base k K X) := by
  apply (completedDelta_zero_iff_regular ν K hi).mp
  intro x
  by_contra hn
  have h := twist_conductor k K X ν hK hi hp x
  have hpos : 0 < localConductor K ν hi x :=
    Nat.pos_of_ne_zero fun he ↦ by rw [he, mul_zero] at h; omega
  exact (hb x).not_ge (Nat.le_of_dvd hpos (conductor_modulus k K X ν hK hi hp hz x))

include hK hi hp in
theorem branch_tate (x : closedPoints V) (hs : Algebra.IsSeparable K (V.residueField x.val)) :
    p - 1 ∣ 2 * branchDelta K ν x := by
  have := Curves.finite_residueField K x
  have := expChar_of_injective_algebraMap (algebraMap k K).injective p
  have he : localConductor K ν hi x = 2 * branchDelta K ν x := by
    apply mul_left_cancel₀ (finrank_pos (R := K) (M := V.residueField x.val)).ne'
    rw [twist_conductor k K X ν hK hi hp, mul_left_comm _ 2,
      branchDelta_eq K ν _ hi (pow_pos (expChar_pos k p) e) hp x
        (equiresidual_of_separable K ν _ hi hp x rfl hs)]
  rw [← he]
  exact conductor_tate k K X ν hK hi hp x

end Ramification.Curve
