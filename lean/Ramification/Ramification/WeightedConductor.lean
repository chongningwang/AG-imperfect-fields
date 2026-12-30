/-
Copyright (c) 2026 The Ramification contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Ramification contributors
-/
module

public import Ramification.ConductorTate
public import Curves.WeightedBranch
public import Curves.ResidueWeights

/-! # Inseparability and the conductor bound -/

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
theorem weighted_conductor_eq (x : closedPoints V) :
    localConductor K ν hi x * Field.finInsepDegree K (V.residueField x.val) =
      2 * (branchLength ν x.val).toNat *
        Field.finInsepDegree K ((base k K X).residueField (ν x.val)) := by
  have := expChar_of_injective_algebraMap (algebraMap k K).injective p
  have := Curves.finite_residueField K x
  have : FiniteDimensional K ((base k K X).residueField (ν x.val)) :=
    Curves.finite_residueField K (Curves.Cover.onClosed ν x)
  have hs := Curves.HasPowers.residue_sep_degree K ν x (p := p) (e := e) (hp x)
  have h := twist_conductor k K X ν hK hi hp x
  rw [completedDelta_length ν K hi, ← Field.finSepDegree_mul_finInsepDegree,
    ← Field.finSepDegree_mul_finInsepDegree K ((base k K X).residueField (ν x.val)), hs] at h
  have hpos := finrank_pos (R := K) (M := V.residueField x.val)
  rw [← Field.finSepDegree_mul_finInsepDegree] at hpos
  apply mul_left_cancel₀ (Nat.pos_of_mul_pos_right hpos).ne'
  convert h using 1 <;> ring

variable [GeometricallyIntegral (X ↘ Spec (.of k))]
  [GeometricallyIntegral (V ↘ Spec (.of K))]
  (j : K →+* AlgebraicClosure k)
  (hj : j.comp (algebraMap k K) = algebraMap k (AlgebraicClosure k))

include hK hp hj in
theorem weighted_conductor_lt {n : ℕ} (hn : 0 < n)
    (hb : ∀ δ ∈ Curves.geometricDeltas k X, 2 * δ < n) (x : closedPoints V) :
    localConductor K ν hi x * Field.finInsepDegree K (V.residueField x.val) < n := by
  rw [weighted_conductor_eq k K X ν hK hi hp]
  exact stage_weighted_length k K X ν hK j hj hn hb x

include hK hp hj in
theorem separable_of_conductor_lower {r : ℕ} (hr : 0 < r)
    (hb : ∀ δ ∈ Curves.geometricDeltas k X, 2 * δ < r * p) (x : closedPoints V)
    (hc : ¬ Algebra.IsSeparable K (V.residueField x.val) → r ≤ localConductor K ν hi x) :
    Algebra.IsSeparable K (V.residueField x.val) := by
  by_contra hs
  have := Curves.finite_residueField K x
  have := expChar_of_injective_algebraMap (algebraMap k K).injective p
  exact (weighted_conductor_lt k K X ν hK hi hp j hj
    (mul_pos hr (Fact.out : p.Prime).pos) hb x).not_ge
      (Nat.mul_le_mul (hc hs) (Curves.HasPowers.insep_degree_lower K _ hs))

end Ramification.Curve
