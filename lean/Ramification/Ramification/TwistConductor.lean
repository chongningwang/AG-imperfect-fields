/-
Copyright (c) 2026 The Ramification contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Ramification contributors
-/
module

public import Ramification.StalkColength
public import Ramification.ResidueCongruence
public import Ramification.SeparableResidue
public import Curves.TwistParameter

/-! # Weighted conductor equality and rounding errors for normalized twists -/

@[expose] public section
noncomputable section

open Curves.Cover
open CategoryTheory MonoidalCategory AlgebraicGeometry TauCeti.AlgebraicGeometry
open AlgebraicGeometry.Scheme.Modules Curves.Modification Module Curves.ConstantExtension

universe u

namespace Ramification.Curve

attribute [local instance] Curves.ConstantExtension.over

variable (k K : Type u) [Field k] [Field K] [Algebra k K]
  (X : Scheme.{u}) [X.Over (Spec (.of k))] [X.IsCurveOver k] [IsRegular X]
  [(base k K X).IsCurveOver K]
  {V : Scheme.{u}} [V.Over (Spec (.of K))] [V.IsCurveOver K] [IsRegular V]
  (ν : V ⟶ base k K X) [IsFinite ν] [IsModification ν] [ν.IsOver (Spec (.of K))]
  {p e : ℕ} [ExpChar k p] (hK : Curves.HasPowers (p ^ e) (algebraMap k K))
  (hi : Function.Injective ν) (hp : StalkPowers ν (p ^ e))

include hK hp in
theorem twist_conductor (x : closedPoints V) :
    finrank K (V.residueField x.val) * localConductor K ν hi x = 2 * completedDelta ν K x.val := by
  let y : closedPoints (base k K X) := ⟨ν x.val, mem_closedPoints_iff.mpr (by
    simpa using ν.isClosedMap _ (mem_closedPoints_iff.mp x.property))⟩
  exact conductor_of_perfectParameter K ν _ hi (pow_pos (expChar_pos k p) e) hp x
    (perfect_stalk k K X hK y)

include hK hp in
theorem twist_remainder :
    conductorResidue K ν (p ^ e) hi + 2 * deltaSum K ν hi =
      p ^ e * conductorSum K ν (p ^ e) hi :=
  conductor_remainder K ν _ hi (twist_conductor k K X ν hK hi hp) (pow_pos (expChar_pos k p) e)

include hK hp in
theorem twist_residue_zero :
    conductorResidue K ν (p ^ e) hi = 0 ↔ ∀ x, p ^ e ∣ localConductor K ν hi x :=
  conductorResidue_zero_iff K ν _ hi (pow_pos (expChar_pos k p) e)
    (twist_conductor k K X ν hK hi hp)

include hK in
theorem twist_tensor_residue {Y : Scheme.{u}} [Y.Over (Spec (.of K))] [Y.IsCurveOver K]
    [IsRegular Y] (g : V ⟶ Y) [IsFinite g] [IsDominant g] [g.IsOver (Spec (.of K))]
    (hs : Separable g) :
    HasResidue (tensorLoss K g hs ν _ hi (pow_pos (expChar_pos k p) e) hp)
      (conductorResidue K ν (p ^ e) hi) := by
  rw [conductorResidue_eq K ν _ hi (pow_pos (expChar_pos k p) e)
    (twist_conductor k K X ν hK hi hp)]
  exact tensor_residue K g hs ν _ hi _ hp

include hK hp in
theorem stable_twist
    (hs : ∀ x : closedPoints V, completedDelta ν K x.val ≠ 0 →
      Algebra.IsSeparable K (V.residueField x.val))
    (hd : ∀ x : closedPoints V, completedDelta ν K x.val ≠ 0 → p - 1 ∣ 2 * branchDelta K ν x) :
    StableBranches K ν hi p :=
  ⟨hs, twist_conductor k K X ν hK hi hp, hd⟩

end Ramification.Curve
