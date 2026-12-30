/-
Copyright (c) 2026 The Ramification contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Ramification contributors
-/
module

public import Ramification.ConductorSupport
public import Ramification.PerfectColength
public import Curves.PerfectImage

/-! # Conductor equality from a perfect parameter on the target stalk -/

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

include hq hp in
theorem conductor_of_perfectParameter (x : closedPoints V)
    (h : Curves.PerfectParameter k (W.presheaf.stalk (ν x.val))) :
    finrank k (V.residueField x.val) * localConductor k ν hi x = 2 * completedDelta ν k x.val := by
  have := Curves.closedPoint_dvr k x
  have : Module.Finite k (ResidueField (V.presheaf.stalk x.val)) :=
    Curves.finite_residueField k x
  have := (completed_spec ν k x.val (fun _ h ↦ hi h)).1
  have := Module.Finite.equiv (residueEquiv k (V.presheaf.stalk x.val)).toLinearEquiv
  have he : finrank k (V.residueField x.val) = finrank k (ResidueField (completedStalk x.val)) :=
    (residueEquiv k (V.presheaf.stalk x.val)).toLinearEquiv.finrank_eq
  have := (Normalization.local_of_powers _ hq (completed_powers ν q k hi hp x)).1
  rw [he]
  exact Normalization.colength_of_perfectParameter
    (perfect_completedBase ν k x.val (fun _ h ↦ hi h) h)

end Ramification.Curve
