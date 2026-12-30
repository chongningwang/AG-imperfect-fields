/-
Copyright (c) 2026 The Ramification contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Ramification contributors
-/
module

public import Ramification.LocalFactor
public import Ramification.NormalizationResidue

/-! # Intrinsic raw Smith polynomials on completed branches -/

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

open Polynomial

theorem exists_localSmith (x : closedPoints V) :
    ∃ F : ℕ[X], F.eval 1 = q * finrank k (V.residueField x.val) ∧
      F.derivative.eval 1 = completedDelta ν k x.val ∧
      F.natDegree = localConductor k ν hi x ⌈/⌉ q ∧
      ∀ t, atExp (smithFactor F) (q * t) =
        Real.exp (-normalizationLocalLoss ν q k hi hq hp x t) := by
  have := Curves.closedPoint_dvr k x
  have : Module.Finite k (ResidueField (V.presheaf.stalk x.val)) :=
    Curves.finite_residueField k x
  have := (completed_spec ν k x.val (fun _ h ↦ hi h)).1
  have := Module.Finite.equiv (residueEquiv k (V.presheaf.stalk x.val)).toLinearEquiv
  have he : finrank k (V.residueField x.val) = finrank k (ResidueField (completedStalk x.val)) :=
    (residueEquiv k (V.presheaf.stalk x.val)).toLinearEquiv.finrank_eq
  obtain ⟨z, hz⟩ := IsDiscreteValuationRing.exists_irreducible (completedStalk x.val)
  let H := completed_powers ν q k hi hp x
  let r := Normalization.Parameter.ofUniformizer hq H z hz
  have hl : normalizationLocalLoss ν q k hi hq hp x = r.loss := Normalization.loss_eq hq H r
  rw [he, hl]
  exact ⟨r.polynomial, r.polynomial_one, r.polynomial_derivative, r.polynomial_degree,
    r.factor_loss⟩

def localSmith (x : closedPoints V) : ℕ[X] := (exists_localSmith k ν q hi hq hp x).choose

theorem localSmith_one (x : closedPoints V) :
    (localSmith k ν q hi hq hp x).eval 1 = q * finrank k (V.residueField x.val) :=
  (exists_localSmith k ν q hi hq hp x).choose_spec.1

theorem localSmith_derivative (x : closedPoints V) :
    (localSmith k ν q hi hq hp x).derivative.eval 1 = completedDelta ν k x.val :=
  (exists_localSmith k ν q hi hq hp x).choose_spec.2.1

theorem localSmith_degree (x : closedPoints V) :
    (localSmith k ν q hi hq hp x).natDegree = localConductor k ν hi x ⌈/⌉ q :=
  (exists_localSmith k ν q hi hq hp x).choose_spec.2.2.1

theorem localSmith_loss (x : closedPoints V) (t : ℝ) :
    atExp (smithFactor (localSmith k ν q hi hq hp x)) (q * t) =
      Real.exp (-normalizationLocalLoss ν q k hi hq hp x t) :=
  (exists_localSmith k ν q hi hq hp x).choose_spec.2.2.2 t

end Ramification.Curve
