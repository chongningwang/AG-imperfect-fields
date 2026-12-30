/-
Copyright (c) 2026 The Ramification contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Ramification contributors
-/
module

public import Ramification.TheoremBTwo

/-! # A uniform finite cutoff in Theorem B(2) -/

@[expose] public section
noncomputable section

open CategoryTheory MonoidalCategory AlgebraicGeometry TauCeti.AlgebraicGeometry
open AlgebraicGeometry.Scheme.Modules Curves.Cover Curves.ConstantExtension

universe u

namespace Ramification.Curve

attribute [local instance] Curves.ConstantExtension.over

/-- One cutoff for all covers of a prescribed inseparable degree. -/
def IsRecoveryCutoff (p e n : ℕ) : Prop :=
  ∀ {f g a b : ℝ → ℝ} {D E : Multiset ℕ},
    FiniteBranchData p e f a D → FiniteBranchData p e g b E →
    (∀ r, 1 ≤ r → r ≤ n → iteratedDeriv (2 * r + 1) f 0 = iteratedDeriv (2 * r + 1) g 0) →
      a = b ∧ D = E

theorem exists_cutoff (p e : ℕ) [Fact p.Prime] : ∃ n, IsRecoveryCutoff p e n :=
  finite_recovery (Fact.out : p.Prime).one_lt e

def recoveryCutoff (p e : ℕ) [Fact p.Prime] : ℕ := (exists_cutoff p e).choose

theorem recoveryCutoff_spec (p e : ℕ) [Fact p.Prime] :
    IsRecoveryCutoff p e (recoveryCutoff p e) :=
  (exists_cutoff p e).choose_spec

variable (k : Type u) [Field k] {X Y : Scheme.{u}}
  [X.Over (Spec (.of k))] [X.IsCurveOver k] [IsRegular X]
  [Y.Over (Spec (.of k))] [Y.IsCurveOver k] [IsRegular Y]
  (f : X ⟶ Y) [IsDominant f] [IsFinite f] [f.IsOver (Spec (.of k))]

variable [GeometricallyIntegral (X ↘ Spec (.of k))]

variable {p e : ℕ} [Fact p.Prime] [CharP k p]
  (he : 0 < e)
  (hd : let _ := f.functionFieldMap.hom.toAlgebra
        Field.finInsepDegree Y.functionField X.functionField = p ^ e)
  (hb : ∀ δ ∈ Curves.geometricDeltas k X, 2 * δ < min (2 * p ^ e) (p ^ e + p * (p - 2)))

universe v

variable (l : Type v) [Field l] {U V : Scheme.{v}}
  [U.Over (Spec (.of l))] [U.IsCurveOver l] [IsRegular U]
  [V.Over (Spec (.of l))] [V.IsCurveOver l] [IsRegular V]
  (ψ : U ⟶ V) [IsDominant ψ] [IsFinite ψ] [ψ.IsOver (Spec (.of l))]
  [GeometricallyIntegral (U ↘ Spec (.of l))] [CharP l p]
  (hd' : let _ := ψ.functionFieldMap.hom.toAlgebra
         Field.finInsepDegree V.functionField U.functionField = p ^ e)
  (hb' : ∀ δ ∈ Curves.geometricDeltas l U, 2 * δ < min (2 * p ^ e) (p ^ e + p * (p - 2)))

include he hd hb hd' hb' in
theorem theoremB_finite
    (obs : ∀ r, 1 ≤ r → r ≤ recoveryCutoff p e →
      iteratedDeriv (2 * r + 1) (coverLoss k f (fun _ ↦ inferInstance)) 0 =
        iteratedDeriv (2 * r + 1) (coverLoss l ψ (fun _ ↦ inferInstance)) 0) :
    normalizationPart k f (fun _ ↦ inferInstance) = normalizationPart l ψ (fun _ ↦ inferInstance) ∧
      Curves.geometricDeltas k X = Curves.geometricDeltas l U :=
  recoveryCutoff_spec p e (recovery_data k f he hd hb) (recovery_data l ψ he hd' hb') obs

end Ramification.Curve
