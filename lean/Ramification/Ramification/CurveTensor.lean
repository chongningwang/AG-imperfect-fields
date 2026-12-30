/-
Copyright (c) 2026 The Ramification contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Ramification contributors
-/
module

public import Curves.BranchCompletion
public import Ramification.FactorLoss
public import Ramification.TensorLoss

/-! # The local and global tensor losses on the intermediate curve -/

@[expose] public section
noncomputable section

open CategoryTheory MonoidalCategory AlgebraicGeometry TauCeti.AlgebraicGeometry
open AlgebraicGeometry.Scheme.Modules Curves.Cover Module

open IsLocalRing IsDedekindDomain Curves.Modification
open scoped AdicCompletionExtension

universe u

namespace Ramification.Curve

variable (k : Type u) [Field k] {Z Y W : Scheme.{u}}
  [Z.Over (Spec (.of k))] [Z.IsCurveOver k] [IsRegular Z]
  [Y.Over (Spec (.of k))] [Y.IsCurveOver k] [IsRegular Y]
  [W.Over (Spec (.of k))] [W.IsCurveOver k]
  (h : Z ⟶ Y) [IsDominant h] [IsFinite h] [h.IsOver (Spec (.of k))] (hs : Separable h)
  (ν : Z ⟶ W) [IsFinite ν] [IsModification ν] [ν.IsOver (Spec (.of k))]
  (q : ℕ) (hi : Function.Injective ν) (hq : 0 < q) (hp : StalkPowers ν q)

/-- Form the tensor map on the completed branch and compare its loss with the two
intrinsic summands at the same point. -/
def tensorAt (x : closedPoints Z) :
    {L : ℝ → ℝ // L = factorLocalLoss k h hs ν q hi hq hp x} := by
  let y := onClosed h x
  let _ := localAction h y.val
  let _ := h.functionFieldMap.hom.toAlgebra
  have : IsScalarTower (Y.presheaf.stalk y.val) Y.functionField Z.functionField :=
    .of_algebraMap_eq fun _ ↦ rfl
  have := flat k h
  have := finiteExtension h
  have : Algebra.IsSeparable Y.functionField Z.functionField := hs
  have := Curves.closedPoint_dvr k y
  let A := Y.presheaf.stalk y.val
  let B := integralClosure A Z.functionField
  have := IsIntegralClosure.isDedekindDomain A Y.functionField Z.functionField B
  have := IsIntegralClosure.isFractionRing_of_finite_extension A Y.functionField Z.functionField B
  have := IsIntegralClosure.finite A Y.functionField Z.functionField B
  have := FaithfulSMul.of_field_isFractionRing A B Y.functionField Z.functionField
  let r := (exists_branchEquiv h k y).choose ⟨x, rfl⟩
  let v := IsDiscreteValuationRing.maximalIdeal A
  let w : HeightOneSpectrum B := ⟨r.val, r.property.1,
    Ideal.ne_bot_of_mem_primesOver v.ne_bot r.property⟩
  have : w.asIdeal.LiesOver v.asIdeal := r.property.2
  let loc := ((exists_branchEquiv h k y).choose_spec ⟨x, rfl⟩).1
  let _ := loc.choose
  have : IsLocalization.AtPrime (Z.presheaf.stalk x.val) w.asIdeal := loc.choose_spec.2
  have := Curves.closedPoint_dvr k x
  have : Module.Finite k (ResidueField (Z.presheaf.stalk x.val)) :=
    Curves.finite_residueField k x
  have := (completed_spec ν k x.val (fun _ a ↦ hi a)).1
  have := Module.Finite.equiv (residueEquiv k (Z.presheaf.stalk x.val)).toLinearEquiv
  let O := v.adicCompletionIntegers Y.functionField
  let F := v.adicCompletion Y.functionField
  let E := w.adicCompletion Z.functionField
  let S := w.adicCompletionIntegers Z.functionField
  let e := (Curves.branchCompletionEquiv Z.functionField w (Z.presheaf.stalk x.val)).trans
    (IsIntegralClosure.equiv O S E (integralClosure O E)).toRingEquiv
  let ha := completed_powers ν q k hi hp x
  exact ⟨Dedekind.tensorLoss O F E e hq ha, Dedekind.tensorLoss_eq O F E e hq ha⟩

theorem tensorAt_eq_factorLocalLoss :
    (fun x ↦ (tensorAt k h hs ν q hi hq hp x).val) = factorLocalLoss k h hs ν q hi hq hp :=
  funext fun x ↦ (tensorAt k h hs ν q hi hq hp x).property

theorem finite_support_tensorAt :
    (Function.support fun x ↦ (tensorAt k h hs ν q hi hq hp x).val).Finite := by
  rw [tensorAt_eq_factorLocalLoss]
  exact finite_support_factorLocalLoss k h hs ν q hi hq hp

/-- The residue-degree weighted sum of the local tensor losses. -/
def tensorLoss (t : ℝ) : ℝ :=
  ∑ᶠ x : closedPoints Z, (finrank k (Z.residueField x.val) : ℝ) *
    (tensorAt k h hs ν q hi hq hp x).val t

theorem tensorLoss_eq_factorLoss :
    tensorLoss k h hs ν q hi hq hp = factorLoss k h hs ν q hi hq hp := by
  funext t
  simp only [tensorLoss, factorLoss, (tensorAt k h hs ν q hi hq hp _).property]

end Ramification.Curve
