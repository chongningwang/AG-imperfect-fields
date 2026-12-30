/-
Copyright (c) 2026 The Ramification contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Ramification contributors
-/
module

public import Ramification.TheoremBTwo
public import Ramification.EvenRecovery
public import Ramification.CircleCover

/-! # Corollary 5.4. Recovery from the even derivatives -/

@[expose] public section
noncomputable section

open CategoryTheory MonoidalCategory AlgebraicGeometry TauCeti.AlgebraicGeometry
open AlgebraicGeometry.Scheme.Modules Curves.Cover Curves.ConstantExtension

universe u

namespace Ramification.Curve

attribute [local instance] Curves.ConstantExtension.over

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

include he hd hb in
theorem even_branch_data :
    HasBranchData p e (coverLoss k f (fun _ ↦ inferInstance))
      (normalizationPart k f (fun _ ↦ inferInstance)) (Curves.geometricDeltas k X) := by
  obtain ⟨S, hs, hv, _⟩ := recovery_data k f he hd hb
  exact ⟨S, hs, hv⟩

omit [CharP k p] in
include he hd in
theorem circle_remainder (hh : SimpleFactor k f) :
    CircleLoss (coverLoss k f (fun _ ↦ inferInstance) -
      normalizationPart k f (fun _ ↦ inferInstance)) := by
  rw [normalizationPart, sub_sub_cancel]
  exact circle_part k f (inseparable_of_degree k f (Fact.out : p.Prime) he hd) hh

universe v

variable (l : Type v) [Field l] {U V : Scheme.{v}}
  [U.Over (Spec (.of l))] [U.IsCurveOver l] [IsRegular U]
  [V.Over (Spec (.of l))] [V.IsCurveOver l] [IsRegular V]
  (ψ : U ⟶ V) [IsDominant ψ] [IsFinite ψ] [ψ.IsOver (Spec (.of l))]
  [GeometricallyIntegral (U ↘ Spec (.of l))] [CharP l p]
  {m : ℕ} (hm : 0 < m)
  (hd' : let _ := ψ.functionFieldMap.hom.toAlgebra
         Field.finInsepDegree V.functionField U.functionField = p ^ m)
  (hb' : ∀ δ ∈ Curves.geometricDeltas l U, 2 * δ < min (2 * p ^ m) (p ^ m + p * (p - 2)))

variable (hh : SimpleFactor k f) (hh' : SimpleFactor l ψ)
  (obs : SameEven (coverLoss k f (fun _ ↦ inferInstance))
    (coverLoss l ψ (fun _ ↦ inferInstance)))

include he hd hb hm hd' hb' hh hh' obs

theorem coverLoss_of_even :
    coverLoss k f (fun _ ↦ inferInstance) = coverLoss l ψ (fun _ ↦ inferInstance) :=
  (even_branch_data k f he hd hb).even (even_branch_data l ψ hm hd' hb')
    (Fact.out : p.Prime).one_lt (circle_remainder k f he hd hh)
    (circle_remainder l ψ hm hd' hh') obs

theorem corollaryFiveFour :
    bivariateLoss k f (fun _ ↦ inferInstance) = bivariateLoss l ψ (fun _ ↦ inferInstance) ∧
      Curves.geometricDeltas k X = Curves.geometricDeltas l U ∧
      (¬ Smooth (X ↘ Spec (.of k)) → p ^ e = p ^ m) := by
  have h := coverLoss_of_even k f he hd hb l ψ hm hd' hb' hh hh' obs
  exact ⟨theoremB_bivariate k f he hd hb l ψ hm hd' hb' h,
    (theoremB_two k f he hd hb l ψ hm hd' hb' (by rw [h]; exact fun _ _ ↦ rfl)).2⟩

end Ramification.Curve
