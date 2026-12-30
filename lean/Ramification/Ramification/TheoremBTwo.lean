/-
Copyright (c) 2026 The Ramification contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Ramification contributors
-/
module

public import Ramification.Bivariate

/-! # Theorem B(2) and Corollary 4.5 for finite covers -/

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

theorem recovery_bound (e : ℕ) :
    min (2 * p ^ e) (p ^ e + p * (p - 2)) ≤ p ^ e * (p - 1) := by
  by_cases h : p = 2
  · subst p
    simp
  · have hp := (Fact.out : p.Prime).two_le
    apply min_le_of_left_le
    rw [mul_comm 2]
    exact Nat.mul_le_mul_left _ (by omega)

include he hd hb in
theorem recovery_data :
    FiniteBranchData p e (coverLoss k f (fun _ ↦ inferInstance))
      (normalizationPart k f (fun _ ↦ inferInstance)) (Curves.geometricDeltas k X) := by
  have hm := canonical_stableModel k f (fun _ ↦ inferInstance) he hd
    (fun δ hδ ↦ lt_of_lt_of_le (hb δ hδ) (recovery_bound e))
  exact (stableModel_spec k f hm he).2.2 hb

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

include he hd hb hm hd' hb' in
/-- Recovery from the higher odd derivatives with independently specified degrees. -/
theorem theoremB_two
    (obs : SameHigherOdd (coverLoss k f (fun _ ↦ inferInstance))
      (coverLoss l ψ (fun _ ↦ inferInstance))) :
    normalizationPart k f (fun _ ↦ inferInstance) = normalizationPart l ψ (fun _ ↦ inferInstance) ∧
      Curves.geometricDeltas k X = Curves.geometricDeltas l U ∧
      (¬ Smooth (X ↘ Spec (.of k)) → p ^ e = p ^ m) := by
  have h := canonical_stableModel k f (fun _ ↦ inferInstance) he hd
    (fun δ hδ ↦ lt_of_lt_of_le (hb δ hδ) (recovery_bound e))
  obtain ⟨S, hs, hv, _⟩ := recovery_data l ψ hm hd' hb'
  exact stableModel_recovery k f h he hb (d := m) ⟨S, hs, hv⟩ obs

include he hd hb hm hd' hb' in
theorem theoremB_bivariate
    (obs : coverLoss k f (fun _ ↦ inferInstance) = coverLoss l ψ (fun _ ↦ inferInstance)) :
    bivariateLoss k f (fun _ ↦ inferInstance) = bivariateLoss l ψ (fun _ ↦ inferInstance) := by
  have hn := (theoremB_two k f he hd hb l ψ hm hd' hb' (by rw [obs]; exact fun _ _ ↦ rfl)).1
  have hs : separablePart k f = separablePart l ψ := by
    unfold normalizationPart at hn
    rw [obs] at hn
    exact sub_right_injective hn
  funext t u
  rw [bivariateLoss, bivariateLoss, hn, hs]

include he hd in
theorem corollary_geometric_genus
    (hdeg : let _ := ψ.functionFieldMap.hom.toAlgebra
            Field.finInsepDegree V.functionField U.functionField = p ^ e)
    (hg : X.genus k = U.genus l) (hu : 2 * X.genus k < p ^ e * (p - 1))
    (obs : SameHigherOdd (coverLoss k f (fun _ ↦ inferInstance))
      (coverLoss l ψ (fun _ ↦ inferInstance))) :
    Curves.geometricGenus k X = Curves.geometricGenus l U := by
  obtain ⟨_, h⟩ := stableModel_genus_bound k f he hd hu
  obtain ⟨_, h'⟩ := stableModel_genus_bound l ψ he hdeg (hg ▸ hu)
  exact geometricGenus_recovery k f he l ψ obs h h' hg hu

end Ramification.Curve
