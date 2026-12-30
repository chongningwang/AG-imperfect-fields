/-
Copyright (c) 2026 The Ramification contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Ramification contributors
-/
module

public import Ramification.SmallSupport
public import Ramification.ExactGenus

/-! # Recovery for inseparable degree equal to the characteristic -/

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


variable {a : ℝ → ℝ} (ha : StableModel k f p e a (Curves.geometricDeltas k X))
  (hu : ∀ δ ∈ Curves.geometricDeltas k X, 2 * δ < min (2 * p ^ e) (p ^ e + p * (p - 2)))

include he ha hu in
theorem stableModel_bivariate {d : ℕ} {b s r : ℝ → ℝ} {E : Multiset ℕ}
    (hg : HasBranchData p d (coverLoss k f (fun _ ↦ inferInstance)) b E)
    (hs : coverLoss k f (fun _ ↦ inferInstance) = s + a)
    (hr : coverLoss k f (fun _ ↦ inferInstance) = r + b) :
    ∀ t u, s t + a u = r t + b u :=
  (stableModel_data k f ha he hu).bivariate hg (Fact.out : p.Prime).one_lt hs hr

include he hd in
theorem stableModel_small_genus (hg : 2 * X.genus k < p * (p - 1)) :
    ∃ a, StableModel k f p e a (Curves.geometricDeltas k X) :=
  stableModel_of_support k f he hd (support_of_small_delta k fun _ hδ ↦
    lt_of_le_of_lt (Nat.mul_le_mul_left 2 (Curves.geometricDelta_le_genus k X hδ)) hg)

variable (h₁ : let _ := f.functionFieldMap.hom.toAlgebra
    Field.finInsepDegree Y.functionField X.functionField = p)
  (hb : ∀ δ ∈ Curves.geometricDeltas k X, 2 * δ < min (2 * p ^ 1) (p ^ 1 + p * (p - 2)))

include h₁ hb in
theorem theoremB_two_one :
    ∃ a, StableModel k f p 1 a (Curves.geometricDeltas k X) ∧
      ∀ {d : ℕ} {g b : ℝ → ℝ} {E : Multiset ℕ}, HasBranchData p d g b E →
        SameHigherOdd (coverLoss k f (fun _ ↦ inferInstance)) g →
        a = b ∧ Curves.geometricDeltas k X = E ∧ (¬ Smooth (X ↘ Spec (.of k)) → p = p ^ d) := by
  obtain ⟨a, h⟩ := stableModel_one k f h₁ hb
  refine ⟨a, h, fun hg obs ↦ ?_⟩
  simpa only [pow_one] using stableModel_recovery k f h (by decide) hb hg obs

include h₁ hb in
theorem finite_recovery_one :
    ∃ n : ℕ, ∀ {g b : ℝ → ℝ} {E : Multiset ℕ}, FiniteBranchData p 1 g b E →
      (∀ r, 1 ≤ r → r ≤ n →
        iteratedDeriv (2 * r + 1) (coverLoss k f (fun _ ↦ inferInstance)) 0 =
          iteratedDeriv (2 * r + 1) g 0) → Curves.geometricDeltas k X = E := by
  obtain ⟨_, h⟩ := stableModel_one k f h₁ hb
  obtain ⟨n, hn⟩ := stableModel_finite k f h (by decide) hb
  exact ⟨n, fun hg obs ↦ (hn hg obs).2⟩

universe v

variable (l : Type v) [Field l] {U V : Scheme.{v}}
  [U.Over (Spec (.of l))] [U.IsCurveOver l] [IsRegular U]
  [V.Over (Spec (.of l))] [V.IsCurveOver l] [IsRegular V]
  (ψ : U ⟶ V) [IsDominant ψ] [IsFinite ψ] [ψ.IsOver (Spec (.of l))]
  [GeometricallyIntegral (U ↘ Spec (.of l))] [CharP l p]
  (d' : SeparableFactor l ψ)
  (hd' : let _ := ψ.functionFieldMap.hom.toAlgebra
         Field.finInsepDegree V.functionField U.functionField = p ^ e)
  (h : SameHigherOdd (coverLoss k f (fun _ ↦ inferInstance))
    (coverLoss l ψ (fun _ ↦ inferInstance)))

include hd he hd' h in
theorem geometricGenus_small (hg : X.genus k = U.genus l)
    (hu : 2 * X.genus k < p * (p - 1)) :
    Curves.geometricGenus k X = Curves.geometricGenus l U := by
  obtain ⟨_, hs⟩ := stableModel_small_genus k f he hd hu
  obtain ⟨_, hs'⟩ := stableModel_small_genus l ψ he hd' (hg ▸ hu)
  exact geometricGenus_recovery k f he l ψ h hs hs' hg
    (lt_of_lt_of_le hu (Nat.mul_le_mul_right _ (Nat.le_self_pow he.ne' _)))

end Ramification.Curve
