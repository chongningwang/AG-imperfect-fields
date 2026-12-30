/-
Copyright (c) 2026 The Ramification contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Ramification contributors
-/
module

public import Ramification.CoverGenus

/-! # Genus recovery from the odd derivatives of a cover -/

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

variable (d : SeparableFactor k f)

include hd he in
theorem coverResidue_genus :
    ∃ C : ℕ, coverResidue k f (fun _ ↦ inferInstance) =
      (((p ^ e : ℕ) : ℝ) * C - 2 * genusDrop k f d) := by
  obtain ⟨C, h⟩ := cover_genus_formula k f d he hd
  exact ⟨C, tendsto_nhds_unique (coverResidue_spec k f _) h⟩

include hd he in
theorem cover_genus_modEq (ht : p - 1 ∣ 2 * genusDrop k f d) :
    ∃ R : ℤ, (R : ℝ) = coverResidue k f (fun _ ↦ inferInstance) ∧
      ((2 * genusDrop k f d / (p - 1) : ℕ) : ℤ) ≡
        (((p ^ e - 1) / (p - 1) : ℕ) : ℤ) * R [ZMOD p ^ e] := by
  obtain ⟨C, h⟩ := coverResidue_genus k f he hd d
  refine ⟨((p ^ e : ℕ) : ℤ) * C - 2 * genusDrop k f d, ?_, ?_⟩
  · rw [h]
    push_cast
    rfl
  · simpa only [Nat.cast_pow] using signed_genus_modEq (C := C)
      (pow_pos (Fact.out : p.Prime).pos e) (Nat.sub_one_dvd_pow_sub_one p e) ht rfl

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
theorem genusDrop_modEq (ht : p - 1 ∣ 2 * genusDrop k f d)
    (ht' : p - 1 ∣ 2 * genusDrop l ψ d') :
    genusDrop k f d ≡ genusDrop l ψ d' [MOD p ^ e * (p - 1) / 2] := by
  obtain ⟨C, hr⟩ := cover_genus_formula k f d he hd
  obtain ⟨C', hr'⟩ := cover_genus_formula l ψ d' he hd'
  exact signed_genus_of_odd (coverLoss_analytic k f _) (coverLoss_analytic l ψ _)
    h Fact.out he ht ht' hr hr'

include hd he hd' h in
theorem genusDrop_modEq_small (hs : p ≤ 3) :
    genusDrop k f d ≡ genusDrop l ψ d' [MOD p ^ e * (p - 1) / 2] :=
  genusDrop_modEq k f he hd d l ψ d' hd' h (small_prime_divisibility Fact.out hs _)
    (small_prime_divisibility Fact.out hs _)

end Ramification.Curve
