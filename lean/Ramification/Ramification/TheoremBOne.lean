/-
Copyright (c) 2026 The Ramification contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Ramification contributors
-/
module

public import Ramification.GenusRecovery
public import Curves.Tate

/-! # Theorem B(1) — genus recovery from the higher odd derivatives -/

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
/-- The boxed congruence of Theorem B(1) for the integer limiting residue. -/
theorem theoremB_genus :
    ∃ R : ℤ, (R : ℝ) = coverResidue k f (fun _ ↦ inferInstance) ∧
      ((2 * genusDrop k f d / (p - 1) : ℕ) : ℤ) ≡
        (((p ^ e - 1) / (p - 1) : ℕ) : ℤ) * R [ZMOD p ^ e] :=
  cover_genus_modEq k f he hd d (tate_factor k p f d)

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
/-- The recovery assertion of Theorem B(1), for any two regular intermediate models. -/
theorem theoremB_one :
    coverResidue k f (fun _ ↦ inferInstance) = coverResidue l ψ (fun _ ↦ inferInstance) ∧
      genusDrop k f d ≡ genusDrop l ψ d' [MOD p ^ e * (p - 1) / 2] :=
  ⟨coverResidue_eq k f _ l ψ _ h,
    genusDrop_modEq k f he hd d l ψ d' hd' h (tate_factor k p f d) (tate_factor l p ψ d')⟩

end Ramification.Curve
