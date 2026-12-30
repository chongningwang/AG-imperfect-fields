/-
Copyright (c) 2026 The Ramification contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Ramification contributors
-/
module

public import Ramification.NaturalResidue
public import Ramification.TheoremBOne

/-! # The genus congruence with the natural conductor residue -/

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
  {p e : ℕ} [Fact p.Prime] [CharP k p]

variable (he : 0 < e)
  (hd : let _ := f.functionFieldMap.hom.toAlgebra
        Field.finInsepDegree Y.functionField X.functionField = p ^ e)
  (d : SeparableFactor k f)

include hd he in
theorem naturalResidue_genus :
    ∃ C : ℕ, naturalResidue k f (fun _ ↦ inferInstance) + 2 * genusDrop k f d = p ^ e * C := by
  obtain ⟨C, h⟩ := coverResidue_genus k f he hd d
  rw [← naturalResidue_eq, eq_sub_iff_add_eq] at h
  exact ⟨C, by exact_mod_cast h⟩

include hd he in
theorem naturalResidue_modEq :
    2 * genusDrop k f d / (p - 1) ≡
      (p ^ e - 1) / (p - 1) * naturalResidue k f (fun _ ↦ inferInstance) [MOD p ^ e] := by
  obtain ⟨C, h⟩ := naturalResidue_genus k f he hd d
  exact genus_modEq_pow Fact.out (tate_factor k p f d) h

include hd he in
theorem naturalResidue_dvd :
    p ^ e ∣ naturalResidue k f (fun _ ↦ inferInstance) + 2 * genusDrop k f d :=
  naturalResidue_genus k f he hd d

include hd he in
theorem naturalResidue_zero_dvd (h : coverResidue k f (fun _ ↦ inferInstance) = 0) :
    p ^ e ∣ 2 * genusDrop k f d := by
  have H := naturalResidue_dvd k f he hd d
  rw [← naturalResidue_eq, Nat.cast_eq_zero] at h
  rwa [h, zero_add] at H

end Ramification.Curve
