/-
Copyright (c) 2026 The Ramification contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Ramification contributors
-/
module

public import Ramification.SmoothModel
public import Ramification.ExactGenus
public import Curves.Tate

/-! # Smoothness from odd derivatives under a bound on the total genus drop -/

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

omit [f.IsOver (Spec (.of k))] in
include hd he in
theorem smooth_iff_genusDrop_zero :
    Smooth (X ↘ Spec (.of k)) ↔ genusDrop k f d = 0 :=
  ⟨fun _ ↦ smooth_genusDrop_zero k f hd d, smooth_of_genusDrop_zero k f he hd d⟩

include hd he in
theorem degree_dvd_of_vanish
    (hv : HigherOddVanish (coverLoss k f (fun _ ↦ inferInstance))) :
    p ^ e ∣ 2 * genusDrop k f d := by
  obtain ⟨C, hr⟩ := cover_genus_formula k f d he hd
  have h := residue_zero_of_vanish (coverLoss_analytic k f _) hr hv
  exact ⟨C, by exact_mod_cast (sub_eq_zero.mp h).symm⟩

include hd he in
theorem drop_bound_of_vanish (hn : ¬ Smooth (X ↘ Spec (.of k)))
    (hv : HigherOddVanish (coverLoss k f (fun _ ↦ inferInstance))) :
    p ^ e * (p - 1) ≤ 2 * genusDrop k f d := by
  have hp := (Fact.out : p.Prime)
  have hc := ((Nat.coprime_self_sub_right hp.pos).mpr (Nat.coprime_one_right p)).pow_left e
  have hz := mt (smooth_iff_genusDrop_zero k f he hd d).mpr hn
  exact Nat.le_of_dvd (by omega) (hc.mul_dvd_of_dvd_of_dvd
    (degree_dvd_of_vanish k f he hd d hv) (tate_factor k p f d))

include hd he in
theorem smooth_iff_vanish_of_drop (hu : 2 * genusDrop k f d < p ^ e * (p - 1)) :
    Smooth (X ↘ Spec (.of k)) ↔ HigherOddVanish (coverLoss k f (fun _ ↦ inferInstance)) :=
  ⟨fun _ ↦ coverLoss_vanish_of_smooth k f _, fun hv ↦ by
    by_contra hn
    exact hu.not_ge (drop_bound_of_vanish k f he hd d hn hv)⟩

include hd he in
theorem smooth_iff_vanish_of_genus (hu : 2 * X.genus k < p ^ e * (p - 1)) :
    Smooth (X ↘ Spec (.of k)) ↔ HigherOddVanish (coverLoss k f (fun _ ↦ inferInstance)) := by
  let _ := f.functionFieldMap.hom.toAlgebra
  obtain ⟨d⟩ := exists_separableFactor k f
  exact smooth_iff_vanish_of_drop k f he hd d
    (lt_of_le_of_lt (Nat.mul_le_mul_left 2 (genusDrop_le k f d)) hu)

end Ramification.Curve
