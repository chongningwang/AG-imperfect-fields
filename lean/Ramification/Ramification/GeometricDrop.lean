/-
Copyright (c) 2026 The Ramification contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Ramification contributors
-/
module

public import Ramification.GenusSmoothness
public import Curves.GeometricStage
public import Ramification.ExactGenus
public import Curves.Tate

/-! # Geometric delta, the intermediate genus, and the one-singularity case of B(3) -/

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

omit [IsRegular X] [f.IsOver (Spec (.of k))] in
include hd in
theorem genusDrop_comparison :
    let _ := f.functionFieldMap.hom.toAlgebra
    let _ := d.overK
    let _ := d.curve
    genusDrop k f d + d.Z.genus k = X.genus k ∧
    genusDrop k f d ≤ (Curves.geometricDeltas k X).sum ∧
    (genusDrop k f d = (Curves.geometricDeltas k X).sum ↔ Smooth (d.Z ↘ Spec (.of k))) := by
  intro _ _ _
  have := d.regular
  have := d.πDominant
  have := d.πFinite
  have := d.πOver
  have := d.hOver
  have := d.hFinite
  have := d.hDominant
  have := geometric_cover d.π k
  let _ : Algebra k k := (iterateFrobenius k p e).toAlgebra
  have := Curves.ConstantExtension.integral k k X
  have := curve k k X
  obtain ⟨ν, hn, hf, hm, fac⟩ := twist_modification k d.π p e d.purelyInseparable
    (d.insepDegree.trans hd)
  have h := twist_comparison k X p e ν
  have hg := stage_genus k k X ν
  have heq : genusDrop k f d = (Curves.Modification.deltas ν k).sum := by
    unfold genusDrop
    rw [← hg, Nat.add_sub_cancel]
  rw [heq]
  exact ⟨hg, h⟩

omit [IsRegular X] [f.IsOver (Spec (.of k))] in
include hd in
theorem geometricGenus_comparison :
    let _ := f.functionFieldMap.hom.toAlgebra
    let _ := d.overK
    let _ := d.curve
    Curves.geometricGenus k X ≤ d.Z.genus k ∧
    (Curves.geometricGenus k X = d.Z.genus k ↔ Smooth (d.Z ↘ Spec (.of k))) := by
  intro _ _ _
  obtain ⟨hs, hl, heq⟩ := genusDrop_comparison k f hd d
  have hg := Curves.geometricDeltas_genus k X
  rw [← heq]
  omega

include hd he in
theorem smooth_iff_vanish_of_total
    (hu : 2 * (Curves.geometricDeltas k X).sum < p ^ e * (p - 1)) :
    Smooth (X ↘ Spec (.of k)) ↔ HigherOddVanish (coverLoss k f (fun _ ↦ inferInstance)) := by
  let _ := f.functionFieldMap.hom.toAlgebra
  obtain ⟨d⟩ := exists_separableFactor k f
  exact smooth_iff_vanish_of_drop k f he hd d
    (lt_of_le_of_lt (Nat.mul_le_mul_left 2 (genusDrop_comparison k f hd d).2.1) hu)

include hd he in
theorem smooth_iff_vanish_of_single (hs : (Curves.geometricDeltas k X).card ≤ 1)
    (hu : ∀ δ ∈ Curves.geometricDeltas k X, 2 * δ < p ^ e * (p - 1)) :
    Smooth (X ↘ Spec (.of k)) ↔ HigherOddVanish (coverLoss k f (fun _ ↦ inferInstance)) := by
  by_cases hz : Curves.geometricDeltas k X = 0
  · have := (Curves.geometricDeltas_zero k X).mp hz
    exact iff_of_true this (coverLoss_vanish_of_smooth k f _)
  have h1 := Multiset.card_pos.mpr hz
  obtain ⟨δ, hδ⟩ := Multiset.card_eq_one.mp (le_antisymm hs h1)
  apply smooth_iff_vanish_of_total k f he hd
  rw [hδ, Multiset.sum_singleton]
  exact hu δ (by simp [hδ])

omit [IsRegular X] [f.IsOver (Spec (.of k))] in
include he in
theorem stableModel_geometric_sum {a : ℝ → ℝ} {D : Multiset ℕ}
    (h : StableModel k f p e a D) : D.sum = (Curves.geometricDeltas k X).sum := by
  obtain ⟨d, hd, ν, hn, hf, hm, fac, hi, hw, hsep, rfl, rfl⟩ := h
  let _ := f.functionFieldMap.hom.toAlgebra
  let _ := d.overK
  have := d.curve
  have := d.regular
  have := d.πDominant
  have := d.πFinite
  have := d.πOver
  let _ : Algebra k k := (iterateFrobenius k p e).toAlgebra
  have := Curves.ConstantExtension.integral k k X
  have := curve k k X
  have hs := smooth_normalized_of_support k (X := X) (p := p) he ν hi hsep
  rw [branchDeltas_sum k ν _ hi (pow_pos (expChar_pos k p) e) hw
    (fun x hx ↦ equiresidual_of_separable k ν _ hi hw x rfl (hsep x hx))]
  rw [← (genusDrop_comparison k f hd d).2.2.mpr hs]
  unfold genusDrop
  rw [deltaSum_genus k d.π ν hi, Nat.add_sub_cancel_left]

end Ramification.Curve
