/-
Copyright (c) 2026 The Ramification contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Ramification contributors
-/
module

public import Ramification.DefectGrowth
public import Ramification.GeometricDrop

/-! # Stabilization under the pointwise bound of Lemma 4.4 -/

@[expose] public section
noncomputable section

open CategoryTheory MonoidalCategory AlgebraicGeometry TauCeti.AlgebraicGeometry
open Curves.Modification AlgebraicGeometry.Scheme.Modules Curves.Cover Curves.ConstantExtension

universe u

namespace Ramification.Curve

attribute [local instance] Curves.ConstantExtension.over

variable (k : Type u) [Field k] {X Y : Scheme.{u}}
  [X.Over (Spec (.of k))] [X.IsCurveOver k] [IsRegular X]
  [Y.Over (Spec (.of k))] [Y.IsCurveOver k] [IsRegular Y]
  (f : X ⟶ Y) [IsDominant f] [IsFinite f] [f.IsOver (Spec (.of k))]

variable [GeometricallyIntegral (X ↘ Spec (.of k))]

variable {p e : ℕ} [Fact p.Prime] [CharP k p]

variable (he : 0 < e)
  (hd : let _ := f.functionFieldMap.hom.toAlgebra
        Field.finInsepDegree Y.functionField X.functionField = p ^ e)
  (hb : ∀ δ ∈ Curves.geometricDeltas k X, 2 * δ < p ^ e * (p - 1))
  (d : SeparableFactor k f)

omit [f.IsOver (Spec (.of k))] in
include hd he hb in
theorem stabilization :
    let _ := f.functionFieldMap.hom.toAlgebra
    let _ := d.overK
    Smooth (d.Z ↘ Spec (.of k)) ∧
      ∃ a, StableModel k f p e a (Curves.geometricDeltas k X) := by
  intro _ _
  have := d.curve
  have := d.regular
  have := d.πDominant
  have := d.πFinite
  have := d.πOver
  have := d.hOver
  have := d.hFinite
  have := d.hDominant
  let _ : Algebra k k := (iterateFrobenius k p e).toAlgebra
  have := Curves.ConstantExtension.integral k k X
  have := curve k k X
  obtain ⟨ν, hn, hf, hm, fac⟩ := twist_modification k d.π p e d.purelyInseparable
    (d.insepDegree.trans hd)
  obtain ⟨hi, hw, _⟩ := riemannHurwitz_of_twist_map k f (p := p) e d ν
  have := geometric_cover d.π k
  have := expChar_of_injective_algebraMap (algebraMap k d.Z.functionField).injective p
  have hp := FieldPowers.of_purelyInseparable d.π (p := p) (e := e)
    d.purelyInseparable (d.insepDegree.trans hd)
  obtain ⟨j, hj⟩ := inverse_constants k p e
  have hsep := separable_at_support k d.π (frobenius_powers k p e) ν _ fac hi hw hp
    (d.insepDegree.trans hd) he j hj hb
  have hD := branchDeltas_twist k (X := X) (p := p) he ν hi hsep
  exact ⟨smooth_normalized_of_support k (X := X) (p := p) he ν hi hsep,
    _, d, hd, ν, hn, hf, hm, fac, hi, hw, hsep, rfl, hD.symm⟩

include hd he hb in
theorem stableModel_bound :
    ∃ a, StableModel k f p e a (Curves.geometricDeltas k X) := by
  obtain ⟨d⟩ := exists_separableFactor k f
  exact (stabilization k f he hd hb d).2

omit [f.IsOver (Spec (.of k))] in
include hd he hb in
theorem genusDrop_stable : genusDrop k f d = (Curves.geometricDeltas k X).sum :=
  (genusDrop_comparison k f hd d).2.2.mpr (stabilization k f he hd hb d).1

omit [f.IsOver (Spec (.of k))] in
include hd he hb in
theorem geometricGenus_stable :
    let _ := f.functionFieldMap.hom.toAlgebra
    let _ := d.overK
    let _ := d.curve
    Curves.geometricGenus k X = d.Z.genus k :=
  (geometricGenus_comparison k f hd d).2.mpr (stabilization k f he hd hb d).1

include hd he in
theorem stableModel_genus_bound (hg : 2 * X.genus k < p ^ e * (p - 1)) :
    ∃ a, StableModel k f p e a (Curves.geometricDeltas k X) :=
  stableModel_bound k f he hd fun _ hδ ↦
    lt_of_le_of_lt (Nat.mul_le_mul_left 2 (Curves.geometricDelta_le_genus k X hδ)) hg

end Ramification.Curve
