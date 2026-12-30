/-
Copyright (c) 2026 The Ramification contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Ramification contributors
-/
module

public import Ramification.ConductorTate
public import Ramification.CoverSymmetry
public import Ramification.GenusSmoothness
public import Curves.GeometricDescent

/-! # Theorem B(3) without a stabilization hypothesis -/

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

include hd he in
/-- Theorem B(3) for a positive inseparable exponent. The pointwise bound is
equivalent to the bound on twice the maximum geometric delta. -/
theorem theoremB_three
    (hb : ∀ δ ∈ Curves.geometricDeltas k X, 2 * δ < p ^ e * (p - 1)) :
    Smooth (X ↘ Spec (.of k)) ↔ HigherOddVanish (coverLoss k f (fun _ ↦ inferInstance)) := by
  refine ⟨fun _ ↦ coverLoss_vanish_of_smooth k f _, fun hv ↦ ?_⟩
  let _ := f.functionFieldMap.hom.toAlgebra
  obtain ⟨d⟩ := exists_separableFactor k f
  let _ := d.overK
  have := d.curve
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
  obtain ⟨hi, hw, _⟩ := riemannHurwitz_of_twist_map k f (p := p) e d ν
  have hq := pow_pos (expChar_pos k p) e
  have ht : IsTensorLoss k f p (tensorLoss k d.h d.separable ν (p ^ e) hi hq hw) :=
    ⟨d, e, hd, ν, hn, hf, hm, fac, hi, hw, rfl⟩
  have hs := inseparable_of_degree k f (Fact.out : p.Prime) he hd
  have hK := frobenius_powers k p e
  rw [coverLoss_eq_tensor k f _ hs ht, tensor_odd_iff k ν _ hi hq hw
    (twist_conductor k k X ν hK hi hw) d.h d.separable] at hv
  obtain ⟨j, hj⟩ := inverse_constants k p e
  exact smooth_of_twist_regular k (X := X) (p := p) he
    (regular_of_conductor_bound k k X ν hK hi hw hv
      (conductor_lt_geometric k k X ν hK hi hw j hj
        (mul_pos hq (Nat.sub_pos_of_lt (Fact.out : p.Prime).one_lt)) hb))

end Ramification.Curve
