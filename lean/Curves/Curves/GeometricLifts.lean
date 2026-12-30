/-
Copyright (c) 2026 The Curves contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Ramification contributors
-/
module

public import Curves.TwistDenominator

/-! # Powers on geometrically integral curves -/

@[expose] public section
noncomputable section

open CategoryTheory Limits AlgebraicGeometry TauCeti.AlgebraicGeometry MonoidalCategory
open AlgebraicGeometry.Scheme.Modules

universe u

namespace Curves.PowerSpan

open Module Modification

open ConstantExtension
open scoped TensorProduct
attribute [local instance] ConstantExtension.over

variable (k : Type u) [Field k] {X Z : Scheme.{u}}
  [X.Over (Spec (.of k))] [X.IsCurveOver k] [Z.Over (Spec (.of k))]
  (p e : ℕ) [Fact p.Prime] [CharP k p]
  [GeometricallyIntegral (X ↘ Spec (.of k))]

theorem geometric_lifts (x : X) : Lifts k (p ^ e) (X.presheaf.stalk x) := by
  let _ : Algebra k k := (iterateFrobenius k p e).toAlgebra
  have := ConstantExtension.integral k k X
  have hK := constants_powers k p e
  let hx := Scheme.natCast_eq_zero_of_hom (X ↘ Spec (.of k))
    (Scheme.natCast_spec_eq_zero (CommRingCat.of k) (p := p))
  let a := X.iterateFrobenius p hx e
  have comm : a ≫ X ↘ Spec (.of k) = (X ↘ Spec (.of k)) ≫ Spec.algebraMap k k := by
    change _ = _ ≫ Spec.map (CommRingCat.ofHom (iterateFrobenius k p e))
    rw [Scheme.Spec_map_iterateFrobenius, ← Scheme.iterateFrobenius_naturality hx]
  let ν : X ⟶ base k k X := pullback.lift a (X ↘ Spec (.of k)) comm
  have : ν.IsOver (Spec (.of k)) := ⟨pullback.lift_snd ..⟩
  have fac : ν ≫ projection k k X = a := pullback.lift_fst ..
  have ht := HasPowers.baseChange_homeomorph _ (square k k X) hK
  have : Surjective (projection k k X) := ⟨ht.surjective⟩
  have : Surjective ν := by
    constructor
    intro y
    refine ⟨projection k k X y, ht.injective ?_⟩
    change (ν ≫ projection k k X) _ = _
    rw [fac, Scheme.iterateFrobenius_apply]
  obtain ⟨i, hi⟩ := stalk_power k p e _ hx fac x
  have he (d) : stalkAlg k ν x (((projection k k X).stalkMap (ν x)).hom d) =
      i d ^ p ^ e := by
    have h := hi d
    rw [Scheme.Hom.stalkMap_comp] at h
    exact h
  exact (projection_image k k X hK (ν x) (stalkAlg k ν x).toLinearMap
    (ν.stalkMap_injective_of_isDominant x) i he (fun f ↦ ⟨f, fun _ ↦ rfl⟩)).2

theorem geometric_lifts_prime (x : X) : Lifts k p (X.presheaf.stalk x) := by
  simpa using geometric_lifts k p 1 x

variable [Z.IsCurveOver k] [IsRegular X] [IsRegular Z]
  (π : X ⟶ Z) [π.IsOver (Spec (.of k))] [IsDominant π] [IsFinite π]
  (hp : Cover.FieldPowers π (p ^ e))
  (hd : let _ := π.functionFieldMap.hom.toAlgebra
        finrank Z.functionField X.functionField = p ^ e)

include hp hd in
theorem geometric_defect (x : closedPoints X) :
    FiniteDimensional k (Z.presheaf.stalk (π x.val) ⧸ defect k (p ^ e) (stalkAlg k π x.val)) ∧
      ∃ a : X.presheaf.stalk x.val, a ≠ 0 ∧ ∀ b, a ^ p ^ e * stalkAlg k π x.val b ∈
        powers k (p ^ e) (X.presheaf.stalk x.val) := by
  let _ := π.functionFieldMap.hom.toAlgebra
  have := expChar_of_injective_algebraMap (algebraMap k Z.functionField).injective p
  have hs : IsPurelyInseparable Z.functionField X.functionField :=
    (isPurelyInseparable_iff_pow_mem _ p).mpr fun z ↦ ⟨e, hp z⟩
  let _ : Algebra k k := (iterateFrobenius k p e).toAlgebra
  have := ConstantExtension.integral k k X
  have := curve k k X
  have hK := constants_powers k p e
  obtain ⟨ν, hn, hf, hm, ha⟩ := Cover.twist_modification k π p e hs hd
  have hi := (HasPowers.of_baseChange _ ν (square k k X) hK).1
  exact ⟨twist_finite k p e hK π ν _ ha hi x.val,
    twist_denominator k p e hK π ν _ ha hi x⟩

theorem geometric_defect_prime (x : closedPoints X) (h : Cover.FieldPowers π p)
    (h' : let _ := π.functionFieldMap.hom.toAlgebra
          finrank Z.functionField X.functionField = p) :
    FiniteDimensional k (Z.presheaf.stalk (π x.val) ⧸ defect k p (stalkAlg k π x.val)) ∧
      ∃ a : X.presheaf.stalk x.val, a ≠ 0 ∧ ∀ b, a ^ p * stalkAlg k π x.val b ∈
        powers k p (X.presheaf.stalk x.val) := by
  have H := geometric_defect k p 1 π (by rwa [pow_one]) (by rw [pow_one]; exact h') x
  rwa [pow_one] at H

end Curves.PowerSpan
