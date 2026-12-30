/-
Copyright (c) 2026 The Curves contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Ramification contributors
-/
module

public import Curves.TwistDefect

/-! # A common denominator on the normalized twist -/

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
  [Algebra k k] (hK : HasPowers (p ^ e) (algebraMap k k))
  [Z.IsCurveOver k] [(base k k X).IsCurveOver k]
  (π : X ⟶ Z) [π.IsOver (Spec (.of k))] [IsDominant π]
  (ν : Z ⟶ base k k X) [ν.IsOver (Spec (.of k))] [IsModification ν]
  (hx : (p : Γ(X, ⊤)) = 0)
  (ha : π ≫ ν ≫ projection k k X = X.iterateFrobenius p hx e)

variable [IsRegular X] [IsFinite π] [IsFinite ν]

include hK ha in
theorem twist_denominator (hi : Function.Injective ν) (x : closedPoints X) :
    ∃ a : X.presheaf.stalk x.val, a ≠ 0 ∧ ∀ b, a ^ p ^ e * stalkAlg k π x.val b ∈
      powers k (p ^ e) (X.presheaf.stalk x.val) := by
  have : Surjective (projection k k X) :=
    ⟨(HasPowers.baseChange_homeomorph _ (square k k X) hK).surjective⟩
  obtain ⟨i, hi'⟩ := composite_power k p e π ν _ hx ha x.val
  let z := Cover.onClosed π x
  let y := Cover.onClosed ν z
  let w : closedPoints X := ⟨_, projection_closed k k X hK y⟩
  let D := X.presheaf.stalk w.val
  let A := (base k k X).presheaf.stalk y.val
  let B := Z.presheaf.stalk z.val
  have := Scheme.IsCurveOver.isNoetherian k (base k k X)
  have := closedPoint_dvr k w
  let r : D →+* A := ((projection k k X).stalkMap y.val).hom
  let j : A →+* B := (ν.stalkMap z.val).hom
  let _ := r.toAlgebra
  let _ := j.toAlgebra
  let _ := (j.comp r).toAlgebra
  have : IsScalarTower D A B := .of_algebraMap_eq fun _ ↦ rfl
  have : IsScalarTower k A B := stalkTower ν k z.val
  have : IsLocalHom (algebraMap D A) :=
    inferInstanceAs (IsLocalHom ((projection k k X).stalkMap y.val).hom)
  let M := B ⧸ (1 : Submodule A B)
  have : FiniteDimensional k M := finite_localQuotient ν k z.val (fun _ h ↦ hi h)
  have : Module.Finite A M := Module.Finite.of_restrictScalars_finite k _ _
  have : IsArtinian A M := isArtinian_of_tower k inferInstance
  obtain ⟨d, hn, hd⟩ := TateLocal.denominator_of_colength D A B
  refine ⟨i d, fun h ↦ hn (i.injective (h.trans (map_zero i).symm)), fun b ↦ ?_⟩
  erw [← hi' d, ← map_mul, ← (twist_range k p e hK π ν hx ha x.val).1]
  have hb := hd b
  rw [Submodule.one_eq_range] at hb
  obtain ⟨t, ht⟩ := hb
  exact ⟨t, congrArg (stalkAlg k π x.val) ht⟩

end Curves.PowerSpan
