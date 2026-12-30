/-
Copyright (c) 2026 The Curves contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Ramification contributors
-/
module

public import Curves.StalkProducts
public import Curves.PowerTensor
public import Curves.TwistModification
public import Curves.TwistTate

/-! # Pullback of powers on the stalk of a normalized twist -/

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

theorem constants_powers :
    let _ : Algebra k k := (iterateFrobenius k p e).toAlgebra
    HasPowers (p ^ e) (algebraMap k k) :=
  fun a ↦ ⟨a, by change iterateFrobenius k p e a = _; rw [iterateFrobenius_def]⟩

theorem stalk_transport (x y : X) (h : y = x) :
    ∃ i : X.presheaf.stalk y ≃ₐ[k] X.presheaf.stalk x,
      ∀ d, algebraMap (X.presheaf.stalk x) X.functionField (i d) =
        algebraMap (X.presheaf.stalk y) X.functionField d := by
  subst y
  exact ⟨AlgEquiv.refl, fun _ ↦ rfl⟩

theorem stalk_power (a : X ⟶ X) [IsDominant a] (hx : (p : Γ(X, ⊤)) = 0)
    (ha : a = X.iterateFrobenius p hx e) (x : X) :
    ∃ i : X.presheaf.stalk (a x) ≃ₐ[k] X.presheaf.stalk x,
      ∀ d, (a.stalkMap x).hom d = i d ^ p ^ e := by
  have := charP_of_injective_algebraMap (algebraMap k X.functionField).injective p
  obtain ⟨i, hi⟩ := stalk_transport k x (a x) (by rw [ha, Scheme.iterateFrobenius_apply])
  refine ⟨i, fun d ↦ IsFractionRing.injective _ X.functionField ?_⟩
  rw [map_pow, hi, ← Cover.pullback_powers k p e hx a ha]
  exact (a.functionFieldMap_algebraMap_stalk x d).symm

variable (π : X ⟶ Z) [π.IsOver (Spec (.of k))] [IsDominant π]
  {W : Scheme.{u}} [W.Over (Spec (.of k))] (ν : Z ⟶ W) [ν.IsOver (Spec (.of k))]
  [IsDominant ν]

theorem composite_power (r : W ⟶ X) [IsDominant r] (hx : (p : Γ(X, ⊤)) = 0)
    (ha : π ≫ ν ≫ r = X.iterateFrobenius p hx e) (x : X) :
    ∃ i : X.presheaf.stalk (r (ν (π x))) ≃ₐ[k] X.presheaf.stalk x,
      ∀ d, stalkAlg k π x (stalkAlg k ν (π x) ((r.stalkMap (ν (π x))).hom d)) =
        i d ^ p ^ e := by
  obtain ⟨i, hi⟩ := stalk_power k p e _ hx ha x
  refine ⟨i, fun d ↦ ?_⟩
  have h := hi d
  rw [Scheme.Hom.stalkMap_comp, Scheme.Hom.stalkMap_comp] at h
  exact h

theorem composite_injective [IsIntegral Z] [IsReduced W] (x : X) :
    Function.Injective ((stalkAlg k π x).toLinearMap.comp
      (stalkAlg k ν (π x)).toLinearMap) :=
  (π.stalkMap_injective_of_isDominant x).comp (ν.stalkMap_injective_of_isDominant (π x))

end Curves.PowerSpan
