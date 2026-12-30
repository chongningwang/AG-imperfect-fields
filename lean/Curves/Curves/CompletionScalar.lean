/-
Copyright (c) 2026 The Curves contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Ramification contributors
-/
module

public import Curves.CompletedQuotient
public import Mathlib.RingTheory.AdicCompletion.AsTensorProduct
public import Mathlib.RingTheory.IsTensorProduct

/-! # Scalar extension to the completed lower ring -/

@[expose] public section
noncomputable section

open Module IsLocalRing AdicCompletion

universe u

namespace Curves.Modification

variable (A B : Type u) [CommRing A] [CommRing B] [IsLocalRing A] [IsLocalRing B]
  [Algebra A B] [IsLocalHom (algebraMap A B)]

local notation "𝔪" => maximalIdeal A
local notation "𝔫" => maximalIdeal B

open scoped TensorProduct

omit [IsLocalRing B] in
theorem completion_mul (I : Ideal B) (b : B) (y : AdicCompletion I B) :
    AdicCompletion.map I (LinearMap.mul B B b) y = AdicCompletion.of I B b * y := by
  refine AdicCompletion.ext fun n ↦ ?_
  rw [map_val_apply, val_mul]
  obtain ⟨z, hz⟩ := Submodule.Quotient.mk_surjective _ (y.val n)
  rw [← hz]
  rfl

omit [IsLocalRing B] [IsLocalHom (algebraMap A B)] in
theorem smul_of_eq_map (b : B) (a : AdicCompletion 𝔪 A) :
    a • AdicCompletion.of 𝔪 B b =
      AdicCompletion.map 𝔪 ((LinearMap.mul B B b).restrictScalars A)
        (AdicCompletion.map 𝔪 (Algebra.linearMap A B) a) := by
  let g := ((LinearMap.mul B B b).restrictScalars A).comp (Algebra.linearMap A B)
  have h : AdicCompletion.map 𝔪 g 1 = AdicCompletion.of 𝔪 B b := by
    change AdicCompletion.map 𝔪 g (AdicCompletion.of 𝔪 A 1) = _
    rw [map_of]
    simp [g]
  rw [AdicCompletion.map_comp_apply, ← h, ← map_smul]
  change AdicCompletion.map 𝔪 g (a * 1) = _
  rw [mul_one]

variable [Module.Finite A B]

theorem completionEquiv_smul (b : B) (a : AdicCompletion 𝔪 A) :
    completionEquiv A B (a • AdicCompletion.of 𝔪 B b) =
      completedMap A B a * AdicCompletion.of 𝔫 B b := by
  let h : (𝔪).map (algebraMap A B) ≤ (𝔫).comap (AlgHom.id A B) :=
    map_maximalIdeal_le (algebraMap A B)
  rw [smul_of_eq_map, ← completionEquiv_map]
  let y := AdicCompletion.map 𝔪 (Algebra.linearMap A B) a
  let g := mapₐ (AlgHom.id A B) h
  change g (mapAlgebraMapLinearEquiv 𝔪 B B
    (AdicCompletion.map 𝔪 ((LinearMap.mul B B b).restrictScalars A) y)) =
      g (mapAlgebraMapLinearEquiv 𝔪 B B y) * _
  rw [mapAlgebraMapLinearEquiv_map_restrictScalars, completion_mul, map_mul, mul_comm]
  unfold g
  rw [mapₐ_of]
  rfl

local instance : Algebra (AdicCompletion 𝔪 A) (AdicCompletion 𝔫 B) :=
  (completedMap A B).toAlgebra

local instance : IsScalarTower A (AdicCompletion 𝔪 A) (AdicCompletion 𝔫 B) :=
  IsScalarTower.of_algebraMap_eq fun a ↦ ((completedMap A B).commutes a).symm

theorem completed_lift (t : AdicCompletion 𝔪 A ⊗[A] B) :
    (IsScalarTower.toAlgHom A B (AdicCompletion 𝔫 B)).toLinearMap.liftBaseChange
      (AdicCompletion 𝔪 A) t = completionEquiv A B (ofTensorProduct 𝔪 B t) := by
  induction t using TensorProduct.inductionOn with
  | add x y hx hy => rw [map_add, hx, hy, map_add, map_add]
  | tmul a b =>
    rw [LinearMap.liftBaseChange_tmul, ofTensorProduct_tmul, completionEquiv_smul]
    rfl

theorem completed_pushout [IsNoetherianRing A] :
    Algebra.IsPushout A (AdicCompletion 𝔪 A) B (AdicCompletion 𝔫 B) := by
  let f := (IsScalarTower.toAlgHom A B (AdicCompletion 𝔫 B)).toLinearMap
  have h : Function.Bijective (f.liftBaseChange (AdicCompletion 𝔪 A)) := by
    rw [show ⇑(f.liftBaseChange (AdicCompletion 𝔪 A)) =
      ⇑(completionEquiv A B) ∘ ⇑(ofTensorProductEquivOfFiniteNoetherian 𝔪 B) from
        funext (completed_lift A B)]
    exact (completionEquiv A B).bijective.comp
      (ofTensorProductEquivOfFiniteNoetherian 𝔪 B).bijective
  constructor
  apply IsBaseChange.of_equiv (LinearEquiv.ofBijective _ h)
  intro x
  rw [LinearEquiv.ofBijective_apply, LinearMap.liftBaseChange_tmul, one_smul]

end Curves.Modification
