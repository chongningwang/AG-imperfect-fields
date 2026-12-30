/-
Copyright (c) 2026 The Curves contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Curves contributors
-/
module

public import Curves.HullLift

/-! # Extension of a torsion-free pullback along a further inclusion -/

@[expose] public section
noncomputable section

open Module
open scoped TensorProduct
universe u

namespace Curves.NormalizedModule

variable (R B C M : Type u) [CommRing R] [CommRing B] [CommRing C]
  [Algebra R B] [Algebra R C] [Algebra B C] [IsScalarTower R B C]
  [AddCommGroup M] [Module R M] [IsDomain B] [IsDomain C] [FaithfulSMul B C]

def transition : Hull R B M →ₗ[B] Hull R C M := by
  have : Module.IsTorsionFree B (Hull R C M) := .trans_faithfulSMul B C _
  exact lift (imageLinear R C M)

theorem transition_image (m : M) :
    transition R B C M (image R B M m) = image R C M m := by
  have : Module.IsTorsionFree B (Hull R C M) := .trans_faithfulSMul B C _
  exact lift_image (B := B) (imageLinear R C M) m

variable [Free B (Hull R B M)]

def backward : Hull R C M →ₗ[C] C ⊗[B] Hull R B M :=
  lift (((TensorProduct.mk B C (Hull R B M) 1).restrictScalars R).comp (imageLinear R B M))

omit [IsDomain B] [FaithfulSMul B C] in
theorem backward_image (m : M) :
    backward R B C M (image R C M m) = 1 ⊗ₜ[B] image R B M m := by
  unfold backward
  rw [lift_image]
  rfl

theorem backward_transition (x : Hull R B M) :
    backward R B C M (transition R B C M x) = 1 ⊗ₜ[B] x := by
  have h : ((backward R B C M).restrictScalars B).comp (transition R B C M) =
      TensorProduct.mk B C (Hull R B M) 1 := by
    apply hull_ext
    intro m
    simp [transition_image, backward_image]
  exact LinearMap.congr_fun h x

theorem transition_baseChange : IsBaseChange C (transition R B C M) := by
  let f := (transition R B C M).liftBaseChange C
  let g := backward R B C M
  have hl : Function.LeftInverse g f := by
    intro t
    induction t using TensorProduct.inductionOn with
    | add x y hx hy => rw [map_add, map_add, hx, hy]
    | tmul c x =>
      unfold f g
      rw [LinearMap.liftBaseChange_tmul, map_smul, backward_transition,
        TensorProduct.smul_tmul', smul_eq_mul, mul_one]
  have hr : f.comp g = LinearMap.id := by
    apply hull_ext
    intro m
    simp [f, g, backward_image, LinearMap.liftBaseChange_tmul, transition_image]
  refine IsBaseChange.of_equiv (LinearEquiv.ofBijective f
    ⟨hl.injective, fun y ↦ ⟨g y, LinearMap.congr_fun hr y⟩⟩) fun m ↦ ?_
  change (transition R B C M).liftBaseChange C (1 ⊗ₜ[B] m) = _
  rw [LinearMap.liftBaseChange_tmul, one_smul]

end Curves.NormalizedModule
