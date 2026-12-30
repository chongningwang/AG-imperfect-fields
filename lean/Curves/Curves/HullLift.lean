/-
Copyright (c) 2026 The Curves contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Curves contributors
-/
module

public import Curves.HullMap

/-! # Maps out of a pullback modulo torsion -/

@[expose] public section
noncomputable section

open Module
open scoped TensorProduct nonZeroDivisors
universe u

namespace Curves.NormalizedModule

variable {R B M P : Type u} [CommRing R] [CommRing B] [Algebra R B]
  [AddCommGroup M] [Module R M] [AddCommGroup P] [Module B P]

theorem hull_ext {f g : Hull R B M →ₗ[B] P}
    (h : ∀ m, f (image R B M m) = g (image R B M m)) : f = g :=
  LinearMap.ext_on_range (generates R B M) h

variable [Module R P] [IsScalarTower R B P] [IsDomain B] [Module.IsTorsionFree B P]

def lift (f : M →ₗ[R] P) : Hull R B M →ₗ[B] P :=
  (Submodule.torsion B (B ⊗[R] M)).liftQ (f.liftBaseChange B) (by
    intro z hz
    obtain ⟨a, ha⟩ := (Submodule.mem_torsion_iff z).mp hz
    rw [LinearMap.mem_ker]
    have h := congrArg (f.liftBaseChange B) (show (a : B) • z = 0 from ha)
    rw [map_smul, map_zero] at h
    exact (smul_eq_zero.mp h).resolve_left (nonZeroDivisors.ne_zero a.prop))

theorem lift_image (f : M →ₗ[R] P) (m : M) : lift f (image R B M m) = f m := by
  change f.liftBaseChange B (1 ⊗ₜ[R] m) = _
  rw [LinearMap.liftBaseChange_tmul, one_smul]

theorem lift_unique (f : M →ₗ[R] P) (g : Hull R B M →ₗ[B] P)
    (h : ∀ m, g (image R B M m) = f m) : g = lift f :=
  hull_ext fun m ↦ (h m).trans (lift_image f m).symm

theorem lift_imageLinear : lift (imageLinear R B M) (B := B) = LinearMap.id :=
  (lift_unique _ _ fun _ ↦ rfl).symm

end Curves.NormalizedModule
