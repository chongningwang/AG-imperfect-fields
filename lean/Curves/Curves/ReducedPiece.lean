/-
Copyright (c) 2026 The Curves contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Curves contributors
-/
module

public import Curves.GenericLayer
public import Curves.NormalizedModule

/-! # The unique generic layer of a reduced irreducible scheme -/

@[expose] public section
noncomputable section

open AlgebraicGeometry IsLocalRing Module
open scoped TensorProduct

universe u

namespace Curves.GenericFiltration

variable (T : Scheme.{u}) [IrreducibleSpace T] [IsReduced T]

theorem depth_one : depth T = 1 := by
  rw [depth, ← radical_eq, nilradical_eq_zero, nilpotencyClass_zero]

variable (x : T)

theorem next_zero (hi : Function.Injective (toGeneric T x)) : next T x 0 = ⊥ := by
  apply bot_unique
  intro b hb
  change b.val ∈ contracted T x (0 + 1) at hb
  rw [zero_add, contracted_one, isNilpotent_iff_eq_zero] at hb
  apply Subtype.ext
  exact hi (show toGeneric T x b.val = toGeneric T x 0 by rw [map_zero]; exact hb)

def pieceZero (hi : Function.Injective (toGeneric T x)) :
    Piece T x 0 ≃ₗ[T.presheaf.stalk x] T.presheaf.stalk x :=
  ((next T x 0).quotEquivOfEqBot (next_zero T x hi)).trans
    ((LinearEquiv.ofEq _ _ (contracted_zero T x)).trans Submodule.topEquiv)

end Curves.GenericFiltration

namespace Curves.NormalizedModule

variable {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M]
  (B : Type*) [CommRing B] [IsDomain B] [Algebra R B] (e : M ≃ₗ[R] R)

def scalarExtension : B ⊗[R] M ≃ₗ[B] B :=
  (LinearEquiv.baseChange R B M R e).trans (TensorProduct.AlgebraTensorModule.rid R B B)

include e in
theorem torsion_zero : Submodule.torsion B (B ⊗[R] M) = ⊥ := by
  apply bot_unique
  intro x hx
  obtain ⟨a, ha⟩ := (Submodule.mem_torsion_iff x).mp hx
  have h := congrArg (scalarExtension B e) ha
  change scalarExtension B e (a.val • x) = scalarExtension B e 0 at h
  rw [map_smul, map_zero, smul_eq_mul] at h
  exact (scalarExtension B e).injective
    ((mul_eq_zero.mp h).resolve_left (nonZeroDivisors.ne_zero a.property) |>.trans
      (map_zero _).symm)

def rankOneEquiv : Hull R B M ≃ₗ[B] B :=
  ((Submodule.torsion B (B ⊗[R] M)).quotEquivOfEqBot (torsion_zero B e)).trans
    (scalarExtension B e)

theorem rankOne_image (m : M) :
    rankOneEquiv B e (image R B M m) = algebraMap R B (e m) := by
  change scalarExtension B e (1 ⊗ₜ[R] m) = _
  simp [scalarExtension, Algebra.smul_def]

end Curves.NormalizedModule
