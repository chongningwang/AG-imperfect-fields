/-
Copyright (c) 2026 The Curves contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Curves contributors
-/
module

public import Curves.DualLength
public import Mathlib.LinearAlgebra.ExteriorPower.Basic

/-! # The top exterior power in basis coordinates -/

@[expose] public section
noncomputable section

open Module exteriorPower
universe u

namespace Curves.TopExterior

variable {R M N : Type u} [CommRing R] [AddCommGroup M] [Module R M]
  [AddCommGroup N] [Module R N] {n : ℕ} (b : Basis (Fin n) R M)

theorem wedge_basis (v : Fin n → M) :
    ιMulti R n v = b.det v • ιMulti R n b := by
  let g := (LinearMap.toSpanSingleton R _ (ιMulti R n b)).compAlternatingMap b.det
  have h : ιMulti R n = g := by
    refine Basis.ext_alternating b fun i hi ↦ ?_
    let σ := Equiv.ofBijective i (Finite.injective_iff_bijective.mp hi)
    change ιMulti R n (b ∘ σ) = g (b ∘ σ)
    rw [AlternatingMap.map_perm, AlternatingMap.map_perm]
    simp [g, Basis.det_self]
  exact DFunLike.congr_fun h v

def coord : (⋀[R]^n M) ≃ₗ[R] R :=
  { alternatingMapLinearEquiv b.det with
    invFun := fun a ↦ a • ιMulti R n b
    left_inv := by
      intro z
      change alternatingMapLinearEquiv b.det z • ιMulti R n b = z
      have hz : z ∈ Submodule.span R (Set.range (ιMulti R n (M := M))) := by
        rw [ιMulti_span]
        trivial
      induction hz using Submodule.span_induction with
      | mem _ h =>
        obtain ⟨v, rfl⟩ := h
        rw [alternatingMapLinearEquiv_apply_ιMulti, ← wedge_basis]
      | zero => simp
      | add _ _ _ _ h g => rw [map_add, add_smul, h, g]
      | smul a _ _ h => rw [map_smul, smul_assoc, h]
    right_inv := by
      intro a
      change alternatingMapLinearEquiv b.det (a • ιMulti R n b) = a
      rw [map_smul, alternatingMapLinearEquiv_apply_ιMulti, Basis.det_self, smul_eq_mul, mul_one] }

theorem coord_wedge (v : Fin n → M) : coord b (ιMulti R n v) = b.det v :=
  alternatingMapLinearEquiv_apply_ιMulti _ _

theorem coord_symm (a : R) : (coord b).symm a = a • ιMulti R n b := rfl

theorem coord_map (c : Basis (Fin n) R N) (f : M →ₗ[R] N) (z : ⋀[R]^n M) :
    coord c (exteriorPower.map n f z) = (LinearMap.toMatrix b c f).det * coord b z := by
  obtain ⟨a, rfl⟩ := (coord b).symm.surjective z
  rw [LinearEquiv.apply_symm_apply, coord_symm, map_smul, map_smul, map_apply_ιMulti,
    coord_wedge, Basis.det_apply, smul_eq_mul, mul_comm]
  congr 2
  ext i j
  simp [Basis.toMatrix_apply, LinearMap.toMatrix_apply]

end Curves.TopExterior
