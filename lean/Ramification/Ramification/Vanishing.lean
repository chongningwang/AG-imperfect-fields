/-
Copyright (c) 2026 The Curves contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Curves contributors
-/
module

public import Ramification.Definition

/-! # Vanishing of loss when the cokernel is free -/

@[expose] public section
noncomputable section

open Module IsDiscreteValuationRing

namespace Ramification.DVR

variable {R : Type*} [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
  {M N : Type*} [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]

/-- A saturated image has only unit Smith entries. -/
theorem exponent_eq_zero_of_free_quotient {E : Submodule R N} [Free R (N ⧸ E)]
    {ι : Type*} {r : ℕ} (s : Basis.SmithNormalForm E ι r) (i : Fin r) :
    exponent s i = 0 := by
  have hv : s.bM (s.f i) ∈ E := by
    have h : s.a i • E.mkQ (s.bM (s.f i)) = 0 := by
      rw [← map_smul, ← s.snf]
      exact Submodule.Quotient.mk_eq_zero _ |>.mpr (s.bN i).property
    exact (Submodule.Quotient.mk_eq_zero _).mp
      ((smul_eq_zero.mp h).resolve_left (diagonal_ne_zero s i))
  have hu : IsUnit (s.a i) := by
    refine isUnit_iff_exists_inv.mpr ⟨s.bN.repr ⟨_, hv⟩ i, ?_⟩
    simpa only [map_smul, Finsupp.smul_apply, smul_eq_mul, Basis.repr_self,
      Finsupp.single_eq_same] using
      (s.repr_apply_embedding_eq_repr_smul (i := i) ⟨_, hv⟩).symm
  simp [exponent, addVal_eq_zero_iff.mpr hu]

theorem loss_eq_zero_of_free_coker [Free R N] [Module.Finite R N] (φ : M →ₗ[R] N)
    [Free R (N ⧸ LinearMap.range φ)] (t : ℝ) : loss φ t = 0 := by
  obtain ⟨r, s⟩ := (LinearMap.range φ).smithNormalForm (Module.finBasis R N)
  rw [loss, hilbertPolynomial_one, ← weightedRank_zero, weightedRank_smith φ s,
    weightedRank_smith φ s]
  simp [Ramification.weightedRank, exponent_eq_zero_of_free_quotient s, Real.log_div_self]

end Ramification.DVR
