/-
Copyright (c) 2026 The Curves contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Curves contributors
-/
module

public import TauCeti.RingTheory.Length.Determinant
public import Mathlib.LinearAlgebra.Matrix.Dual
public import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv

/-! # Cokernel lengths of a map and its transpose -/

@[expose] public section
noncomputable section

open Module LinearMap

namespace Curves

variable {R M N : Type*} [CommRing R] [AddCommGroup M] [AddCommGroup N]
  [Module R M] [Module R N]

/-- Changing coordinates on both sides preserves injectivity and cokernel length. -/
theorem cokernel_comparison {M' N' : Type*} [AddCommGroup M'] [AddCommGroup N']
    [Module R M'] [Module R N'] (f : M →ₗ[R] N) (g : M' →ₗ[R] N')
    (e : M ≃ₗ[R] M') (d : N ≃ₗ[R] N') (h : ∀ x, d (f x) = g (e x)) :
    (Function.Injective f ↔ Function.Injective g) ∧
    length R (N ⧸ range f) = length R (N' ⧸ range g) := by
  constructor
  · constructor
    · intro hi x y hxy
      obtain ⟨x, rfl⟩ := e.surjective x
      obtain ⟨y, rfl⟩ := e.surjective y
      rw [← h, ← h] at hxy
      exact congrArg e (hi (d.injective hxy))
    · intro hi x y hxy
      exact e.injective (hi (by rw [← h, ← h, hxy]))
  · refine (Submodule.Quotient.equiv _ _ d ?_).length_eq
    ext z
    constructor
    · rintro ⟨_, ⟨x, rfl⟩, rfl⟩
      exact ⟨e x, (h x).symm⟩
    · rintro ⟨x, rfl⟩
      obtain ⟨y, rfl⟩ := e.surjective x
      exact ⟨_, ⟨y, rfl⟩, h y⟩

variable [IsDomain R] [IsNoetherianRing R] [Ring.KrullDimLE 1 R]
  [Free R M] [Module.Finite R M] [Free R N] [Module.Finite R N]

/-- Over a Noetherian domain of dimension at most one, dualizing an injection of
finite free modules of equal rank gives an injection of the same colength. -/
theorem dual_injective_length (f : M →ₗ[R] N) (hf : Function.Injective f)
    (hr : finrank R M = finrank R N) :
    Function.Injective f.dualMap ∧
    length R (Dual R M ⧸ range f.dualMap) = length R (N ⧸ range f) := by
  let b := finBasis R M
  let c := finBasisOfFinrankEq R N hr.symm
  let A := toMatrix b c f
  have h := cokernel_comparison f A.mulVecLin b.equivFun c.equivFun
    fun x ↦ (toMatrix_mulVec_repr b c f x).symm
  have hd := cokernel_comparison f.dualMap (toMatrix c.dualBasis b.dualBasis f.dualMap).mulVecLin
    c.dualBasis.equivFun b.dualBasis.equivFun
    fun x ↦ (toMatrix_mulVec_repr c.dualBasis b.dualBasis f.dualMap x).symm
  rw [dualMap_def, toMatrix_transpose] at hd
  have ha : A.det ≠ 0 := by
    intro hdet
    obtain ⟨x, hx, hz⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hdet
    exact hx (h.1.mp hf (hz.trans (map_zero A.mulVecLin).symm))
  have ht : A.transpose.det ≠ 0 := by rwa [Matrix.det_transpose]
  refine ⟨hd.1.mpr (Matrix.mulVec_injective_of_det_ne_zero ht), hd.2.trans ?_⟩
  rw [h.2, Matrix.length_quotient_range_mulVecLin_eq_ord_det _ ha,
    Matrix.length_quotient_range_mulVecLin_eq_ord_det _ ht, Matrix.det_transpose]

end Curves
