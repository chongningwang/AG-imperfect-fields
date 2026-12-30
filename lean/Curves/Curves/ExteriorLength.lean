/-
Copyright (c) 2026 The Curves contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Curves contributors
-/
module

public import Curves.TopExterior

/-! # Top exterior powers preserve the colength of equal-rank inclusions -/

@[expose] public section
noncomputable section

open Module exteriorPower
universe u

namespace Curves.TopExterior

variable {R M N : Type u} [CommRing R] [AddCommGroup M] [Module R M]
  [AddCommGroup N] [Module R N] {n : ℕ} (b : Basis (Fin n) R M)

open LinearMap

variable (c : Basis (Fin n) R N) (f : M →ₗ[R] N)

theorem map_comparison :
    (Function.Injective (exteriorPower.map n f) ↔
      Function.Injective (LinearMap.mul R R (toMatrix b c f).det)) ∧
    length R ((⋀[R]^n N) ⧸ range (exteriorPower.map n f)) = Ring.ord R (toMatrix b c f).det := by
  have h := cokernel_comparison (exteriorPower.map n f)
    (LinearMap.mul R R (toMatrix b c f).det) (coord b) (coord c) (coord_map b c f)
  rw [Ideal.range_mul'] at h
  exact h

variable [IsDomain R]

theorem det_ne (hf : Function.Injective f) : (toMatrix b c f).det ≠ 0 := by
  let A := toMatrix b c f
  have h := cokernel_comparison f A.mulVecLin b.equivFun c.equivFun
    fun x ↦ (toMatrix_mulVec_repr b c f x).symm
  intro hdet
  obtain ⟨x, hx, hz⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hdet
  exact hx (h.1.mp hf (hz.trans (map_zero A.mulVecLin).symm))

include b c in
theorem map_injective_of_basis (hf : Function.Injective f) :
    Function.Injective (exteriorPower.map n f) :=
  (map_comparison b c f).1.mpr (mul_right_injective₀ (det_ne b c f hf))

variable [IsNoetherianRing R] [Ring.KrullDimLE 1 R]

include b c in
theorem length_of_basis (hf : Function.Injective f) :
    length R ((⋀[R]^n N) ⧸ range (exteriorPower.map n f)) = length R (N ⧸ range f) := by
  let A := toMatrix b c f
  have h := cokernel_comparison f A.mulVecLin b.equivFun c.equivFun
    fun x ↦ (toMatrix_mulVec_repr b c f x).symm
  exact (map_comparison b c f).2.trans
    ((Matrix.length_quotient_range_mulVecLin_eq_ord_det A (det_ne b c f hf)).symm.trans h.2.symm)

theorem injective_length [Free R M] [Module.Finite R M] [Free R N] [Module.Finite R N]
    (hf : Function.Injective f) (hm : finrank R M = n) (hn : finrank R N = n) :
    Function.Injective (exteriorPower.map n f) ∧
    length R ((⋀[R]^n N) ⧸ range (exteriorPower.map n f)) = length R (N ⧸ range f) :=
  let b := finBasisOfFinrankEq R M hm
  let c := finBasisOfFinrankEq R N hn
  ⟨map_injective_of_basis b c f hf, length_of_basis b c f hf⟩

end Curves.TopExterior
