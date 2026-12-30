/-
Copyright (c) 2026 The Ramification contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Ramification contributors
-/
module

public import Ramification.ColumnBasis
public import Ramification.EmbeddingLength

/-! # Exact Smith orders from twice the length of the cokernel -/

@[expose] public section
noncomputable section

open Polynomial

open Module IsDiscreteValuationRing

namespace Ramification.DVR

variable {R M N ι : Type*} [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
  [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N] [Fintype ι] [DecidableEq ι]
  (b : Basis ι R M) (a : ι → ℕ) {t : R}

theorem det_valuation (f : N →ₗ[R] M) (hf : Function.Injective f) (d : Basis ι R N) :
    addVal R (b.det (fun i ↦ f (d i))) = length R (M ⧸ LinearMap.range f) := by
  let A := LinearMap.toMatrix d b f
  have h := Curves.cokernel_comparison f A.mulVecLin d.equivFun b.equivFun
    fun x ↦ (LinearMap.toMatrix_mulVec_repr d b f x).symm
  have hn : A.det ≠ 0 := by
    intro he
    obtain ⟨v, hv, hz⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr he
    exact hv (h.1.mp hf (show A.mulVecLin v = A.mulVecLin 0 by rw [map_zero]; exact hz))
  rw [h.2, Matrix.length_quotient_range_mulVecLin_eq_ord_det A hn,
    Ring.ord_eq_addVal, Basis.det_apply]
  congr 2
  ext i j
  unfold A
  rw [Basis.toMatrix_apply, LinearMap.toMatrix_apply]

omit [DecidableEq ι] in
include b in
theorem hilbert_of_twice_length [Module.Free R M] [Module.Finite R M]
    (ht : Irreducible t) (f : N →ₗ[R] M) (hf : Function.Injective f) (d : Basis ι R N)
    (hd : ∀ i, ∃ v, f (d i) = t ^ a i • v)
    (hl : 2 * length R (M ⧸ LinearMap.range f) = ↑(2 * ∑ i, a i)) :
    hilbertPolynomial (LinearMap.range f) = ∑ i, X ^ a i := by
  classical
  apply hilbert_of_sharp_divisibility b a ht f hf d hd
  rw [det_valuation b f hf d]
  generalize length R (M ⧸ LinearMap.range f) = n at hl ⊢
  cases n using ENat.recTopCoe with
  | top =>
    rw [ENat.mul_top (by decide : (2 : ℕ∞) ≠ 0)] at hl
    exact (ENat.natCast_ne_top _ hl.symm).elim
  | coe n =>
    have he : 2 * n = 2 * ∑ i, a i := by exact_mod_cast hl
    exact congrArg Nat.cast (Nat.eq_of_mul_eq_mul_left (by decide : 0 < 2) he)

theorem twice_sum_fin (m : ℕ) : 2 * ∑ i : Fin m, i.val = m * (m - 1) := by
  rw [mul_comm 2, Fin.sum_univ_eq_sum_range (fun i ↦ i)]
  exact Finset.sum_range_id_mul_two m

theorem twice_sum_blocks (m n r : ℕ) :
    2 * ∑ i : Fin m × Fin n, i.1.val * r = m * n * r * (m - 1) := by
  rw [Fintype.sum_prod_type]
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul,
    ← Finset.mul_sum, ← Finset.sum_mul]
  rw [mul_left_comm, ← mul_assoc 2, twice_sum_fin]
  ring

theorem sum_blocks (m n r : ℕ) :
    (∑ i : Fin m × Fin n, (X : ℕ[X]) ^ (i.1.val * r)) =
      C n * ∑ j ∈ Finset.range m, X ^ (j * r) := by
  rw [Fintype.sum_prod_type, ← Fin.sum_univ_eq_sum_range (fun i ↦ (X : ℕ[X]) ^ (i * r))]
  simp [Finset.mul_sum, nsmul_eq_mul]

end Ramification.DVR
