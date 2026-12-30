/-
Copyright (c) 2026 The Curves contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Ramification contributors
-/
module

public import Curves.TateDiagonal
public import Mathlib.LinearAlgebra.Matrix.Basis
public import Mathlib.RingTheory.TensorProduct.Maps

/-! # Determinant comparison for two power lattices -/

@[expose] public section
noncomputable section

open scoped TensorProduct
open Module

namespace Curves.TateLocal

variable {A B : Type*} [CommRing A] [CommRing B] [Algebra A B]
  {p : ℕ} [Fact p.Prime]

omit [Fact p.Prime] in
theorem tensor_char [CharP B p] : CharP (B ⊗[A] B) p := by
  apply charP_of_injective_algebraMap (R := B)
  exact Function.LeftInverse.injective (g := Algebra.TensorProduct.lmul' A)
    (fun x ↦ by change x * 1 = x; exact mul_one _)

theorem diagonal_sum [CharP B p] (y : B) :
    diagonal A y ^ (p - 1) =
      ∑ i : Fin p, (y ^ i.rev.val) ⊗ₜ[A] (y ^ i.val) := by
  have := tensor_char (A := A) (B := B) (p := p)
  rw [diagonal, geom_char]
  simp only [Algebra.TensorProduct.tmul_pow, one_pow,
    Algebra.TensorProduct.tmul_mul_tmul, one_mul, mul_one]

variable (b : Basis (Fin p) A B)

def powersMatrix (y : B) := b.toMatrix (fun i : Fin p ↦ y ^ i.val)

theorem diagonal_matrix [CharP B p] {x y a : B} (hx : ∀ i, b i = x ^ i.val)
    (h : diagonal A y ^ (p - 1) = (a ⊗ₜ[A] 1) * diagonal A x ^ (p - 1)) :
    (powersMatrix b y).submatrix id Fin.revPerm * (powersMatrix b y).transpose =
      (Algebra.leftMulMatrix b a).submatrix id Fin.revPerm := by
  rw [diagonal_sum, diagonal_sum, Finset.mul_sum] at h
  ext i j
  let φ := (TensorProduct.rid A A).toLinearMap.comp
    (TensorProduct.map (b.coord i) (b.coord j))
  have ht (s t : B) : φ (s ⊗ₜ[A] t) = b.repr s i * b.repr t j := by
    simp [φ, TensorProduct.rid_tmul, mul_comm]
  have he := congrArg φ h
  simp only [map_sum, Algebra.TensorProduct.tmul_mul_tmul, one_mul, ht, ← hx,
    Basis.repr_self, Finsupp.single_apply, mul_ite, mul_one, mul_zero,
    Finset.sum_ite_eq', Finset.mem_univ, ite_true] at he
  rw [Matrix.mul_apply, Matrix.submatrix_apply, Algebra.leftMulMatrix_eq_repr_mul]
  exact he

omit [Fact p.Prime] in
theorem det_square {M N : Matrix (Fin p) (Fin p) A}
    (h : M.submatrix id Fin.revPerm * M.transpose = N.submatrix id Fin.revPerm) :
    M.det ^ 2 = N.det := by
  have he := congrArg Matrix.det h
  rw [Matrix.det_mul, Matrix.det_transpose, Matrix.det_permute', Matrix.det_permute',
    mul_assoc, ← sq] at he
  rcases Int.units_eq_one_or (Equiv.Perm.sign (Fin.revPerm (n := p))) with hs | hs <;>
    simpa [hs] using he

omit [Fact p.Prime] in
theorem adjoin_of_power_basis {x : B} (hx : ∀ i, b i = x ^ i.val) :
    Algebra.adjoin A {x} = ⊤ := by
  apply top_unique
  intro y _
  rw [← b.sum_repr y]
  exact Subalgebra.sum_mem _ fun i _ ↦ Subalgebra.smul_mem _ (by
    rw [hx]
    exact Subalgebra.pow_mem _ (Algebra.subset_adjoin (Set.mem_singleton _)) _) _

theorem det_powers [CharP B p] {x : B} (hx : ∀ i, b i = x ^ i.val)
    (hp : ∃ a, algebraMap A B a = x ^ p) (y : B) :
    ∃ d : A, (powersMatrix b y).det ^ 2 = d ^ (p - 1) := by
  have := tensor_char (A := A) (B := B) (p := p)
  obtain ⟨a, ha⟩ := diagonal_comparison (adjoin_of_power_basis b hx) hp y
  refine ⟨(Algebra.leftMulMatrix b a).det, ?_⟩
  rw [det_square (diagonal_matrix b hx ha), map_pow, Matrix.det_pow]

end Curves.TateLocal
