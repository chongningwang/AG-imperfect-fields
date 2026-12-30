/-
Copyright (c) 2026 The Ramification contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Ramification contributors
-/
module

public import Ramification.Diagonal

/-! # Sharp column divisibility determines the Smith polynomial -/

@[expose] public section
noncomputable section

open Polynomial

open Module IsDiscreteValuationRing

namespace Ramification.DVR

variable {R M N ι : Type*} [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
  [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N] [Fintype ι] [DecidableEq ι]
  (b : Basis ι R M) (a : ι → ℕ) {t : R}

omit [IsDomain R] [IsDiscreteValuationRing R] in
theorem scaled_det (v : ι → M) :
    b.det (fun i ↦ t ^ a i • v i) = t ^ (∑ i, a i) * b.det v := by
  rw [AlternatingMap.map_smul_univ, ← Finset.prod_pow_eq_pow_sum, smul_eq_mul]

theorem scaled_unit (ht : Irreducible t) (v : ι → M)
    (h : addVal R (b.det (fun i ↦ t ^ a i • v i)) = ↑(∑ i, a i)) :
    IsUnit (b.det v) := by
  rw [scaled_det, addVal_mul, ht.addVal_pow] at h
  apply addVal_eq_zero_iff.mp
  exact WithTop.add_left_cancel (ENat.natCast_ne_top _) (h.trans (add_zero _).symm)

theorem divided_basis (ht : Irreducible t) (w : ι → M)
    (hd : ∀ i, ∃ v, w i = t ^ a i • v)
    (h : addVal R (b.det w) = ↑(∑ i, a i)) :
    ∃ c : Basis ι R M, ∀ i, w i = t ^ a i • c i := by
  choose v hv using hd
  rw [funext hv] at h
  obtain ⟨hl, hs⟩ := (b.is_basis_iff_det).mpr (scaled_unit b a ht v h)
  exact ⟨Basis.mk hl hs.ge, fun i ↦ by rw [Basis.mk_apply, hv]⟩

variable [Module.Free R M] [Module.Finite R M]

omit [DecidableEq ι] in
theorem hilbert_of_columns (ht : Irreducible t) (f : N →ₗ[R] M) (hf : Function.Injective f)
    (d : Basis ι R N) (h : ∀ i, f (d i) = t ^ a i • b i) :
    hilbertPolynomial (LinearMap.range f) = ∑ i, X ^ a i := by
  let e := Fintype.equivFin ι
  let s : Diagonal (LinearMap.range f) (a ∘ e.symm) :=
    Diagonal.ofMap f hf rfl (d.reindex e) (b.reindex e) (fun i ↦ t ^ a (e.symm i))
      (fun i ↦ by simp only [Basis.reindex_apply, h]) (fun _ ↦ ht.addVal_pow _)
  rw [hilbertPolynomial_smith s.smith, s.exponent_smith]
  exact Equiv.sum_comp e.symm (fun i ↦ (X : ℕ[X]) ^ a i)

theorem hilbert_of_sharp_divisibility (ht : Irreducible t) (f : N →ₗ[R] M)
    (hf : Function.Injective f) (d : Basis ι R N)
    (hd : ∀ i, ∃ v, f (d i) = t ^ a i • v)
    (h : addVal R (b.det (fun i ↦ f (d i))) = ↑(∑ i, a i)) :
    hilbertPolynomial (LinearMap.range f) = ∑ i, X ^ a i := by
  obtain ⟨c, hc⟩ := divided_basis b a ht _ hd h
  exact hilbert_of_columns c a ht f hf d hc

end Ramification.DVR
