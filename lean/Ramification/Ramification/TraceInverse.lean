/-
Copyright (c) 2026 The Ramification contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Ramification contributors
-/
module

public import Ramification.EmbeddingLength
public import Ramification.Conductor
public import TauCeti.RingTheory.Trace.IntegralBasis

/-! # A trace-dual inverse to the Dedekind matrix -/

@[expose] public section
noncomputable section

open Module Algebra Matrix
open scoped nonZeroDivisors

namespace Ramification.Dedekind

variable (F E L : Type*) [Field F] [Field E] [Field L]
  [Algebra F E] [Algebra F L] [Algebra E L] [IsScalarTower F E L] [Normal F L]
  [FiniteDimensional F E] [Algebra.IsSeparable F E]

theorem trace_orthogonality [DecidableEq (E →ₐ[F] L)] (b : Basis (E →ₐ[F] L) F E)
    (i j : E →ₐ[F] L) :
    ∑ r, i (b r) * j (b.traceDual r) = if i = j then 1 else 0 := by
  let A : Matrix (E →ₐ[F] L) (E →ₐ[F] L) L := Matrix.of fun i r ↦ i (b r)
  let B : Matrix (E →ₐ[F] L) (E →ₐ[F] L) L := Matrix.of fun r j ↦ j (b.traceDual r)
  have H : B * A = 1 := by
    ext r s
    simp only [Matrix.mul_apply, A, B, of_apply, ← map_mul, ← trace_sum F E L,
      Basis.trace_traceDual_mul, Matrix.one_apply, apply_ite (algebraMap F L), map_one, map_zero]
    simp [eq_comm]
  simpa only [Matrix.mul_apply, A, B, of_apply, Matrix.one_apply] using
    congrArg (fun M : Matrix (E →ₐ[F] L) (E →ₐ[F] L) L ↦ M i j) (mul_eq_one_comm.mp H)

variable (O : Type*) [CommRing O] [IsDomain O] [IsDiscreteValuationRing O] [Algebra O F]
  [IsFractionRing O F] [Algebra O E] [IsScalarTower O F E]
  [Algebra O L] [IsScalarTower O F L]

/-- Multiply a trace-dual basis by a generator of the different. -/
theorem scaled_trace_basis {ι : Type*} [Finite ι] [DecidableEq ι]
    (b : Basis ι O (integralClosure O E)) {δ : integralClosure O E}
    [IsDedekindDomain (integralClosure O E)] [Module.IsTorsionFree O (integralClosure O E)]
    (hδ : differentIdeal O (integralClosure O E) = Ideal.span {δ}) :
    let _ := IsIntegralClosure.isLocalization O F E (integralClosure O E)
    ∃ c : Basis ι O (integralClosure O E), ∀ i,
      (c i : E) = (b.localizationLocalization F O⁰ E).traceDual i * (δ : E) := by
  let S := integralClosure O E
  have := IsIntegralClosure.isLocalization O F E S
  have := IsIntegralClosure.isFractionRing_of_finite_extension O F E S
  let e := TauCeti.equivTraceDualOfDifferentIdealEqSpan (K := F) (L := E) hδ
  let t := b.traceDualIntegralBasis (K := F) (L := E)
  let u := LinearEquiv.ofEq _ _ (Submodule.restrictScalars_traceDual
    (A := O) (K := F) (I := (1 : Submodule S E))).symm
  refine ⟨t.map (u.trans (e.symm.restrictScalars O)), fun i ↦ ?_⟩
  rw [Basis.map_apply]
  exact (TauCeti.equivTraceDualOfDifferentIdealEqSpan_symm_apply (K := F) (L := E) hδ
    (u (t i))).trans (congrArg (· * (δ : E)) ((LinearEquiv.coe_ofEq_apply _ _).trans
      (b.coe_traceDualIntegralBasis (K := F) (L := E) i)))

theorem integral_orthogonality [DecidableEq (E →ₐ[F] L)]
    [IsDedekindDomain (integralClosure O E)] [Module.IsTorsionFree O (integralClosure O E)]
    (b : Basis (E →ₐ[F] L) O (integralClosure O E)) {δ : integralClosure O E}
    (hδ : differentIdeal O (integralClosure O E) = Ideal.span {δ}) :
    ∃ c : Basis (E →ₐ[F] L) O (integralClosure O E), ∀ i j,
      ∑ r, integralEmbeddings O F E L i (b r) * integralEmbeddings O F E L j (c r) =
        if i = j then integralEmbeddings O F E L j δ else 0 := by
  have := IsIntegralClosure.isLocalization O F E (integralClosure O E)
  obtain ⟨c, hc⟩ := scaled_trace_basis F E O b hδ
  refine ⟨c, fun i j ↦ ?_⟩
  apply Subtype.ext
  have H := congrArg (· * j δ) (trace_orthogonality F E L
    (b.localizationLocalization F O⁰ E) i j)
  rw [Finset.sum_mul] at H
  change algebraMap (integralClosure O L) L _ = _
  rw [map_sum]
  change ∑ r, i (b r) * j (c r) = _
  simp only [hc, map_mul, ← mul_assoc]
  simp only [Basis.localizationLocalization_apply] at H
  refine H.trans ?_
  split <;> simp [integralEmbeddings]

section Coordinates

open scoped TensorProduct

variable {A S R ι : Type*} [CommRing A] [CommRing S] [CommRing R] [Algebra A S]
  [Algebra A R] [Fintype ι] [DecidableEq ι] (σ : ι → S →ₐ[A] R) (b c : Basis ι A S)
  (u : ι → R) (h : ∀ i j, ∑ r, σ i (b r) * σ j (c r) = if i = j then u j else 0)

/-- The column of the inverse matrix after clearing denominators. -/
def inverseColumn (j : ι) : R ⊗[A] S :=
  ∑ r, σ j (c r) • (b.baseChange R) r

include h in
theorem embedding_column (j : ι) :
    embedding σ (inverseColumn σ b c j) = Pi.single j (u j) := by
  ext i
  simp only [inverseColumn, map_sum, map_smul, Basis.baseChange_apply, Finset.sum_apply,
    Pi.smul_apply, smul_eq_mul, embedding_tmul, one_mul, Pi.single_apply]
  simpa only [mul_comm] using h i j

omit [DecidableEq ι] in
theorem inverseColumn_repr (j r : ι) :
    (b.baseChange R).repr (inverseColumn σ b c j) r = σ j (c r) := by
  classical
  simp [inverseColumn, map_sum, Finsupp.finsetSum_apply, Finsupp.single_apply]

include h in
theorem single_mem_iff (hd : Function.Injective (embedding σ))
    (j : ι) (x : R) :
    Pi.single j x ∈ (embedding σ).range ↔ u j ∣ x := by
  constructor
  · rintro ⟨z, hz⟩
    change embedding σ z = _ at hz
    have he : u j • z = x • inverseColumn σ b c j := by
      apply hd
      rw [map_smul, map_smul, hz, embedding_column σ b c u h]
      ext i
      by_cases hi : i = j <;> simp [hi, mul_comm]
    have H (r : ι) : u j ∣ x * σ j (c r) := by
      refine ⟨(b.baseChange R).repr z r, ?_⟩
      have hh := congrArg (fun t ↦ (b.baseChange R).repr t r) he
      simpa only [map_smul, Finsupp.smul_apply, smul_eq_mul, inverseColumn_repr] using hh.symm
    have H' : u j ∣ x * σ j (1 : S) := by
      rw [← c.sum_repr (1 : S), map_sum, Finset.mul_sum]
      refine Finset.dvd_sum fun r _ ↦ ?_
      rw [map_smul, Algebra.smul_def, mul_left_comm]
      exact dvd_mul_of_dvd_right (H r) _
    simpa using H'
  · rintro ⟨d, rfl⟩
    refine ⟨d • inverseColumn σ b c j, ?_⟩
    change embedding σ (d • inverseColumn σ b c j) = _
    rw [map_smul, embedding_column σ b c u h]
    ext i
    by_cases hi : i = j <;> simp [hi, mul_comm]

include h in
theorem smul_mem_iff (hd : Function.Injective (embedding σ))
    (x : R) :
    (∀ y : ι → R, x • y ∈ (embedding σ).range) ↔ ∀ j, u j ∣ x := by
  constructor
  · intro H j
    apply (single_mem_iff σ b c u h hd j x).mp
    convert H (Pi.single j 1) using 1
    ext i
    by_cases hi : i = j <;> simp [hi]
  · intro H y
    have he : x • y = ∑ j, Pi.single j (x * y j) := by
      ext i
      simp [Finset.sum_apply, Pi.single_apply]
    rw [he]
    exact Subalgebra.sum_mem _ fun j _ ↦ (single_mem_iff σ b c u h hd j _).mpr
      (dvd_mul_of_dvd_left (H j) _)

include h in
theorem embedding_conductor [IsDomain R] [IsDiscreteValuationRing R] [Nonempty ι]
    (hd : Function.Injective (embedding σ)) {π : R} (hπ : Irreducible π)
    {m : ℕ} (hu : ∀ j, IsDiscreteValuationRing.addVal R (u j) = m) :
    DVR.IsConductorExponent (embedding σ).range π m := by
  have H (n : ℕ) : (∀ y : ι → R, π ^ n • y ∈ (embedding σ).range) ↔ m ≤ n := by
    rw [smul_mem_iff σ b c u h hd]
    simp only [← IsDiscreteValuationRing.addVal_le_iff_dvd, hu, hπ.addVal_pow,
      Nat.cast_le, forall_const]
  exact ⟨(H _).mpr le_rfl, fun n hn ↦ (H n).mp hn⟩

end Coordinates

end Ramification.Dedekind
