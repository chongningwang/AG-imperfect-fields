/-
Copyright (c) 2026 The Curves contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Curves contributors
-/
module

public import Mathlib.LinearAlgebra.FreeModule.PID
public import Mathlib.LinearAlgebra.TensorProduct.Basis
public import Mathlib.LinearAlgebra.TensorProduct.RightExactness
public import Mathlib.LinearAlgebra.Dimension.RankNullity
public import Mathlib.RingTheory.DiscreteValuationRing.Basic
public import Mathlib.RingTheory.LocalRing.ResidueField.Basic
public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
public import Mathlib.RingTheory.TensorProduct.Finite

/-! # The special-fibre filtration of the image (Definition 2.1)

For a map `φ` take `E = LinearMap.range φ`. The special fibre is written as a tensor product.
The filtration uses the ambient powers of the maximal ideal before reduction modulo `𝔪 E`.
-/

@[expose] public section
noncomputable section

open Module IsLocalRing IsDiscreteValuationRing TensorProduct

namespace Ramification.DVR

variable {R N : Type*} [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
  [AddCommGroup N] [Module R N] (E : Submodule R N)

local notation "𝕜" => ResidueField R
local notation "𝔪" => maximalIdeal R

/-- The image of the elements of `E` lying in `𝔪 ^ n • N` in the special fibre of `E`. -/
def filtration (n : ℕ) : Submodule 𝕜 (𝕜 ⊗[R] E) :=
  ((𝔪 ^ n • (⊤ : Submodule R N)).comap E.subtype).baseChange 𝕜

theorem mem_filtration_iff (n : ℕ) (x : 𝕜 ⊗[R] E) :
    x ∈ filtration E n ↔ ∃ y : E, (y : N) ∈ 𝔪 ^ n • (⊤ : Submodule R N) ∧
      (1 : 𝕜) ⊗ₜ[R] y = x := by
  constructor
  · rintro ⟨z, rfl⟩
    obtain ⟨y, rfl⟩ := TensorProduct.mk_surjective R _ 𝕜 residue_surjective z
    exact ⟨y, y.property, rfl⟩
  · rintro ⟨y, hy, rfl⟩
    exact Submodule.tmul_mem_baseChange_of_mem 1 hy

theorem filtration_antitone : Antitone (filtration E) := by
  intro n m h
  exact Submodule.baseChange_mono _ (Submodule.comap_mono
    (Submodule.smul_mono (Ideal.pow_le_pow_right h) le_rfl))

@[simp] theorem filtration_zero : filtration E 0 = ⊤ := by
  simp [filtration]

theorem filtration_one : filtration E 1 = LinearMap.ker (E.subtype.baseChange 𝕜) := by
  have h (y : N) : (1 : 𝕜) ⊗ₜ[R] y = 0 ↔ y ∈ 𝔪 • (⊤ : Submodule R N) := by
    rw [← LinearMap.ker_tensorProductMk]
    rfl
  ext x
  rw [mem_filtration_iff, pow_one, LinearMap.mem_ker]
  constructor
  · rintro ⟨y, hy, rfl⟩
    exact (h _).mpr hy
  · obtain ⟨y, rfl⟩ := TensorProduct.mk_surjective R E 𝕜 residue_surjective x
    exact fun hy ↦ ⟨y, (h _).mp hy, rfl⟩

/-- Dimension of the image of a subspace in the quotient by the next subspace. -/
def gradedDim {k V : Type*} [Field k] [AddCommGroup V] [Module k V]
    (U W : Submodule k V) : ℕ := finrank k (U ⧸ W.comap U.subtype)

theorem gradedDim_add {k V : Type*} [Field k] [AddCommGroup V] [Module k V]
    [Module.Finite k V] {U W : Submodule k V} (h : W ≤ U) :
    gradedDim U W + finrank k W = finrank k U := by
  rw [← (Submodule.comapSubtypeEquivOfLe h).finrank_eq]
  exact Submodule.finrank_quotient_add_finrank _

/-- Multiplicity of the jump at `n`, computed on the actual graded quotient. -/
def multiplicity (n : ℕ) : ℕ :=
  gradedDim (filtration E n) (filtration E (n + 1))

theorem multiplicity_add [Module.Finite R N] (n : ℕ) :
    multiplicity E n + finrank 𝕜 (filtration E (n + 1)) = finrank 𝕜 (filtration E n) :=
  gradedDim_add (filtration_antitone E (Nat.le_succ n))

/-- A positive coefficient detects a strict jump of the filtration. -/
theorem jump_iff [Module.Finite R N] (n : ℕ) :
    filtration E n ≠ filtration E (n + 1) ↔ 0 < multiplicity E n := by
  have h := multiplicity_add E n
  constructor
  · intro hj
    apply Nat.pos_of_ne_zero
    intro hz
    rw [hz, zero_add] at h
    apply hj
    exact (Submodule.eq_of_le_of_finrank_eq (filtration_antitone E (Nat.le_succ n)) h).symm
  · intro hp he
    rw [he] at h
    omega

variable {E} {ι : Type*} {r : ℕ} (s : Basis.SmithNormalForm E ι r)

/-- The normalized order of each nonzero diagonal entry of a Smith presentation. -/
def exponent (i : Fin r) : ℕ := (addVal R (s.a i)).toNat

theorem diagonal_ne_zero (i : Fin r) : s.a i ≠ 0 := by
  intro h
  apply s.bN.ne_zero i
  exact Subtype.ext (by rw [s.snf, h, zero_smul]; rfl)

theorem valuation_diagonal (i : Fin r) : addVal R (s.a i) = (exponent s i : ℕ∞) :=
  (ENat.natCast_toNat (mt addVal_eq_top_iff.mp (diagonal_ne_zero s i))).symm

theorem mem_pow_iff {x : R} {n : ℕ} : x ∈ 𝔪 ^ n ↔ (n : ℕ∞) ≤ addVal R x := by
  obtain ⟨π, hπ⟩ := exists_irreducible R
  rw [hπ.maximalIdeal_eq, Ideal.span_singleton_pow, Ideal.mem_span_singleton,
    ← addVal_le_iff_dvd, hπ.addVal_pow]

private theorem coord_mem (n : ℕ) (y : E) (hy : (y : N) ∈ 𝔪 ^ n • (⊤ : Submodule R N))
    (i : Fin r) : s.a i * s.bN.repr y i ∈ 𝔪 ^ n := by
  have h := Submodule.smul_top_le_comap_smul_top (𝔪 ^ n) (s.bM.coord (s.f i)) hy
  change s.bM.repr (y : N) (s.f i) ∈ (𝔪 ^ n) * (⊤ : Ideal R) at h
  simpa only [Ideal.mul_top, s.repr_apply_embedding_eq_repr_smul, map_smul,
    Finsupp.smul_apply, smul_eq_mul] using h

/-- Exactly those Smith basis vectors of order at least `n` survive at level `n`. -/
theorem filtration_eq_span (n : ℕ) :
    filtration E n = Submodule.span 𝕜 (Set.range
      (fun i : {i // n ≤ exponent s i} ↦ s.bN.baseChange 𝕜 i.val)) := by
  apply le_antisymm
  · intro x hx
    obtain ⟨y, hy, rfl⟩ := (mem_filtration_iff E n x).mp hx
    rw [← (s.bN.baseChange 𝕜).sum_repr ((1 : 𝕜) ⊗ₜ[R] y)]
    apply Submodule.sum_mem
    intro i _
    by_cases hi : n ≤ exponent s i
    · exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨⟨i, hi⟩, rfl⟩)
    · have hz : residue R (s.bN.repr y i) = 0 := by
        by_contra h
        have hv := mem_pow_iff.mp (coord_mem s n y hy i)
        rw [addVal_mul, addVal_eq_zero_iff.mpr ((residue_ne_zero_iff_isUnit _).mp h),
          add_zero, valuation_diagonal] at hv
        exact hi (by exact_mod_cast hv)
      rw [Basis.baseChange_repr_tmul, Algebra.smul_def, ResidueField.algebraMap_eq, hz,
        zero_mul, zero_smul]
      exact Submodule.zero_mem _
  · apply Submodule.span_le.mpr
    rintro _ ⟨i, rfl⟩
    change s.bN.baseChange 𝕜 i.val ∈ filtration E n
    rw [Basis.baseChange_apply, mem_filtration_iff]
    refine ⟨s.bN i.val, ?_, rfl⟩
    rw [s.snf]
    apply Submodule.smul_mem_smul _ Submodule.mem_top
    rw [mem_pow_iff, valuation_diagonal]
    exact_mod_cast i.property

theorem finrank_filtration (n : ℕ) :
    finrank 𝕜 (filtration E n) = (Finset.univ.filter fun i ↦ n ≤ exponent s i).card := by
  rw [filtration_eq_span s]
  exact (finrank_span_eq_card ((s.bN.baseChange 𝕜).linearIndependent.comp
    (fun i : {i // n ≤ exponent s i} ↦ i.val) Subtype.val_injective)).trans
      (Fintype.card_subtype _)

/-- The intrinsic multiplicities count the diagonal valuations in any Smith presentation. -/
theorem multiplicity_eq_count [Module.Finite R N] (n : ℕ) :
    multiplicity E n = (Finset.univ.filter fun i ↦ exponent s i = n).card := by
  apply Nat.add_right_cancel (m := finrank 𝕜 (filtration E (n + 1)))
  rw [multiplicity_add, finrank_filtration s, finrank_filtration s, Finset.card_filter,
    Finset.card_filter, Finset.card_filter, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  split_ifs <;> omega

variable (E) [Module.Free R N] [Module.Finite R N]

/-- The filtration terminates also for an image of less than full rank. -/
theorem filtration_finite : ∃ b : ℕ, ∀ n > b, filtration E n = ⊥ := by
  obtain ⟨r, s⟩ := E.smithNormalForm (Module.finBasis R N)
  refine ⟨Finset.univ.sup (exponent s), fun n hn ↦ ?_⟩
  rw [← Submodule.finrank_eq_zero, finrank_filtration s, Finset.card_eq_zero,
    Finset.filter_eq_empty_iff]
  exact fun i hi ↦ (Finset.le_sup (f := exponent s) hi).trans_lt hn |>.not_ge

theorem multiplicity_support_finite : (Function.support (multiplicity E)).Finite := by
  obtain ⟨b, hb⟩ := filtration_finite E
  refine (Set.finite_Iic b).subset ?_
  intro n hn
  change multiplicity E n ≠ 0 at hn
  change n ≤ b
  apply le_of_not_gt
  intro h
  have hv := multiplicity_add E n
  rw [hb n h, finrank_bot] at hv
  omega

omit [IsDomain R] [IsDiscreteValuationRing R] [Free R N] [Module.Finite R N] in
theorem range_baseChange {M : Type*} [AddCommGroup M] [Module R M]
    (φ : M →ₗ[R] N) (A : Type*) [CommRing A] [Algebra R A] :
    LinearMap.range (φ.baseChange A) = (LinearMap.range φ).baseChange A := by
  have h := LinearMap.range_comp_of_range_eq_top ((LinearMap.range φ).subtype.baseChange A)
    (LinearMap.range_eq_top.mpr (LinearMap.baseChange_surjective A φ.surjective_rangeRestrict))
  rw [← LinearMap.baseChange_comp, LinearMap.subtype_comp_rangeRestrict] at h
  exact h

omit [Free R N] in
theorem multiplicity_zero {M : Type*} [AddCommGroup M] [Module R M] (φ : M →ₗ[R] N) :
    multiplicity (LinearMap.range φ) 0 = finrank 𝕜 (LinearMap.range (φ.baseChange 𝕜)) := by
  have h := multiplicity_add (LinearMap.range φ) 0
  rw [filtration_zero, finrank_top, zero_add, filtration_one] at h
  rw [range_baseChange]
  exact Nat.add_right_cancel (h.trans
    ((LinearMap.range φ).subtype.baseChange 𝕜).finrank_range_add_finrank_ker.symm)

end Ramification.DVR
