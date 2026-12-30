/-
Copyright (c) 2026 The Ramification contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Ramification contributors
-/
module

public import Ramification.Parameter
public import TauCeti.RingTheory.AdicCompletion.Finite
public import TauCeti.RingTheory.Length
public import TauCeti.RingTheory.AdicCompletion.Pow
public import Mathlib.RingTheory.AdicCompletion.Functoriality
public import Mathlib.LinearAlgebra.TensorProduct.RightExactness
public import Mathlib.LinearAlgebra.TensorProduct.Basis
public import Mathlib.LinearAlgebra.FreeModule.PID

/-! # Finite freeness over a power series parameter -/

@[expose] public section
noncomputable section

open Module IsLocalRing IsDiscreteValuationRing PowerSeries

namespace Ramification.Normalization

variable (k : Type*) [Field k] {B : Type*} [CommRing B] [IsDomain B]
  [IsDiscreteValuationRing B] [Algebra k B]

theorem residue_degree_one : finrank k (ResidueField k⟦X⟧) = 1 := by
  let e : ResidueField k⟦X⟧ ≃ₐ[k] k :=
    { residueFieldOfPowerSeries with
      commutes' := fun x ↦ by
        change constantCoeff (algebraMap k k⟦X⟧ x) = x
        simp }
  exact e.toLinearEquiv.finrank_eq.trans (finrank_self k)

/-- For power series with coefficient field k, length computes vector space dimension. -/
theorem dimension (M : Type*) [AddCommGroup M] [Module k⟦X⟧ M] [Module k M]
    [IsScalarTower k k⟦X⟧ M] : finrank k M = (length k⟦X⟧ M).toNat := by
  rw [TauCeti.finrank_eq_length_mul_finrank_residueField k k⟦X⟧ M, residue_degree_one, mul_one]

private theorem finite_lift {R N : Type*} [CommRing R] [Algebra k R] [AddCommGroup N]
    [Module R N] [Module k N] [IsScalarTower k R N] (I : Ideal R) [IsPrecomplete I R]
    [IsHausdorff I N] [Module.Finite k (N ⧸ I • (⊤ : Submodule R N))] :
    Module.Finite R N := by
  let U := I • (⊤ : Submodule R N)
  obtain ⟨n, v, hv⟩ := Module.Finite.exists_fin (R := k) (M := N ⧸ U)
  choose b hb using fun i ↦ U.mkQ_surjective (v i)
  let V := Submodule.span R (Set.range b)
  have : Module.Finite R V := Module.Finite.of_fg (Submodule.fg_span (Set.finite_range b))
  have := IsPrecomplete.of_finite I V
  refine Module.Finite.of_surjective V.subtype (surjective_of_mkQ_comp_surjective (I := I) ?_)
  apply LinearMap.range_eq_top.mp
  apply top_unique
  change (⊤ : Submodule k (N ⧸ U)) ≤
    (LinearMap.range (U.mkQ ∘ₗ V.subtype)).restrictScalars k
  rw [← hv]
  apply Submodule.span_le.mpr
  rintro _ ⟨i, rfl⟩
  exact ⟨⟨b i, Submodule.subset_span (Set.mem_range_self i)⟩, hb i⟩

private theorem length_fiber (R N : Type*) [CommRing R] [IsLocalRing R] [AddCommGroup N]
    [Module R N] [Free R N] [Module.Finite R N] :
    length R (N ⧸ maximalIdeal R • (⊤ : Submodule R N)) = ↑(finrank R N) := by
  rw [← LinearMap.ker_tensorProductMk]
  erw [
    (LinearMap.quotKerEquivOfSurjective _ (TensorProduct.mk_surjective R N
      (ResidueField R) residue_surjective)).length_eq,
    length_eq_of_surjective (R := ResidueField R) residue_surjective,
    length_eq_finrank, finrank_baseChange]

variable [Algebra k⟦X⟧ B] [IsScalarTower k k⟦X⟧ B] {t : B} {q : ℕ}
  (ht : Irreducible t) (hf : algebraMap k⟦X⟧ B X = t ^ q)

include ht hf

omit [Algebra k B] [IsScalarTower k k⟦X⟧ B] in
theorem map_parameter_ideal :
    (maximalIdeal k⟦X⟧).map (algebraMap k⟦X⟧ B) = maximalIdeal B ^ q := by
  rw [PowerSeries.maximalIdeal_eq_span_X, Ideal.map_span, Set.image_singleton, hf,
    ht.maximalIdeal_eq, Ideal.span_singleton_pow]

omit [Algebra k B] [IsScalarTower k k⟦X⟧ B] in
theorem parameter_torsionFree : IsTorsionFree k⟦X⟧ B := by
  apply isTorsionFree_iff_algebraMap_injective.mpr
  apply (injective_iff_map_eq_zero _).mpr
  intro x hx
  by_contra h
  obtain ⟨n, u, rfl⟩ := eq_unit_mul_pow_irreducible h irreducible_X
  rw [map_mul, map_pow, hf] at hx
  exact mul_ne_zero (u.isUnit.map _).ne_zero (pow_ne_zero _ (pow_ne_zero _ ht.ne_zero)) hx

variable [FiniteDimensional k (ResidueField B)]

theorem parameter_finite (hq : 0 < q) : Module.Finite k⟦X⟧ B := by
  have : IsAdicComplete (maximalIdeal k) k := by
    rw [IsLocalRing.maximalIdeal_eq_bot]
    exact IsAdicComplete.bot _
  have : IsHausdorff (maximalIdeal k⟦X⟧) B := by
    rw [← IsHausdorff.map_algebraMap_iff (S := B), map_parameter_ideal k ht hf]
    exact IsHausdorff.of_le (Ideal.pow_le_self (by omega))
  have : Module.Finite k (B ⧸ maximalIdeal k⟦X⟧ • (⊤ : Submodule k⟦X⟧ B)) := by
    rw [Ideal.smul_top_eq_map, map_parameter_ideal k ht hf]
    change Module.Finite k (B ⧸ maximalIdeal B ^ q)
    have hn : length k (B ⧸ maximalIdeal B ^ q) ≠ ⊤ := by
      rw [IsLocalRing.length_restrictScalars k B, length_quotient_pow_maximalIdeal,
        ← length_eq_of_surjective (R := ResidueField k) residue_surjective, length_eq_finrank]
      rw [← Nat.cast_mul]
      exact ENat.natCast_ne_top _
    have := (isFiniteLength_iff_isNoetherian_isArtinian.mp (length_ne_top_iff.mp hn)).1
    infer_instance
  exact finite_lift k (maximalIdeal k⟦X⟧)

/-- The complete parameter ring acts freely, with rank equal to the ramification
index times the full residue degree. -/
theorem parameter_rank (hq : 0 < q) :
    Free k⟦X⟧ B ∧ finrank k⟦X⟧ B = q * finrank k (ResidueField B) := by
  have := parameter_finite k ht hf hq
  have := parameter_torsionFree k ht hf
  have : Free k⟦X⟧ B := Module.free_of_finite_type_torsion_free'
  refine ⟨this, ?_⟩
  have h := dimension k (B ⧸ maximalIdeal k⟦X⟧ • (⊤ : Submodule k⟦X⟧ B))
  rw [length_fiber, ENat.toNat_natCast, Ideal.smul_top_eq_map, map_parameter_ideal k ht hf] at h
  rw [← h]
  change finrank k (B ⧸ maximalIdeal B ^ q) = _
  rw [TauCeti.finrank_eq_length_mul_finrank_residueField k B,
    length_quotient_pow_maximalIdeal, ENat.toNat_natCast]

end Ramification.Normalization
