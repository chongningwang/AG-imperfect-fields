/-
Copyright (c) 2026 The Ramification contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Ramification contributors
-/
module

public import Ramification.LayerSmith

/-! # Positive constant coefficient for a generating layer -/

@[expose] public section
noncomputable section

open Module IsLocalRing PowerSeries

open IsDiscreteValuationRing hiding maximalIdeal

namespace Ramification.DVR.Diagonal

theorem exists_zero_of_not_le {R M : Type*} [CommRing R] [IsDomain R]
    [IsDiscreteValuationRing R] [AddCommGroup M] [Module R M] {U : Submodule R M}
    {n : ℕ} {a : Fin n → ℕ} (s : Diagonal U a) {π : R} (hπ : Irreducible π)
    (hu : ¬ U ≤ maximalIdeal R • (⊤ : Submodule R M)) : ∃ i, a i = 0 := by
  by_contra! h
  apply hu
  intro x hx
  let u : U := ⟨x, hx⟩
  change U.subtype u ∈ _
  rw [← s.inside.sum_repr u, map_sum]
  apply Submodule.sum_mem
  intro i _
  rw [map_smul, Submodule.subtype_apply, s.diag]
  apply Submodule.smul_mem
  apply Submodule.smul_mem_smul _ (Submodule.mem_top)
  have hd : π ∣ s.coeff i := by
    rw [← addVal_le_iff_dvd, s.val, addVal_uniformizer hπ]
    exact_mod_cast Nat.one_le_iff_ne_zero.mpr (h i)
  exact Ideal.mem_of_dvd _ hd hπ.not_isUnit

end Ramification.DVR.Diagonal

namespace Ramification.Normalization

variable {k B E : Type*} [Field k] [CommRing B] [IsDomain B] [IsDiscreteValuationRing B]
  [Algebra k B] [AddCommGroup E] [Module B E] [Module k E] [IsScalarTower k B E]
  {A : Subalgebra k B} {q : ℕ}

namespace Layer

variable (G : Layer A E) (p : Parameter A q)

variable [FiniteDimensional k (B ⧸ A.toSubmodule)]
  [FiniteDimensional k (ResidueField B)] [Free B E] [Module.Finite B E] [Nontrivial E]

omit [IsScalarTower k B E] [FiniteDimensional k (ResidueField B)] [Free B E] in
theorem lattice_not_le :
    letI := action (E := E) p
    ¬ G.lattice p ≤ maximalIdeal k⟦X⟧ • (⊤ : Submodule k⟦X⟧ E) := by
  let _ := p.algebra
  let _ := action (E := E) p
  have := towerB (E := E) p
  intro h
  have H : (⊤ : Submodule B E) ≤ maximalIdeal B • (⊤ : Submodule B E) := by
    rw [← G.generates, Submodule.span_le, G.generates]
    intro x hx
    have hm := Ideal.smul_restrictScalars (maximalIdeal k⟦X⟧) (⊤ : Submodule B E)
    rw [map_parameter_ideal k p.ht (show algebraMap k⟦X⟧ B X = p.t ^ q from p.he)] at hm
    have hy : x ∈ (maximalIdeal B ^ q • (⊤ : Submodule B E)).restrictScalars k⟦X⟧ := by
      rw [hm]
      exact h hx
    exact (Submodule.smul_mono_left (Ideal.pow_le_self p.hq.ne')) hy
  exact top_ne_bot (Submodule.eq_bot_of_le_smul_of_le_jacobson _ _
    Module.Finite.fg_top H (by rw [ringJacobson_eq_maximalIdeal]))

omit [IsScalarTower k B E] in
theorem polynomial_constant : 0 < (G.polynomial p).coeff 0 := by
  let _ := action (E := E) p
  obtain ⟨_, _, _, hs⟩ := G.free_rank p
  obtain ⟨a, _, ⟨s⟩⟩ := DVR.Diagonal.exists_sorted (G.lattice p) hs
  obtain ⟨i, hi⟩ := s.exists_zero_of_not_le irreducible_X (G.lattice_not_le p)
  change 0 < DVR.multiplicity (G.lattice p) 0
  rw [DVR.multiplicity_eq_count s.smith, DVR.Diagonal.exponent_smith]
  exact Finset.card_pos.mpr ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi⟩⟩

omit [IsScalarTower k B E] in
theorem polynomial_one_pos : 0 < (G.polynomial p).eval 1 := by
  rw [G.polynomial_one]
  exact Nat.mul_pos (Nat.mul_pos p.hq finrank_pos) finrank_pos

omit [IsScalarTower k B E] in
theorem factor_constant : (smithFactor (G.polynomial p)).coeff 0 ≠ 0 := by
  rw [smithFactor_coeff]
  have := G.polynomial_constant p
  have := G.polynomial_one_pos p
  positivity

end Layer

end Ramification.Normalization
