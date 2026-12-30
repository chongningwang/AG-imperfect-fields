/-
Copyright (c) 2026 The Ramification contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Ramification contributors
-/
module

public import Ramification.ParameterRank
public import Ramification.RankDrop
public import Mathlib.LinearAlgebra.Dimension.Torsion.Finite

/-! # Normalization lattices and intrinsic truncated dimensions in Lemma 2.8 -/

@[expose] public section
noncomputable section

open Module IsLocalRing IsDiscreteValuationRing PowerSeries

namespace Ramification.Normalization

variable {k B : Type*} [Field k] [CommRing B] [IsDomain B] [IsDiscreteValuationRing B]
  [Algebra k B] (A : Subalgebra k B) (q : ℕ)

/-- A choice of uniformizer and an evaluation of the power series variable at its
`q`th power. Only this power needs to lie in `A`. -/
structure Parameter where
  t : B
  ht : Irreducible t
  hq : 0 < q
  ha : t ^ q ∈ A
  eval : k⟦X⟧ →ₐ[k] B
  he : eval X = t ^ q

/-- The dimensions depend only on the subalgebra, its ambient DVR and `q`. -/
def truncated (j : ℕ) : ℕ :=
  finrank k (B ⧸ (A.toSubmodule ⊔ (maximalIdeal B ^ (q * j)).restrictScalars k))

/-- Number of Smith exponents at least `n`, expressed without a uniformizer. -/
def tail : ℕ → ℕ
  | 0 => q * finrank k (ResidueField B)
  | j + 1 => truncated A q (j + 1) - truncated A q j

variable {A q}

namespace Parameter

/-- Any uniformizer works under the power containment in the paper. -/
def ofUniformizer [IsAdicComplete (maximalIdeal B) B] (hq : 0 < q)
    (ha : ∀ b : B, b ^ q ∈ A) (t : B) (ht : Irreducible t) : Parameter A q :=
  let h := exists_parameter k (show t ^ q ∈ maximalIdeal B from
    Ideal.pow_mem_of_mem _ ht.not_isUnit q hq)
  ⟨t, ht, hq, ha t, h.choose, h.choose_spec⟩

variable (p : Parameter A q)

/-- The scalar action through the chosen power series evaluation. -/
abbrev algebra : Algebra k⟦X⟧ B := p.eval.toRingHom.toAlgebra

omit [IsDomain B] [IsDiscreteValuationRing B] in
theorem tower : letI := p.algebra; IsScalarTower k k⟦X⟧ B :=
  letI := p.algebra
  .of_algebraMap_eq fun a ↦ (p.eval.commutes a).symm

variable [FiniteDimensional k (B ⧸ A.toSubmodule)]

/-- Regard the given subalgebra as a lattice over the parameter ring. -/
def lattice : letI := p.algebra; Subalgebra k⟦X⟧ B :=
  letI := p.algebra
  { A.toSubring with
    algebraMap_mem' := parameter_mem A p.ht p.hq p.ha p.eval p.he }

/-- The conductor kills the cokernel by a power of the series variable. -/
theorem torsion :
    letI := p.algebra
    Submodule.torsion k⟦X⟧ (B ⧸ p.lattice.toSubmodule) = ⊤ := by
  let _ := p.algebra
  obtain ⟨n, hn⟩ := exists_conductor A p.ht
  apply top_unique
  rintro z -
  obtain ⟨b, rfl⟩ := Submodule.Quotient.mk_surjective p.lattice.toSubmodule z
  refine (Submodule.mem_torsion_iff _).mpr
    ⟨⟨X ^ n, mem_nonZeroDivisors_of_ne_zero (pow_ne_zero _ X_ne_zero)⟩, ?_⟩
  change (X ^ n : k⟦X⟧) • p.lattice.toSubmodule.mkQ b = 0
  rw [← map_smul, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero, Algebra.smul_def, map_pow]
  change (p.eval X) ^ n * b ∈ A
  obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le (Nat.le_mul_of_pos_left n p.hq)
  rw [p.he, ← pow_mul, hd, pow_add, mul_assoc]
  exact hn _

/-- The intrinsic quotient dimension is the sum of truncated Smith exponents. -/
theorem truncated_eq :
    letI := p.algebra
    ∀ {ι : Type*} {r : ℕ} (s : Basis.SmithNormalForm p.lattice.toSubmodule ι r) (j : ℕ),
      truncated A q j = ∑ i, min (DVR.exponent s i) j := by
  let _ := p.algebra
  have := p.tower
  intro ι r s j
  let U := p.lattice.toSubmodule ⊔ maximalIdeal k⟦X⟧ ^ j • (⊤ : Submodule k⟦X⟧ B)
  have hu : U.restrictScalars k = A.toSubmodule ⊔
      (maximalIdeal B ^ (q * j)).restrictScalars k := by
    rw [Submodule.restrictScalars_sup, Ideal.smul_top_eq_map, Ideal.map_pow,
      map_parameter_ideal k p.ht (show algebraMap k⟦X⟧ B X = p.t ^ q from p.he), pow_mul,
      Submodule.restrictScalars_restrictScalars]
    rfl
  rw [truncated, ← hu]
  change finrank k (B ⧸ U) = _
  rw [dimension k, DVR.length_truncation s p.torsion, ENat.toNat_natCast]

variable [FiniteDimensional k (ResidueField B)]

omit [FiniteDimensional k (B ⧸ A.toSubmodule)] in
theorem finite : letI := p.algebra; Module.Finite k⟦X⟧ B := by
  let _ := p.algebra
  have := p.tower
  exact parameter_finite k p.ht p.he p.hq

/-- Both lattices are free of the same rank, including the full residue degree. -/
theorem free_rank :
    letI := p.algebra
    Free k⟦X⟧ B ∧ Free k⟦X⟧ p.lattice.toSubmodule ∧
      finrank k⟦X⟧ B = q * finrank k (ResidueField B) ∧
      finrank k⟦X⟧ p.lattice.toSubmodule = q * finrank k (ResidueField B) := by
  let _ := p.algebra
  have := p.tower
  have := p.finite
  obtain ⟨hb, hr⟩ := parameter_rank k p.ht p.he p.hq
  have htor : IsTorsion k⟦X⟧ (B ⧸ p.lattice.toSubmodule) :=
    fun {x} ↦ (Submodule.mem_torsion_iff x).mp (by rw [p.torsion]; exact Submodule.mem_top)
  have h := p.lattice.toSubmodule.finrank_quotient_add_finrank
  rw [finrank_eq_zero_iff_isTorsion.mpr htor, zero_add, hr] at h
  exact ⟨hb, Module.free_of_finite_type_torsion_free', hr, h⟩

/-- Successive differences give the tails of the Smith list, with rank at level zero. -/
theorem tail_eq :
    letI := p.algebra
    ∀ {ι : Type*} {r : ℕ} (s : Basis.SmithNormalForm p.lattice.toSubmodule ι r) (n : ℕ),
      tail A q n = (Finset.univ.filter fun i ↦ n ≤ DVR.exponent s i).card := by
  let _ := p.algebra
  intro ι r s n
  cases n with
  | zero =>
    rw [tail, ← p.free_rank.2.2.2, finrank_eq_card_basis s.bN]
    simp
  | succ j =>
    rw [tail, p.truncated_eq s, p.truncated_eq s, DVR.sum_min_succ, Nat.add_sub_cancel_left]
    rfl

/-- Multiplicities are determined by two consecutive tails. -/
theorem multiplicity_eq :
    letI := p.algebra
    ∀ n, DVR.multiplicity p.lattice.toSubmodule n = tail A q n - tail A q (n + 1) := by
  let _ := p.algebra
  have := p.finite
  have := p.free_rank.1
  intro n
  obtain ⟨r, s⟩ := p.lattice.toSubmodule.smithNormalForm (finBasis k⟦X⟧ B)
  have h := DVR.multiplicity_add p.lattice.toSubmodule n
  rw [DVR.finrank_filtration s, DVR.finrank_filtration s, ← p.tail_eq s, ← p.tail_eq s] at h
  omega

end Parameter

end Ramification.Normalization
