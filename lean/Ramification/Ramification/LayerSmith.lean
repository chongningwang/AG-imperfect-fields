/-
Copyright (c) 2026 The Ramification contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Ramification contributors
-/
module

public import Ramification.LayerLattice

/-! # Intrinsic Smith polynomial of a normalization layer -/

@[expose] public section
noncomputable section

open Module IsLocalRing PowerSeries

namespace Ramification.Normalization

variable {k B E : Type*} [Field k] [CommRing B] [IsDomain B] [IsDiscreteValuationRing B]
  [Algebra k B] [AddCommGroup E] [Module B E] [Module k E] [IsScalarTower k B E]
  {A : Subalgebra k B} {q : ℕ}

namespace Layer

variable (G : Layer A E) (p : Parameter A q)

def truncated (q j : ℕ) : ℕ :=
  finrank k (E ⧸ (G.toSubmodule ⊔
    (maximalIdeal B ^ (q * j) • (⊤ : Submodule B E)).restrictScalars k))

def tail (q : ℕ) : ℕ → ℕ
  | 0 => q * finrank k (ResidueField B) * finrank B E
  | j + 1 => G.truncated q (j + 1) - G.truncated q j

variable [FiniteDimensional k (B ⧸ A.toSubmodule)]
  [FiniteDimensional k (ResidueField B)] [Free B E] [Module.Finite B E]

theorem truncated_eq :
    letI := action (E := E) p
    ∀ {ι : Type*} {r : ℕ} (s : Basis.SmithNormalForm (G.lattice p) ι r) (j : ℕ),
      G.truncated q j = ∑ i, min (DVR.exponent s i) j := by
  let _ := p.algebra
  let _ := action (E := E) p
  have := towerB (E := E) p
  have := towerK (E := E) p
  have := p.tower
  obtain ⟨_, _, _, _⟩ := G.free_rank p
  intro ι r s j
  let U := G.lattice p ⊔ maximalIdeal k⟦X⟧ ^ j • (⊤ : Submodule k⟦X⟧ E)
  have hu : U.restrictScalars k = G.toSubmodule ⊔
      (maximalIdeal B ^ (q * j) • (⊤ : Submodule B E)).restrictScalars k := by
    rw [Submodule.restrictScalars_sup, pow_mul,
      ← map_parameter_ideal k p.ht (show algebraMap k⟦X⟧ B X = p.t ^ q from p.he),
      ← Ideal.map_pow]
    exact congrArg (fun N : Submodule k⟦X⟧ E ↦ G.toSubmodule ⊔ N.restrictScalars k)
      (Ideal.smul_restrictScalars (maximalIdeal k⟦X⟧ ^ j) (⊤ : Submodule B E)).symm
  rw [truncated, ← hu]
  change finrank k (E ⧸ U) = _
  rw [dimension k, DVR.length_truncation s (G.torsion p), ENat.toNat_natCast]

theorem tail_eq :
    letI := action (E := E) p
    ∀ {ι : Type*} {r : ℕ} (s : Basis.SmithNormalForm (G.lattice p) ι r) (n : ℕ),
      G.tail q n = (Finset.univ.filter fun i ↦ n ≤ DVR.exponent s i).card := by
  let _ := action (E := E) p
  intro ι r s n
  cases n with
  | zero =>
    rw [tail, ← (G.free_rank p).2.2.1, ← (G.free_rank p).2.2.2, finrank_eq_card_basis s.bN]
    simp
  | succ j =>
    rw [tail, G.truncated_eq p s, G.truncated_eq p s, DVR.sum_min_succ, Nat.add_sub_cancel_left]
    rfl

def polynomial : Polynomial ℕ :=
  letI := action (E := E) p
  haveI := (G.free_rank p).1
  haveI := (G.free_rank p).2.1
  DVR.hilbertPolynomial (G.lattice p)

theorem coeff_eq (n : ℕ) :
    (G.polynomial p).coeff n = G.tail q n - G.tail q (n + 1) := by
  let _ := action (E := E) p
  obtain ⟨_, _, _, _⟩ := G.free_rank p
  change DVR.multiplicity (G.lattice p) n = _
  obtain ⟨r, s⟩ := (G.lattice p).smithNormalForm (finBasis k⟦X⟧ E)
  have h := DVR.multiplicity_add (G.lattice p) n
  rw [DVR.finrank_filtration s, DVR.finrank_filtration s,
    ← G.tail_eq p s, ← G.tail_eq p s] at h
  omega

theorem polynomial_eq (p' : Parameter A q) : G.polynomial p = G.polynomial p' := by
  ext n
  rw [G.coeff_eq, G.coeff_eq]

omit [IsScalarTower k B E] in
theorem polynomial_one :
    (G.polynomial p).eval 1 = q * finrank k (ResidueField B) * finrank B E := by
  let _ := action (E := E) p
  obtain ⟨_, _, h, j⟩ := G.free_rank p
  rw [polynomial, DVR.hilbertPolynomial_one, j, h]

end Layer

end Ramification.Normalization
