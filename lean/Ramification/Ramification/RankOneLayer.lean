/-
Copyright (c) 2026 The Ramification contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Ramification contributors
-/
module

public import Ramification.ModuleLayer
public import Ramification.EmbeddingBaseChange
public import Curves.ReducedPiece

/-! # Comparison with the rank-one normalization lattice -/

@[expose] public section
noncomputable section

open Module IsLocalRing PowerSeries

namespace Ramification.Normalization

variable {k B E : Type*} [Field k] [CommRing B] [IsDomain B] [IsDiscreteValuationRing B]
  [Algebra k B] [AddCommGroup E] [Module B E] [Module k E] [IsScalarTower k B E]
  {A : Subalgebra k B} {q : ℕ}

namespace Layer

variable (G : Layer A E) (p : Parameter A q)

variable [FiniteDimensional k (B ⧸ A.toSubmodule)]
  [FiniteDimensional k (ResidueField B)] [Free B E] [Module.Finite B E]
  (e : E ≃ₗ[B] B) (he : ∀ x, x ∈ G.toSubmodule ↔ e x ∈ A)

include he
omit [IsScalarTower k B E] [Free B E] [Module.Finite B E] [FiniteDimensional k (ResidueField B)] in
theorem map_lattice :
    letI := p.algebra
    letI := action (E := E) p
    haveI := towerB (E := E) p
    (G.lattice p).map (e.restrictScalars k⟦X⟧).toLinearMap = p.lattice.toSubmodule := by
  let _ := p.algebra
  let _ := action (E := E) p
  have := towerB (E := E) p
  ext b
  change (∃ x, x ∈ G.toSubmodule ∧ e x = b) ↔ b ∈ A
  simp only [he]
  exact ⟨fun ⟨x, hx, h⟩ ↦ h ▸ hx, fun h ↦
    ⟨e.symm b, by rwa [e.apply_symm_apply], e.apply_symm_apply b⟩⟩

omit [IsScalarTower k B E] in
theorem polynomial_rankOne : G.polynomial p = p.polynomial := by
  let _ := p.algebra
  let _ := action (E := E) p
  have := towerB (E := E) p
  have := p.finite
  have := p.free_rank.1
  obtain ⟨_, _, _, _⟩ := G.free_rank p
  have h := DVR.hilbertPolynomial_map_equiv (G.lattice p) (e.restrictScalars k⟦X⟧)
  rw [G.map_lattice p e he] at h
  exact h.symm

omit [IsScalarTower k B E] in
theorem loss_rankOne : G.loss p = p.loss := by
  funext t
  rw [G.loss_apply, G.polynomial_rankOne p e he, smithFactor_atExp, p.loss_apply]

omit [IsScalarTower k B E] in
theorem weighted_rankOne (t : ℝ) :
    G.weighted p t = (finrank k (ResidueField B) : ℝ) * p.loss t := by
  rw [weighted, G.loss_rankOne p e he, e.finrank_eq, finrank_self, mul_one]

end Layer

open Curves.NormalizedModule

variable {R M : Type*} [CommRing R] [Algebra R B] [AddCommGroup M] [Module R M]
  (e : M ≃ₗ[R] R) (ha : ∀ r, algebraMap R B r ∈ A)
include ha

omit [IsDiscreteValuationRing B] in
theorem source_rankOne (x : Hull R B M) :
    x ∈ (moduleLayer R M A).toSubmodule ↔ rankOneEquiv B e x ∈ A := by
  change x ∈ Submodule.span A (Set.range (image R B M)) ↔ _
  constructor
  · intro hx
    induction hx using Submodule.span_induction with
    | mem y hy =>
      obtain ⟨m, rfl⟩ := hy
      rw [rankOne_image]
      exact ha _
    | zero => rw [map_zero]; exact A.zero_mem
    | add _ _ _ _ h j => rw [map_add]; exact A.add_mem h j
    | smul a y _ h =>
      change rankOneEquiv B e (a.val • y) ∈ A
      rw [map_smul, smul_eq_mul]
      exact A.mul_mem a.property h
  · intro hx
    let a : A := ⟨rankOneEquiv B e x, hx⟩
    have he : x = a • image R B M (e.symm 1) := by
      apply (rankOneEquiv B e).injective
      change _ = rankOneEquiv B e (a.val • _)
      rw [map_smul, rankOne_image, e.apply_symm_apply, map_one, smul_eq_mul, mul_one]
    exact he.symm ▸ Submodule.smul_mem _ a (Submodule.subset_span (Set.mem_range_self _))

end Ramification.Normalization
