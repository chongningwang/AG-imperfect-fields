/-
Copyright (c) 2026 The Ramification contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Ramification contributors
-/
module

public import Ramification.SmithConstant

/-! # Parameter lattices for a normalization layer of arbitrary rank -/

@[expose] public section
noncomputable section

open Module IsLocalRing PowerSeries

namespace Ramification.Normalization

variable {k B E : Type*} [Field k] [CommRing B] [IsDomain B] [IsDiscreteValuationRing B]
  [Algebra k B] [AddCommGroup E] [Module B E] [Module k E] [IsScalarTower k B E]
  {A : Subalgebra k B} {q : ℕ}

/-- The image of a layer inside its normalized module. -/
structure Layer (A : Subalgebra k B) (E : Type*) [AddCommGroup E] [Module B E] [Module k E]
    extends Submodule k E where
  stable : ∀ a ∈ A, ∀ x ∈ toSubmodule, a • x ∈ toSubmodule
  generates : Submodule.span B (toSubmodule : Set E) = ⊤

namespace Layer

variable (G : Layer A E) (p : Parameter A q)

omit [IsDomain B] [IsDiscreteValuationRing B] [IsScalarTower k B E] in
theorem conductor_smul {c : B} (hc : ∀ b : B, c * b ∈ A) (x : E) :
    c • x ∈ G.toSubmodule := by
  have hx : x ∈ Submodule.span B (G.toSubmodule : Set E) := by rw [G.generates]; trivial
  suffices ∀ b : B, (c * b) • x ∈ G.toSubmodule by simpa using this 1
  induction hx using Submodule.span_induction with
  | mem y hy => exact fun b ↦ G.stable _ (hc b) y hy
  | zero => simp
  | add _ _ _ _ h j => exact fun b ↦ by rw [smul_add]; exact G.toSubmodule.add_mem (h b) (j b)
  | smul a _ _ h => exact fun b ↦ by rw [← mul_smul, mul_assoc]; exact h _

abbrev action : Module k⟦X⟧ E := Module.compHom E p.eval.toRingHom

omit [IsDomain B] [IsDiscreteValuationRing B] [Module k E] [IsScalarTower k B E] in
theorem towerB :
    letI := p.algebra; letI := action (E := E) p; IsScalarTower k⟦X⟧ B E := by
  let _ := action (E := E) p
  let _ := p.algebra
  exact ⟨fun r b x ↦ mul_smul (p.eval r) b x⟩

omit [IsDomain B] [IsDiscreteValuationRing B] in
theorem towerK : letI := action (E := E) p; IsScalarTower k k⟦X⟧ E := by
  let _ := action (E := E) p
  constructor
  intro a r x
  change (p.eval (a • r)) • x = a • (p.eval r • x)
  rw [map_smul, smul_assoc]

variable [FiniteDimensional k (B ⧸ A.toSubmodule)]

def lattice : letI := action (E := E) p; Submodule k⟦X⟧ E :=
  letI := action (E := E) p
  letI := p.algebra
  { G.toSubmodule.toAddSubmonoid with
    smul_mem' := fun a _ hx ↦ G.stable _ (p.lattice.algebraMap_mem a) _ hx }

omit [IsScalarTower k B E] in
theorem torsion : letI := action (E := E) p;
    Submodule.torsion k⟦X⟧ (E ⧸ G.lattice p) = ⊤ := by
  let _ := action (E := E) p
  obtain ⟨n, hn⟩ := exists_conductor A p.ht
  apply top_unique
  rintro z -
  obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective (G.lattice p) z
  refine (Submodule.mem_torsion_iff _).mpr
    ⟨⟨X ^ n, mem_nonZeroDivisors_of_ne_zero (pow_ne_zero _ X_ne_zero)⟩, ?_⟩
  change (X ^ n : k⟦X⟧) • (G.lattice p).mkQ x = 0
  rw [← map_smul, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
  change (p.eval (X ^ n)) • x ∈ G.toSubmodule
  apply G.conductor_smul
  intro b
  obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le (Nat.le_mul_of_pos_left n p.hq)
  rw [map_pow, p.he, ← pow_mul, hd, pow_add, mul_assoc]
  exact hn _

variable [FiniteDimensional k (ResidueField B)] [Free B E] [Module.Finite B E]

omit [IsScalarTower k B E] in
theorem free_rank :
    letI := action (E := E) p
    Free k⟦X⟧ E ∧ Module.Finite k⟦X⟧ E ∧
      finrank k⟦X⟧ E = q * finrank k (ResidueField B) * finrank B E ∧
      finrank k⟦X⟧ (G.lattice p) = finrank k⟦X⟧ E := by
  let _ := p.algebra
  let _ := action (E := E) p
  have := towerB (E := E) p
  have := p.finite
  have := p.free_rank.1
  have := Module.Finite.trans (R := k⟦X⟧) (A := B) (M := E)
  have : Free k⟦X⟧ E := Free.trans (R := k⟦X⟧) (S := B) (M := E)
  have ht : IsTorsion k⟦X⟧ (E ⧸ G.lattice p) :=
    fun {x} ↦ (Submodule.mem_torsion_iff x).mp (by rw [G.torsion p]; exact Submodule.mem_top)
  have h := (G.lattice p).finrank_quotient_add_finrank
  rw [finrank_eq_zero_iff_isTorsion.mpr ht, zero_add] at h
  exact ⟨this, inferInstance, by rw [← p.free_rank.2.2.1, finrank_mul_finrank], h⟩

end Layer

end Ramification.Normalization
