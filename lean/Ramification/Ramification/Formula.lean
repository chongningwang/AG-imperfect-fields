/-
Copyright (c) 2026 The Curves contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Curves contributors
-/
module

public import Ramification.Embedding
public import Ramification.Breaks
public import Mathlib.LinearAlgebra.Dimension.RankNullity

/-! # Lemma 2.5 for a monogenic algebra and a transitive family of conjugates -/

@[expose] public section
noncomputable section

open Module IsDiscreteValuationRing IsLocalRing Finset

namespace Ramification.Dedekind

variable {R ι : Type*} [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]

open Polynomial

variable [Fintype ι] {x : ι → R}
local notation "m" => Fintype.card ι

/-- The Smith orders, distinct counts, polynomial and complex zeros of Lemma 2.5. -/
structure Formula (x : ι → R) (V : Submodule R (ι → R)) : Prop where
  ordering : Nonempty (Ordering x)
  diagonal : Nonempty (DVR.Diagonal V (fun j : Fin m ↦ smithOrder x j.val))
  sorted : Monotone (fun j : Fin m ↦ smithOrder x j.val)
  breaks : Nonempty (Breaks x)
  product : ∀ b : Breaks x, DVR.hilbertPolynomial V =
    ∏ i ∈ range b.h, ∑ k ∈ range (b.d (i + 1) / b.d i), X ^ (k * smithOrder x (b.d i))
  roots : ∀ z : ℂ, ((DVR.hilbertPolynomial V).map (Nat.castRingHom ℂ)).IsRoot z →
    ∃ k : ℕ, 0 < k ∧ z ^ k = 1

/-- Any ordered Smith presentation has the same exponents, including multiplicities. -/
theorem Formula.orders {V : Submodule R (ι → R)} (f : Formula x V)
    {a : Fin m → ℕ} (s : DVR.Diagonal V a) (ha : Monotone a) (j : Fin m) :
    a j = ∑ᶠ r : ℕ, j.val / count x (r + 1) := by
  obtain ⟨t⟩ := f.diagonal
  exact le_antisymm (t.compare s f.sorted ha le_rfl j) (s.compare t ha f.sorted le_rfl j)

theorem Formula.rank {V : Submodule R (ι → R)} (f : Formula x V) : finrank R V = m := by
  obtain ⟨t⟩ := f.diagonal
  rw [finrank_eq_card_basis t.inside, Fintype.card_fin]

theorem Ordering.formula [Nonempty ι] (o : Ordering x) :
    Formula x (Algebra.adjoin R {x}).toSubmodule := by
  have he : (fun j : Fin m ↦ smithOrder x j.val) =
      fun j : Fin m ↦ jump (count x) o.N j.val := funext fun j ↦ o.smithOrder_eq j.isLt
  obtain ⟨s⟩ := o.diagonal
  have hp (b : Breaks x) : DVR.hilbertPolynomial (Algebra.adjoin R {x}).toSubmodule =
      ∏ i ∈ range b.h, ∑ k ∈ range (b.d (i + 1) / b.d i), X ^ (k * smithOrder x (b.d i)) := by
    rw [DVR.hilbertPolynomial_smith s.smith, s.exponent_smith, ← b.product o]
    exact Fin.sum_univ_eq_sum_range (fun j ↦ (X : ℕ[X]) ^ jump (count x) o.N j) _
  refine ⟨⟨o⟩, by rw [he]; exact ⟨s⟩, ?_, o.exists_breaks, hp, ?_⟩
  · rw [he]
    exact fun _ _ h ↦ jump_mono _ _ h
  intro z hz
  obtain ⟨b⟩ := o.exists_breaks
  exact root_of_blocks (b := fun i ↦ b.d (i + 1) / b.d i)
    (v := fun i ↦ smithOrder x (b.d i)) (fun _ h ↦ b.radix_pos h) (hp b) hz

variable {O S : Type*} [CommRing O] [CommRing S] [Algebra O S] [Algebra O R]
  {σ : ι → S →ₐ[O] R}

theorem embedding_formula [Nonempty ι] (hσ : Function.Injective σ)
    {θ : S} (hθ : Algebra.adjoin O {θ} = ⊤)
    (ht : TransitiveLevels (reduction fun i ↦ σ i θ)) :
    Formula (fun i ↦ σ i θ) (LinearMap.range (embedding σ).toLinearMap) := by
  have hx : Function.Injective (fun i ↦ σ i θ) := by
    intro i j h
    apply hσ
    apply AlgHom.ext_of_adjoin_eq_top hθ
    rintro _ rfl
    exact h
  obtain ⟨o⟩ := exists_ordering hx ht
  rw [range_embedding σ hθ]
  exact o.formula

theorem Formula.injective [Module.Free O S] [Module.Finite O S] [Nontrivial O]
    (f : Formula x (LinearMap.range (embedding σ).toLinearMap)) (h : finrank O S = m) :
    Function.Injective (embedding σ) := by
  have hd := Submodule.disjoint_ker_of_finrank_le (L := ⊤) (embedding σ).toLinearMap
    (by rw [Submodule.map_top, f.rank]; simp [h])
  exact (LinearMap.ker_eq_bot (f := (embedding σ).toLinearMap)).mp (by simpa using hd)

end Ramification.Dedekind
