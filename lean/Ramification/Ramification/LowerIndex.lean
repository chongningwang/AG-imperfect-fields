/-
Copyright (c) 2026 The Ramification contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Ramification contributors
-/
module

public import Ramification.CountRecovery
public import TauCeti.RingTheory.LocalRing.RamificationGroup
public import Mathlib.GroupTheory.Index

/-! # Congruence counts and the lower ramification filtration -/

@[expose] public section
noncomputable section

open Finset

namespace Ramification.Dedekind

open IsLocalRing TauCeti.IsLocalRing

variable {G : Type*} [Group G]

theorem index_of_fibers {Y : Type*} (f : G → Y) (H : Subgroup G)
    (h : ∀ a b, f a = f b ↔ a⁻¹ * b ∈ H) : Nat.card (Set.range f) = H.index := by
  let g : G ⧸ H → Set.range f := Quotient.lift (Set.rangeFactorization f) (by
    intro a b hab
    exact Subtype.ext ((h a b).mpr (QuotientGroup.leftRel_apply.mp hab)))
  refine Nat.card_congr (Equiv.ofBijective g ⟨?_, ?_⟩).symm
  · intro a b
    induction a using Quotient.inductionOn with
    | _ a =>
      induction b using Quotient.inductionOn with
      | _ b =>
        intro hab
        exact QuotientGroup.eq.mpr ((h a b).mp (congrArg Subtype.val hab))
  · rintro ⟨_, a, rfl⟩
    exact ⟨a, rfl⟩

variable {O S : Type*} [CommRing O] [CommRing S] [IsDomain S] [IsDiscreteValuationRing S]
  [Algebra O S] [MulSemiringAction G S] [SMulCommClass G O S] {θ : S}

omit [Algebra O S] [SMulCommClass G O S] in
theorem orbit_reduction (a b : G) (r : ℕ) :
    reduction (fun σ : G ↦ σ • θ) r a = reduction (fun σ : G ↦ σ • θ) r b ↔
      (a⁻¹ * b) • θ - θ ∈ maximalIdeal S ^ r := by
  unfold reduction
  rw [eq_comm, Ideal.Quotient.eq, ← smul_mem_maximalIdeal_pow_iff a⁻¹,
    smul_sub, ← mul_smul, inv_smul_smul]

variable (G) (hθ : Algebra.adjoin O {θ} = ⊤)
include hθ

theorem orbit_count (i : ℕ) :
    count (fun σ : G ↦ σ • θ) (i + 1) = (ramificationGroup G S i).index := by
  apply index_of_fibers
  intro a b
  rw [orbit_reduction, mem_ramificationGroup_iff_of_adjoin_singleton_eq_top hθ]
  simp

theorem orbit_card (i : ℕ) :
    count (fun σ : G ↦ σ • θ) (i + 1) * Nat.card (ramificationGroup G S i) = Nat.card G := by
  rw [orbit_count G hθ, Subgroup.index_mul_card]

omit hθ in
theorem count_precomp {ι κ : Type*} (x : ι → S) (e : κ → ι) (he : Function.Surjective e)
    (r : ℕ) : count (x ∘ e) r = count x r := by
  change Nat.card (Set.range (reduction x r ∘ e)) = _
  rw [Set.range_comp, he.range_eq, Set.image_univ]
  rfl

end Ramification.Dedekind
