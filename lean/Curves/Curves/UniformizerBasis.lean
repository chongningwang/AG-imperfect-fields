/-
Copyright (c) 2026 The Curves contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Curves contributors
-/
module

public import Curves.DVRBasis

/-! # The power basis for a uniformizer with unchanged residue field -/

@[expose] public section
noncomputable section

open Module IsLocalRing

namespace Curves.DVRBasis

variable {A B : Type*} [CommRing A] [CommRing B] [IsDomain B] [IsDiscreteValuationRing B]
  [Algebra A B] {t : B} {e : ℕ}

omit [IsDomain B] [IsDiscreteValuationRing B] in
theorem span_powers (t : B) (i : ℕ) (hi : i < e) (s : B)
    (hs : s ∈ LinearMap.range (Algebra.linearMap A B)) :
    t ^ i * s ∈ Submodule.span A (Set.range fun j : Fin e ↦ t ^ j.val) := by
  obtain ⟨a, rfl⟩ := hs
  rw [Algebra.linearMap_apply, mul_comm, ← Algebra.smul_def]
  exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨⟨i, hi⟩, rfl⟩)

variable [IsLocalRing A] [Module.Finite A B]
  (ht : Irreducible t) (eq : (maximalIdeal A).map (algebraMap A B) = maximalIdeal B ^ e)
  (hs : Function.Surjective ((residue B).comp (algebraMap A B)))

include ht eq hs

theorem powers_span :
    Submodule.span A (Set.range fun j : Fin e ↦ t ^ j.val) = ⊤ := by
  apply span_eq_top ht _ (LinearMap.range (Algebra.linearMap A B)) eq _ (span_powers t)
  intro b
  obtain ⟨a, ha⟩ := hs (residue B b)
  exact ⟨_, ⟨a, rfl⟩, ha⟩

theorem powers_basis [Free A B] (hr : finrank A B = e) :
    ∃ b : Basis (Fin e) A B, ∀ i, b i = t ^ i.val := by
  have h := (powers_span ht eq hs).ge
  have hc : Fintype.card (Fin e) = finrank A B := by rw [Fintype.card_fin, hr]
  exact ⟨basisOfTopLeSpanOfCardEqFinrank _ h hc, fun i ↦
    congrFun (coe_basisOfTopLeSpanOfCardEqFinrank _ h hc) i⟩

end Curves.DVRBasis

namespace Curves.DVRBasis

variable (k A B : Type*) [Field k] [CommRing A] [CommRing B]
  [Algebra k A] [Algebra k B] [Algebra A B] [IsScalarTower k A B]

theorem residue_surjective_of_rank_one [IsLocalRing B]
    (h : finrank k (ResidueField B) = 1) :
    Function.Surjective ((residue B).comp (algebraMap A B)) := by
  intro y
  obtain ⟨a, rfl⟩ := (Algebra.finrank_eq_one_iff_bijective_algebraMap.mp h).2 y
  refine ⟨algebraMap k A a, ?_⟩
  rw [RingHom.comp_apply, ← IsScalarTower.algebraMap_apply]
  rfl

theorem powers_of_rank_one [IsDomain B] [IsDiscreteValuationRing B] [IsLocalRing A]
    [Module.Finite A B] [Free A B] {t : B} {e : ℕ} (ht : Irreducible t)
    (eq : (maximalIdeal A).map (algebraMap A B) = maximalIdeal B ^ e)
    (h : finrank k (ResidueField B) = 1) (hr : finrank A B = e) :
    ∃ b : Basis (Fin e) A B, ∀ i, b i = t ^ i.val :=
  powers_basis ht eq (residue_surjective_of_rank_one k A B h) hr

end Curves.DVRBasis
