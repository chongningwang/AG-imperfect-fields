/-
Copyright (c) 2026 The Ramification contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Ramification contributors
-/
module

public import Ramification.CuspLoss
public import Ramification.PoleLoss

/-! # Lemma 4.6. Matching local factors of a wild pole and a cusp -/

@[expose] public section
noncomputable section

open PowerSeries Module IsLocalRing

namespace Ramification.Cusp

open Normalization

variable (k : Type*) [Field k] {p e : ℕ} [Fact p.Prime] [CharP k p] (he : 0 < e)

theorem eval_intrinsic {B : Type*} [CommRing B] [IsDomain B] [IsDiscreteValuationRing B]
    [Algebra k B] [FiniteDimensional k (ResidueField B)] [IsAdicComplete (maximalIdeal B) B]
    {u : B} {p q : ℕ} (hu : Irreducible u) (hr : finrank k (ResidueField B) = 1)
    (hd : p ∣ q) (hq : 0 < q) (v w : k⟦X⟧ →ₐ[k] B) (ht : v X = u ^ q)
    (hw : w X = u ^ p) (hs : ∀ x, v x ∈ Set.range w)
    {A : Subalgebra k B} (he : A = Algebra.adjoin k (insert (u ^ (q + 1)) (Set.range w)))
    (ha : ∀ b : B, b ^ q ∈ A) :
    ∃ _ : Module.Finite k (B ⧸ A.toSubmodule), ∀ t : ℝ,
      Real.exp (-Normalization.loss hq ha t) = EvenSigns.geometric p (q * t) / p := by
  let _ := v.toRingHom.toAlgebra
  have : IsScalarTower k k⟦X⟧ B := .of_algebraMap_eq fun a ↦ (v.commutes a).symm
  have h : algebraMap k⟦X⟧ B X = u ^ q := ht
  exact intrinsic k hu h hr hd hq (he.trans (algebra_eq k hu h hr hd hq w hw hs).symm) ha

include he

theorem powers (f : k⟦X⟧) : f ^ (p ^ e) ∈ completed k (Fact.out : p.Prime).pos (p ^ e) := by
  have hp := (Fact.out : p.Prime).pos
  rw [← map_iterateFrobenius_expand p hp.ne', map_expand]
  exact Algebra.subset_adjoin (Set.mem_insert_of_mem _
    (expand_mem k hp (dvd_pow_self p he.ne') (pow_pos hp e) _))

theorem lemmaFourSixTwo :
    letI := Module.finite_of_finrank_pos (R := k) (M := ResidueField k⟦X⟧)
      (by rw [residue_degree_one]; exact one_pos)
    ∃ _ : Module.Finite k (k⟦X⟧ ⧸ (completed k (Fact.out : p.Prime).pos (p ^ e)).toSubmodule),
      ∀ t : ℝ, Real.exp (-Normalization.loss (pow_pos (Fact.out : p.Prime).pos e)
        (powers k he) t) = EvenSigns.geometric p ((p ^ e : ℕ) * t) / p := by
  have := Module.finite_of_finrank_pos (R := k) (M := ResidueField k⟦X⟧)
    (by rw [residue_degree_one]; exact one_pos)
  have hp := (Fact.out : p.Prime).pos
  have hq := pow_pos hp e
  have hd := dvd_pow_self p he.ne'
  exact eval_intrinsic k irreducible_X (residue_degree_one k) hd hq
    (expand _ hq.ne') (expand p hp.ne') (expand_X _ _) (expand_X _ _)
    (expand_mem k hp hd hq) rfl (powers k he)

theorem pole_prime_to_char (p : ℕ) [Fact p.Prime] : ¬ p ∣ p ^ e - 1 := by
  have hp := (Fact.out : p.Prime)
  intro hd
  have ht := Nat.dvd_sub (dvd_pow_self p he.ne') hd
  rw [Nat.sub_sub_self (pow_pos hp.pos e)] at ht
  exact hp.not_dvd_one ht

universe u

theorem matching (O F E : Type u) [CommRing O] [IsDomain O] [IsDiscreteValuationRing O]
    [IsAdicComplete (maximalIdeal O) O] [Field F] [Field E] [CharP O p]
    [Algebra O F] [IsFractionRing O F] [Algebra F E] [Algebra O E] [IsScalarTower O F E]
    [FiniteDimensional F E] {a : O} {z : E}
    (ha : IsDiscreteValuationRing.addVal O a = ↑(p ^ e - 1))
    (hz : z ^ p - z = algebraMap F E ((algebraMap O F a)⁻¹))
    (hg : IntermediateField.adjoin F {z} = ⊤) :
    letI := ArtinSchreier.pole_galois O F E hz hg
    letI := Module.finite_of_finrank_pos (R := k) (M := ResidueField k⟦X⟧)
      (by rw [residue_degree_one]; exact one_pos)
    ∃ _ : Module.Finite k (k⟦X⟧ ⧸ (completed k (Fact.out : p.Prime).pos (p ^ e)).toSubmodule),
      Dedekind.separableLoss O F E =
        Normalization.loss (pow_pos (Fact.out : p.Prime).pos e) (powers k he) := by
  let := ArtinSchreier.pole_galois O F E hz hg
  obtain ⟨h, hh⟩ := lemmaFourSixTwo k (p := p) he
  refine ⟨h, funext fun t ↦ neg_injective (Real.exp_injective ?_)⟩
  have heq := ArtinSchreier.lemmaFourSixOne O F E ha (pole_prime_to_char he p) hz hg t
  rw [Nat.sub_add_cancel (pow_pos (Fact.out : p.Prime).pos e)] at heq
  exact heq.trans (hh t).symm

end Ramification.Cusp
