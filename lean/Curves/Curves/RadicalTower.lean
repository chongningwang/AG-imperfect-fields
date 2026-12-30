/-
Copyright (c) 2026 The Curves contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Curves contributors
-/
module

public import Curves.RadicalDegree
public import Mathlib.FieldTheory.IntermediateField.Adjoin.Basic

/-! # A separable extension followed by a radical of exact height -/

@[expose] public section
noncomputable section

open Polynomial Module IntermediateField

namespace Curves.Radical

variable {F K E : Type*} [Field F] [Field K] [Field E] [Algebra F K] [Algebra K E]
  {p e : ℕ} [Fact p.Prime]

theorem persists [CharP F p] [Algebra.IsSeparable F K] {a : F} (ha : ∀ b : F, b ^ p ≠ a)
    (x : K) : x ^ p ≠ algebraMap F K a := by
  intro hx
  have := pure (p := p) (e := 1) (x := x) (a := a) (by rwa [pow_one])
  have ht := eq_bot_of_isPurelyInseparable_of_isSeparable (adjoin F {x})
  have hm : x ∈ adjoin F {x} := subset_adjoin F {x} (Set.mem_singleton x)
  rw [ht, mem_bot] at hm
  obtain ⟨b, rfl⟩ := hm
  exact ha b ((algebraMap F K).injective (by rw [map_pow, hx]))

variable [CharP K p] {a : K} {x : E} (ha : ∀ b : K, b ^ p ≠ a)
  (hx : x ^ p ^ e = algebraMap K E a) (hg : adjoin K {x} = ⊤)

include hx hg

theorem pure_top : IsPurelyInseparable K E := by
  have h := pure hx
  rw [hg] at h
  exact (IntermediateField.topEquiv (F := K) (E := E)).isPurelyInseparable

include ha

theorem degree : finrank K E = p ^ e := by
  have h := adjoin.finrank (integral hx)
  rw [hg, IntermediateField.finrank_top', minpoly_eq ha hx, natDegree_sub_C, natDegree_X_pow] at h
  exact h

theorem degrees (F : Type*) [Field F] [Algebra F K] [Algebra F E] [IsScalarTower F K E]
    [FiniteDimensional F K] [Algebra.IsSeparable F K] :
    Field.finSepDegree F E = finrank F K ∧ Field.finInsepDegree F E = p ^ e := by
  have : FiniteDimensional K E :=
    Module.finite_of_finrank_pos (by rw [degree ha hx hg]; exact pow_pos (Fact.out : p.Prime).pos e)
  have hs := (isPurelyInseparable_iff_finSepDegree_eq_one K E).mp (pure_top hx hg)
  have hi := Field.finSepDegree_mul_finInsepDegree K E
  rw [hs, one_mul, degree ha hx hg] at hi
  rw [← Field.finSepDegree_mul_finSepDegree_of_isAlgebraic F K E, hs, mul_one,
    Field.finSepDegree_eq_finrank_of_isSeparable F K,
    ← Field.finInsepDegree_mul_finInsepDegree_of_isAlgebraic F K E,
    Algebra.IsSeparable.finInsepDegree_eq, one_mul, hi]
  exact ⟨rfl, rfl⟩

omit hx hg in
theorem root_data (e : ℕ) :
    let f := X ^ p ^ e - C a
    letI : Fact (Irreducible f) := ⟨irreducible ha e⟩
    ∃ y : AdjoinRoot f, y ^ p ^ e = algebraMap K (AdjoinRoot f) a ∧ adjoin K {y} = ⊤ := by
  intro f
  let _ : Fact (Irreducible f) := ⟨irreducible ha e⟩
  refine ⟨AdjoinRoot.root f, ?_, IntermediateField.adjoin_root_eq_top f⟩
  have h : aeval (AdjoinRoot.root f) (X ^ p ^ e - C a) = 0 :=
    (AdjoinRoot.aeval_eq f).trans AdjoinRoot.mk_self
  rwa [map_sub, map_pow, aeval_X, aeval_C, sub_eq_zero] at h

end Curves.Radical
