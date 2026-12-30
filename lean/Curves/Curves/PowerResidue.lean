/-
Copyright (c) 2026 The Curves contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Ramification contributors
-/
module

public import Curves.PowerTower
public import Curves.ResiduePowers
public import TauCeti.FieldTheory.PurelyInseparable.Exponent

/-! # Residue degree growth at a step with zero defect -/

@[expose] public section
noncomputable section

open Module

namespace Curves.PowerSpan

variable {k E F : Type*} [Field k] [Field E] [Field F] [Algebra k E] [Algebra k F]
  {p : ℕ} [ExpChar k p]

theorem iterate_span (h : ∀ x : E, x ∈ powers k p E) (e : ℕ) :
    ∀ x : E, x ∈ powers k (p ^ e) E := by
  have := expChar_of_injective_algebraMap (algebraMap k E).injective p
  induction e with
  | zero => intro x; simpa using pow_mem k 1 x
  | succ e ih =>
    rw [pow_succ]
    exact fun x ↦ span_step (AlgHom.id k E) ih (h x)

theorem separable_of_span [FiniteDimensional k E] (h : ∀ x : E, x ∈ powers k p E) :
    Algebra.IsSeparable k E := by
  obtain ⟨e, he⟩ := finInsepDegree_eq_pow k E p
  let S := separableClosure k E
  have := expChar_of_injective_algebraMap (algebraMap k S).injective p
  have hs : powers k (p ^ e) E ≤ S.toSubalgebra.toSubmodule := by
    apply Submodule.span_le.mpr
    rintro _ ⟨x, rfl⟩
    obtain ⟨a, ha⟩ := TauCeti.IsPurelyInseparable.pow_mem_of_finrank_le_pow S E p
      (n := e) he.le x
    change x ^ p ^ e ∈ S
    rw [← ha]; exact a.property
  exact (separableClosure.eq_top_iff k E).mp
    (top_unique fun x _ ↦ hs (iterate_span h e x))

theorem sep_iff_span [FiniteDimensional k E] :
    Algebra.IsSeparable k E ↔ ∀ x : E, x ∈ powers k p E := by
  refine ⟨fun h x ↦ ?_, separable_of_span⟩
  have ht := Curves.span_powers p 1 (powers k p E) (fun y ↦ by
    rw [pow_one]; exact pow_mem k p y)
  rw [ht]; trivial

theorem degree_growth [Algebra F E] [IsScalarTower k F E] [FiniteDimensional k E]
    [IsPurelyInseparable F E] (hs : ¬ Algebra.IsSeparable k F)
    (h : ∀ x : F, algebraMap F E x ∈ powers k p E) :
    p * finrank k F ≤ finrank k E := by
  have := expChar_of_injective_algebraMap (algebraMap k F).injective p
  have : FiniteDimensional F E := Module.Finite.of_restrictScalars_finite k _ _
  have hn : ¬ Algebra.IsSeparable k E :=
    fun _ ↦ hs (Algebra.isSeparable_tower_bot_of_isSeparable k F E)
  obtain ⟨e, he⟩ := IsPurelyInseparable.finrank_eq_pow F E p
  rw [← finrank_mul_finrank k F E, mul_comm p]
  apply Nat.mul_le_mul_left
  cases e with
  | zero =>
    rw [pow_zero] at he
    apply (hn (separable_of_span (p := p) _)).elim
    intro y
    obtain ⟨x, rfl⟩ := (Algebra.finrank_eq_one_iff_bijective_algebraMap.mp he).2 y
    exact h x
  | succ e => rw [he]; exact Nat.le_self_pow (by omega) _

open IsLocalRing

omit [ExpChar k p] in
theorem residue_span {D : Type*} [CommRing D] [IsLocalRing D] [Algebra k D]
    {x : D} (hx : x ∈ powers k p D) :
    residue D x ∈ powers k p (ResidueField D) :=
  map_mem (IsScalarTower.toAlgHom k D (ResidueField D)) hx

end Curves.PowerSpan
