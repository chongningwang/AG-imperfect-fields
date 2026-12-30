/-
Copyright (c) 2026 The Ramification contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Ramification contributors
-/
module

public import Curves.RelativePowers
public import TauCeti.FieldTheory.RatFunc.PowerTower
public import Mathlib.FieldTheory.PurelyInseparable.Tower

/-! # Degree of the relative power subfield over arbitrary constants -/

@[expose] public section
noncomputable section

open IntermediateField Module
open scoped IntermediateField

namespace Curves

variable {k F : Type*} [Field k] [Field F] [Algebra k F] (p : ℕ) [ExpChar F p] (e : ℕ)

/-- Replacing a separating parameter by its q-th power gives inseparable degree q. -/
theorem insepDegree_parameter {t : F} (ht : Transcendental k t) [Algebra.IsSeparable k⟮t⟯ F] :
    Field.finInsepDegree k⟮t ^ p ^ e⟯ F = p ^ e := by
  let A := k⟮t ^ p ^ e⟯
  let B := k⟮t⟯
  have le : A ≤ B :=
    adjoin_simple_le_iff.mpr (B.toSubfield.pow_mem (mem_adjoin_simple_self k t) (p ^ e))
  let _ : Algebra A B := (IntermediateField.inclusion le).toAlgebra
  have : IsScalarTower A B F := .of_algebraMap_eq fun _ ↦ rfl
  have dim : finrank A B = p ^ e :=
    (relfinrank_eq_finrank_of_le le).symm.trans (ht.relfinrank_adjoin_pow_adjoin _)
  have := (algebraMap A F).expChar (algebraMap A F).injective p
  let σ := iterateFrobenius F p e
  have hc (a : k) : algebraMap k F a ∈ A.toSubfield.comap σ := by
    change (algebraMap k F a) ^ p ^ e ∈ A
    exact A.toSubfield.pow_mem (A.algebraMap_mem a) (p ^ e)
  have hb : B ≤ Subfield.toIntermediateField _ hc :=
    adjoin_simple_le_iff.mpr (mem_adjoin_simple_self k (t ^ p ^ e))
  have : IsPurelyInseparable A B := by
    apply (isPurelyInseparable_iff_pow_mem A p).mpr
    intro x
    exact ⟨e, ⟨_, hb x.property⟩, rfl⟩
  change Field.finInsepDegree A F = _
  rw [← Field.finInsepDegree_mul_finInsepDegree_of_isAlgebraic A B F,
    IsPurelyInseparable.finInsepDegree_eq, Algebra.IsSeparable.finInsepDegree_eq, mul_one, dim]

/-- For a geometrically reduced function field of one variable the compositum of
the constants and the q-th powers has index q, even over imperfect constants. -/
theorem finrank_relativePowers [Algebra.IsGeometricallyReduced k F]
    (hF : TauCeti.IsFunctionField k F) :
    finrank (relativePowers k F (p ^ e)) F = p ^ e := by
  obtain ⟨t, ht, hs⟩ := hF.exists_transcendental_and_isSeparable_adjoin_of_isGeometricallyReduced
  let A := k⟮t ^ p ^ e⟯
  have := hF.finiteDimensional_adjoin (ht.pow (pow_pos (expChar_pos F p) e))
  let E := (separableClosure A F).restrictScalars k
  have hd : finrank E F = p ^ e := insepDegree_parameter p e ht
  have : FiniteDimensional E F := Module.finite_of_finrank_pos
    (hd.symm ▸ pow_pos (expChar_pos F p) e)
  have : IsPurelyInseparable E F := inferInstanceAs (IsPurelyInseparable (separableClosure A F) F)
  rw [relativePowers_eq k F hF p e E hd, hd]

end Curves
