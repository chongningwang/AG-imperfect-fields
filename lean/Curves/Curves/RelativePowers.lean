/-
Copyright (c) 2026 The Ramification contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Ramification contributors
-/
module

public import TauCeti.FieldTheory.FunctionField.SeparablyGenerated
public import TauCeti.FieldTheory.IntermediateField.Adjoin.EqTop
public import TauCeti.FieldTheory.PurelyInseparable.Exponent

/-! # The relative power subfield of a geometrically reduced function field -/

@[expose] public section
noncomputable section

open IntermediateField Module
open scoped IntermediateField

namespace Curves

variable (k : Type*) [Field k] (F : Type*) [Field F] [Algebra k F]

/-- The compositum of the constants and all q-th powers in F. -/
def relativePowers (q : ℕ) : IntermediateField k F :=
  IntermediateField.adjoin k (Set.range fun x : F ↦ x ^ q)

variable [Algebra.IsGeometricallyReduced k F] (hF : TauCeti.IsFunctionField k F)
  (p : ℕ) [ExpChar F p] (e : ℕ)

include hF in
/-- A separating parameter generates F over any intermediate field containing
all q-th powers. In particular the degree is at most q even over imperfect k. -/
theorem degree_le_of_powers (E : IntermediateField k F) (hE : ∀ x : F, x ^ p ^ e ∈ E) :
    FiniteDimensional E F ∧ finrank E F ≤ p ^ e := by
  obtain ⟨t, _, hs⟩ := hF.exists_transcendental_and_isSeparable_adjoin_of_isGeometricallyReduced
  let B := E⟮t⟯
  have le : k⟮t⟯ ≤ B.restrictScalars k :=
    adjoin_simple_le_iff.mpr (mem_adjoin_simple_self E t)
  let _ : Algebra k⟮t⟯ B := (IntermediateField.inclusion le).toAlgebra
  have : IsScalarTower k⟮t⟯ B F := .of_algebraMap_eq fun _ ↦ rfl
  have := (algebraMap B F).expChar (algebraMap B F).injective p
  have : IsPurelyInseparable B F := by
    apply (isPurelyInseparable_iff_pow_mem B p).mpr
    intro x
    exact ⟨e, ⟨_, B.algebraMap_mem ⟨_, hE x⟩⟩, rfl⟩
  have top : B = ⊤ := by
    apply top_unique
    intro x _
    obtain ⟨y, rfl⟩ := IsPurelyInseparable.inseparable B x
      ((Algebra.IsSeparable.isSeparable k⟮t⟯ x).tower_top B)
    exact y.property
  have hp := pow_pos (expChar_pos F p) e
  have ht : IsIntegral E t := IsIntegral.of_pow hp
    (isIntegral_algebraMap (R := E) (A := F) (x := ⟨_, hE t⟩))
  have := IntermediateField.adjoin.finiteDimensional ht
  constructor
  · apply Module.finite_of_finrank_pos
    rw [← IntermediateField.finrank_top', ← top]
    exact finrank_pos
  · exact TauCeti.IntermediateField.finrank_le_of_adjoin_simple_eq_top_of_pow_mem
      top hp.ne' ⟨⟨_, hE t⟩, rfl⟩

include hF in
/-- Any intermediate field of purely inseparable index q equals k F^q. -/
theorem relativePowers_eq (E : IntermediateField k F) [FiniteDimensional E F]
    [IsPurelyInseparable E F] (hd : finrank E F = p ^ e) :
    relativePowers k F (p ^ e) = E := by
  have := (algebraMap E F).expChar (algebraMap E F).injective p
  have le : relativePowers k F (p ^ e) ≤ E := by
    apply IntermediateField.adjoin_le_iff.mpr
    rintro _ ⟨x, rfl⟩
    obtain ⟨a, ha⟩ := TauCeti.IsPurelyInseparable.pow_mem_of_finrank_le_pow E F p hd.le x
    change x ^ p ^ e ∈ E
    rw [← ha]
    exact a.property
  obtain ⟨fin, bound⟩ := degree_le_of_powers k F hF p e (relativePowers k F (p ^ e))
    (fun x ↦ IntermediateField.subset_adjoin k _ (Set.mem_range_self x))
  exact IntermediateField.eq_of_le_of_finrank_le' le (bound.trans hd.ge)

end Curves
