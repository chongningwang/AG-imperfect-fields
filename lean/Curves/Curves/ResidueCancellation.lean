/-
Copyright (c) 2026 The Curves contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Ramification contributors
-/
module

public import Curves.DescendLength

/-! # Cancelling the common separable degree in the local Tate formula -/

@[expose] public section
noncomputable section

open Module IsLocalRing

namespace Curves.TateLocal

variable (k K F L : Type*) [Field k] [Field K] [Field F] [Field L]
  [Algebra k K] [Algebra k F] [Algebra k L] [Algebra F L] [Algebra K L]
  [IsScalarTower k F L] [IsScalarTower k K L]
  [IsPurelyInseparable k K] [IsPurelyInseparable F L]
  [FiniteDimensional k F] [FiniteDimensional K L]

omit [FiniteDimensional k F] in
theorem common_separable_degree :
    Field.finSepDegree k F = Field.finSepDegree K L := by
  have h := (Field.finSepDegree_mul_finSepDegree_of_isAlgebraic k F L).trans
    (Field.finSepDegree_mul_finSepDegree_of_isAlgebraic k K L).symm
  rwa [IsPurelyInseparable.finSepDegree_eq_one F L, IsPurelyInseparable.finSepDegree_eq_one k K,
    mul_one, one_mul] at h

variable {p : ℕ} [Fact p.Prime] [CharP k p]

theorem common_degree_powers :
    ∃ a r s : ℕ, 0 < a ∧ finrank k F = a * p ^ r ∧ finrank K L = a * p ^ s := by
  have := expChar_of_injective_algebraMap (algebraMap k K).injective p
  obtain ⟨r, hr⟩ := finInsepDegree_eq_pow k F p
  obtain ⟨s, hs⟩ := finInsepDegree_eq_pow K L p
  have h₁ := Field.finSepDegree_mul_finInsepDegree k F
  have h₂ := Field.finSepDegree_mul_finInsepDegree K L
  rw [hr] at h₁
  rw [hs, ← common_separable_degree k K F L] at h₂
  refine ⟨_, r, s, ?_, h₁.symm, h₂.symm⟩
  exact Nat.pos_of_ne_zero fun h ↦ finrank_pos.ne' (h₁.symm.trans (by rw [h, zero_mul]))

variable (D A : Type*) [CommRing D] [IsLocalRing D] [CommRing A] [IsLocalRing A]
  [Algebra k D] [Algebra k A] [Algebra D A] [IsScalarTower k D A] [IsLocalHom (algebraMap D A)]
  [Algebra K A] [IsScalarTower k K A]

theorem residue_tower : IsScalarTower k (ResidueField D) (ResidueField A) := by
  apply IsScalarTower.of_algebraMap_eq
  intro x
  rw [IsScalarTower.algebraMap_apply k D (ResidueField D),
    IsScalarTower.algebraMap_apply k D (ResidueField A),
    IsScalarTower.algebraMap_apply D (ResidueField D) (ResidueField A)]

omit [Algebra k A] [IsScalarTower k D A] in
include k in
theorem residue_pure {e : ℕ} (h : ∀ z : A, ∃ a, algebraMap D A a = z ^ p ^ e) :
    IsPurelyInseparable (ResidueField D) (ResidueField A) := by
  have := expChar_of_injective_algebraMap (algebraMap k (ResidueField D)).injective p
  apply (isPurelyInseparable_iff_pow_mem (ResidueField D) p).mpr
  intro z
  obtain ⟨x, rfl⟩ := residue_surjective z
  obtain ⟨a, ha⟩ := h x
  exact ⟨e, residue D a, by rw [ResidueField.algebraMap_residue, ha, map_pow]⟩

theorem residue_cancel [FiniteDimensional k (ResidueField D)]
    [FiniteDimensional K (ResidueField A)] {e : ℕ}
    (h : ∀ z : A, ∃ a, algebraMap D A a = z ^ p ^ e)
    (E : IntermediateField k K) [FiniteDimensional k E] {m n : ℕ}
    (he : m * finrank k (ResidueField D) = n * finrank K (ResidueField A) * finrank k E)
    (hd : p - 1 ∣ 2 * m) : p - 1 ∣ 2 * n := by
  have := residue_tower k D A
  have := residue_pure k D A h
  obtain ⟨a, r, s, ha, hr, hs⟩ :=
    common_degree_powers k K (ResidueField D) (ResidueField A) (p := p)
  obtain ⟨j, hj⟩ := IsPurelyInseparable.finrank_eq_pow k E p
  rw [hr, hs, hj] at he
  exact cancel_residue_degree Fact.out ha he hd

end Curves.TateLocal
