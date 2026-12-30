/-
Copyright (c) 2026 The Curves contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Curves contributors
-/
module

public import Ramification.ConductorLength

/-! # The conductor error in each reflected pair (Theorem 2.4(3)) -/

@[expose] public section
noncomputable section

open Module IsDiscreteValuationRing

namespace Ramification.DVR

variable {R B : Type*} [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
  [CommRing B] [Algebra R B] {A : Subalgebra R B} {n : ℕ} {a : Fin n → ℕ}
  {π : R} {m : ℕ}

variable [IsTorsionFree R B] (g : Generator A) (s : Diagonal A.toSubmodule a)
  (hπ : Irreducible π) (h : IsConductorExponent A π m)

include g s hπ h in
theorem defect_length_nat :
    Module.length R (defect A π m) = ↑(n * m - 2 * ∑ i, a i) := by
  have he := length_defect g s hπ h
  have ht : Module.length R (defect A π m) ≠ ⊤ := by
    intro ht
    rw [ht, top_add] at he
    exact ENat.natCast_ne_top _ he.symm
  have hn := congrArg ENat.toNat he
  rw [ENat.toNat_add ht (ENat.natCast_ne_top _), ENat.toNat_natCast, ENat.toNat_natCast] at hn
  rw [← Nat.eq_sub_of_add_eq hn, ENat.natCast_toNat ht]

variable [Module.Finite R B] (ha : Monotone a)

include g s hπ h ha

theorem pairs_of_eq (he : conductor A = powerLattice A π m) (i : Fin n) :
    a i + a i.rev = m := by
  obtain ⟨u⟩ := s.reflected hπ h
  have hm : Monotone (fun j : Fin n ↦ m - a j.rev) :=
    fun _ _ hij ↦ Nat.sub_le_sub_left (ha (Fin.rev_anti hij)) _
  have hc := (g.conductorDiagonal hπ h s).compare u ha hm he.le i
  have := pair_le g s hπ h ha i
  omega

omit [Module.Finite R B] in
/-- Multiplication by π shifts the orders of the conductor by one. -/
theorem pair_lower (hone : ∀ x ∈ conductor A, π • x ∈ powerLattice A π m) (i : Fin n) :
    m ≤ a i + a i.rev + 1 := by
  obtain ⟨u⟩ := s.reflected hπ h
  let v := g.conductorDiagonal hπ h s
  let f := π • (conductor A).subtype
  have hf : Function.Injective f := fun x y he ↦
    Subtype.ext (smul_right_injective A hπ.ne_zero he)
  let w : Diagonal (LinearMap.range f) (fun j ↦ a j + 1) :=
    Diagonal.ofMap f hf rfl v.inside v.ambient (fun j ↦ π * v.coeff j)
      (fun j ↦ by
        change π • (v.inside j : A) = _
        rw [v.diag, mul_smul])
      (fun j ↦ by rw [addVal_mul, addVal_uniformizer hπ, v.val, add_comm, Nat.cast_add,
        Nat.cast_one])
  have hm : Monotone (fun j : Fin n ↦ m - a j.rev) :=
    fun _ _ hij ↦ Nat.sub_le_sub_left (ha (Fin.rev_anti hij)) _
  have hw : Monotone (fun j ↦ a j + 1) := fun _ _ hij ↦ Nat.add_le_add_right (ha hij) _
  have hc := w.compare u hw hm (by rintro _ ⟨x, rfl⟩; exact hone _ x.property) i
  omega

/-- The smaller value is expressed by adding one, including when m = 0. -/
theorem one_step (hone : ∀ x ∈ conductor A, π • x ∈ powerLattice A π m) :
    (∀ i : Fin n, a i + a i.rev + 1 = m ∨ a i + a i.rev = m) ∧
    ↑(Finset.univ.filter fun i : Fin n ↦ a i + a i.rev + 1 = m).card =
      Module.length R (defect A π m) := by
  have hp (i : Fin n) : a i + a i.rev + 1 = m ∨ a i + a i.rev = m := by
    have := pair_le g s hπ h ha i
    have := pair_lower g s hπ h ha hone i
    omega
  refine ⟨hp, ?_⟩
  rw [defect_length_nat g s hπ h, Nat.cast_inj, Finset.card_filter]
  apply Nat.eq_sub_of_add_eq
  rw [two_mul]
  nth_rw 2 [← Equiv.sum_comp (Fin.revPerm (n := n)) a]
  simp only [Fin.revPerm_apply]
  simp only [← Finset.sum_add_distrib]
  calc
    _ = ∑ _ : Fin n, m := Finset.sum_congr rfl fun i _ ↦ by
      have := hp i
      split <;> omega
    _ = _ := by simp

end Ramification.DVR
