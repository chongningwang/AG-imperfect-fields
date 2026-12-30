/-
Copyright (c) 2026 The Curves contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Curves contributors
-/
module

public import Ramification.Levels

/-! # Congruence classes of the conjugates -/

@[expose] public section
noncomputable section

open Module IsDiscreteValuationRing IsLocalRing Finset

namespace Ramification.Dedekind

variable {R ι : Type*} [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]

/-- Distinct reductions of the points modulo the r-th power of the maximal ideal. -/
def reduction (x : ι → R) (r : ℕ) (i : ι) :=
  Ideal.Quotient.mk (maximalIdeal R ^ r) (x i)

def count (x : ι → R) (r : ℕ) : ℕ := Nat.card (Set.range (reduction x r))

theorem reduction_eq (x : ι → R) (r : ℕ) (i j : ι) :
    reduction x r i = reduction x r j ↔ (r : ℕ∞) ≤ addVal R (x i - x j) :=
  Ideal.Quotient.eq.trans DVR.mem_pow_iff

section
variable [Finite ι] [Nonempty ι] {x : ι → R}

theorem count_pos (x : ι → R) (r : ℕ) : 0 < count x r := by
  unfold count
  exact Nat.card_pos

theorem count_zero (x : ι → R) : count x 0 = 1 := by
  classical
  let := Fintype.ofFinite ι
  rw [count, Nat.card_eq_fintype_card, Fintype.card_eq_one_iff]
  refine ⟨Set.rangeFactorization (reduction x 0) (Classical.arbitrary ι), ?_⟩
  rintro ⟨_, i, rfl⟩
  exact Subtype.ext ((reduction_eq _ _ _ _).mpr (by simp))

omit [Nonempty ι] in
/-- Above a finite cutoff every congruence class is a singleton. -/
theorem separates (hx : Function.Injective x) :
    ∃ N, ∀ r ≥ N, Function.Injective (reduction x r) := by
  let := Fintype.ofFinite ι
  let v := fun p : ι × ι ↦ (addVal R (x p.1 - x p.2)).toNat
  refine ⟨univ.sup v + 1, ?_⟩
  intro r hr i j he
  by_contra h
  have hv := (reduction_eq _ _ _ _).mp he
  rw [← ENat.natCast_toNat (mt addVal_eq_top_iff.mp (sub_ne_zero.mpr (hx.ne h)))] at hv
  have hle : r ≤ v (i, j) := by exact_mod_cast hv
  exact (Nat.not_succ_le_self _) (hr.trans (hle.trans (le_sup (f := v) (mem_univ _))))

end

variable [Fintype ι] [Nonempty ι] {x : ι → R}

/-- A compatible labelling together with a cutoff and its divisibility chain. -/
structure Ordering (x : ι → R) where
  N : ℕ
  label : Fin (Fintype.card ι) ≃ ι
  sep : ∀ r ≥ N, Function.Injective (reduction x r)
  dvd : ∀ i j, i ≤ j → j ≤ N → count x i ∣ count x j
  congr : ∀ r ≤ N, ∀ i j, reduction x r (label i) = reduction x r (label j) ↔
    i.val % count x r = j.val % count x r

theorem exists_ordering (hx : Function.Injective x) (ht : TransitiveLevels (reduction x)) :
    Nonempty (Ordering x) := by
  classical
  obtain ⟨N, hN⟩ := separates hx
  let Y (r : ℕ) := Set.range (reduction x r)
  let f (r : ℕ) : ι → Y r := Set.rangeFactorization (reduction x r)
  have hf (r : ℕ) : Function.Surjective (f r) := Set.rangeFactorization_surjective
  have eq (r : ℕ) (i j : ι) : f r i = f r j ↔ reduction x r i = reduction x r j :=
    Subtype.ext_iff
  have ht' : TransitiveLevels f := by
    intro i j
    obtain ⟨e, he, he'⟩ := ht i j
    exact ⟨e, he, fun r p q ↦ (eq _ _ _).trans ((he' r p q).trans (eq _ _ _).symm)⟩
  have hn (r : ℕ) (i j : ι) : f (r + 1) i = f (r + 1) j → f r i = f r j := by
    rw [eq, eq, reduction_eq, reduction_eq]
    exact fun h ↦ le_trans (by exact_mod_cast Nat.le_succ r) h
  have hc (r : ℕ) : Fintype.card (Y r) = count x r := (Nat.card_eq_fintype_card).symm
  obtain ⟨hd, l, hl⟩ := number_levels f hf ht' hn ((hc 0).trans (count_zero x)) N
  have hm : Fintype.card (Y N) = Fintype.card ι :=
    Fintype.card_congr (Equiv.ofBijective (f N)
      ⟨fun i j h ↦ hN N le_rfl ((eq N i j).mp h), hf N⟩).symm
  have hl' : Function.Injective l := by
    intro i j hij
    exact hN N le_rfl ((eq _ _ _).mp ((hl N le_rfl i j).mpr (by rw [hij])))
  let e := Equiv.ofBijective l ((Fintype.bijective_iff_injective_and_card _).mpr
    ⟨hl', hm.symm.trans (Fintype.card_fin _).symm⟩)
  let t := (finCongr hm.symm).trans e.symm
  refine ⟨N, t, hN, fun i j hij hj ↦ by rw [← hc, ← hc]; exact hd i j hij hj, ?_⟩
  intro r hr i j
  have he (i : Fin (Fintype.card ι)) : (l (t i)).val = i.val :=
    congrArg Fin.val (e.apply_symm_apply (finCongr hm.symm i))
  rw [← eq, hl r hr, he, he, ← hc]

omit [Nonempty ι] in
theorem Ordering.stable (o : Ordering x) {r : ℕ} (hr : o.N ≤ r) :
    count x r = Fintype.card ι :=
  (Nat.card_range_of_injective (o.sep r hr)).trans Nat.card_eq_fintype_card

end Ramification.Dedekind
