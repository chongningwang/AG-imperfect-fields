/-
Copyright (c) 2026 The Curves contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Curves contributors
-/
module

public import Ramification.Interpolation

/-! # Distinct congruence counts and the factorization of the Hilbert polynomial -/

@[expose] public section
noncomputable section

open Module IsDiscreteValuationRing IsLocalRing Finset

namespace Ramification.Dedekind

variable {R ι : Type*} [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]

open Polynomial

/-- The formula in Lemma 2.5, with r indexed from zero in Lean. -/
def smithOrder (x : ι → R) (j : ℕ) := ∑ᶠ r : ℕ, j / count x (r + 1)

/-- Enumerate each distinct residue count once, including level zero. -/
structure Breaks (x : ι → R) where
  h : ℕ
  d : ℕ → ℕ
  strict : StrictMonoOn d (Set.Iic h)
  values : d '' Set.Iic h = Set.range (count x)

variable {x : ι → R}
section
variable [Fintype ι]
local notation "m" => Fintype.card ι

namespace Ordering

variable (o : Ordering x)

theorem smithOrder_eq {j : ℕ} (hj : j < m) :
    smithOrder x j = jump (count x) o.N j := by
  apply finsum_eq_sum_of_support_subset
  intro r hr
  rw [mem_coe, mem_range]
  by_contra! h
  exact hr (by dsimp; rw [o.stable (r := r + 1) (h.trans (Nat.le_succ _)), Nat.div_eq_of_lt hj])

include o in
theorem exists_breaks : Nonempty (Breaks x) := by
  let s := (range (o.N + 1)).image (count x)
  have hs : (s : Set ℕ) = Set.range (count x) := by
    ext a
    simp only [s, mem_coe, mem_image, mem_range, Set.mem_range]
    constructor
    · rintro ⟨r, _, rfl⟩
      exact ⟨r, rfl⟩
    rintro ⟨r, rfl⟩
    rcases lt_or_ge r o.N with h | h
    · exact ⟨r, by omega, rfl⟩
    exact ⟨o.N, by omega, by rw [o.stable h, o.stable le_rfl]⟩
  have hp : 0 < s.card := card_pos.mpr ⟨count x 0, show count x 0 ∈ (s : Set ℕ) by
    rw [hs]; exact Set.mem_range_self _⟩
  let e := s.orderEmbOfFin rfl
  let d := fun i ↦ if hi : i < s.card then e ⟨i, hi⟩ else m
  refine ⟨⟨s.card - 1, d, ?_, ?_⟩⟩
  · intro i hi j hj hij
    change j ≤ s.card - 1 at hj
    simp only [d, dite_eq_left (show i < s.card by omega),
      dite_eq_left (show j < s.card by omega)]
    exact e.strictMono hij
  rw [← hs, ← range_orderEmbOfFin s rfl]
  ext a
  constructor
  · rintro ⟨i, hi, rfl⟩
    change i ≤ s.card - 1 at hi
    exact ⟨⟨i, by omega⟩, by simp [d, e, show i < s.card by omega]⟩
  rintro ⟨i, rfl⟩
  refine ⟨i.val, show i.val ≤ s.card - 1 by omega, ?_⟩
  simp [d, i.isLt, e]

include o in
theorem dvd_of_le (i j : ℕ) (hij : i ≤ j) : count x i ∣ count x j := by
  by_cases h : j ≤ o.N
  · exact o.dvd i j hij h
  rw [o.stable (le_of_not_ge h)]
  rcases le_total i o.N with hi | hi
  · rw [← o.stable le_rfl]
    exact o.dvd _ _ hi le_rfl
  rw [o.stable hi]

end Ordering
end

namespace Breaks

variable (b : Breaks x)

theorem level {i : ℕ} (hi : i ≤ b.h) : ∃ r, count x r = b.d i := by
  change b.d i ∈ Set.range (count x)
  rw [← b.values]
  exact ⟨i, hi, rfl⟩

variable [Nonempty ι]

theorem pos [Finite ι] {i : ℕ} (hi : i ≤ b.h) : 0 < b.d i := by
  obtain ⟨r, hr⟩ := b.level hi
  rw [← hr]
  exact count_pos _ _

theorem first [Finite ι] : b.d 0 = 1 := by
  have h : 1 ∈ b.d '' Set.Iic b.h := by rw [b.values]; exact ⟨0, count_zero _⟩
  obtain ⟨i, hi, he⟩ := h
  exact le_antisymm ((b.strict.monotoneOn (Nat.zero_le b.h) hi (Nat.zero_le _)).trans_eq he)
    (b.pos (Nat.zero_le _))

theorem dvd [Fintype ι] (o : Ordering x) {i j : ℕ} (hi : i ≤ j) (hj : j ≤ b.h) : b.d i ∣ b.d j := by
  obtain ⟨r, hr⟩ := b.level (hi.trans hj)
  obtain ⟨s, hs⟩ := b.level hj
  have hle := b.strict.monotoneOn (hi.trans hj) hj hi
  rw [← hr, ← hs] at hle ⊢
  rcases le_total r s with h | h
  · exact o.dvd_of_le _ _ h
  rw [le_antisymm hle (Nat.le_of_dvd (count_pos _ _) (o.dvd_of_le _ _ h))]

theorem last [Fintype ι] (o : Ordering x) : b.d b.h = Fintype.card ι := by
  obtain ⟨r, hr⟩ := b.level le_rfl
  have h : Fintype.card ι ∈ b.d '' Set.Iic b.h := by rw [b.values]; exact ⟨o.N, o.stable le_rfl⟩
  obtain ⟨i, hi, he⟩ := h
  apply le_antisymm
  · rw [← hr, ← o.stable (le_max_left o.N r)]
    exact Nat.le_of_dvd (count_pos _ _) (o.dvd_of_le _ _ (le_max_right _ _))
  rw [← he]
  exact b.strict.monotoneOn hi Set.self_mem_Iic hi

theorem radix_pos [Finite ι] {i : ℕ} (hi : i < b.h) : 0 < b.d (i + 1) / b.d i :=
  Nat.div_pos (b.strict.monotoneOn hi.le hi (Nat.le_succ _)) (b.pos hi.le)

/-- The mixed-radix product, with the repeated levels removed. -/
theorem product [Fintype ι] (o : Ordering x) :
    (∑ j ∈ range (Fintype.card ι), (X : ℕ[X]) ^ jump (count x) o.N j) =
      ∏ i ∈ range b.h, ∑ k ∈ range (b.d (i + 1) / b.d i),
        X ^ (k * smithOrder x (b.d i)) := by
  have hc : ∀ i < b.h, ∀ r < o.N, count x (r + 1) ∣ b.d i ∨ b.d (i + 1) ≤ count x (r + 1) := by
    intro i hi r _
    have hm : count x (r + 1) ∈ b.d '' Set.Iic b.h := by
      rw [b.values]
      exact Set.mem_range_self _
    obtain ⟨l, hl, he⟩ := hm
    rw [← he]
    rcases le_or_gt l i with h | h
    · exact Or.inl (b.dvd o h hi.le)
    exact Or.inr (b.strict.monotoneOn hi hl h)
  rw [← b.last o, factorization b.d b.h b.first (fun _ h ↦ b.pos h)
    (fun _ h ↦ b.dvd o (Nat.le_succ _) h) hc]
  apply prod_congr rfl
  intro i hi
  have hi' := mem_range.mp hi
  have hlt := (b.strict hi'.le Set.self_mem_Iic hi').trans_eq (b.last o)
  rw [o.smithOrder_eq hlt]

end Breaks
end Ramification.Dedekind
