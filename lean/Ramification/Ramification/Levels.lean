/-
Copyright (c) 2026 The Curves contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Curves contributors
-/
module

public import Ramification.Digits

/-! # Compatible numbering of nested transitive partitions (Lemma 2.5) -/

@[expose] public section
noncomputable section

namespace Ramification.Dedekind

variable {ι α β : Type*} [Nonempty ι] [Fintype α] [Fintype β]

/-- Transitivity by permutations that preserve all levels simultaneously. -/
def TransitiveLevels {Y : ℕ → Type*} (f : ∀ r, ι → Y r) : Prop :=
  ∀ i j : ι, ∃ e : Equiv.Perm ι, e i = j ∧
    ∀ r x y, f r (e x) = f r (e y) ↔ f r x = f r y

omit [Nonempty ι] [Fintype α] in
private theorem lift_perm [Finite α] {f : ι → α} (hf : Function.Surjective f) (e : Equiv.Perm ι)
    (he : ∀ x y, f (e x) = f (e y) ↔ f x = f y) :
    ∃ p : Equiv.Perm α, ∀ i, p (f i) = f (e i) := by
  obtain ⟨s, hs⟩ := hf.hasRightInverse
  let p := fun x ↦ f (e (s x))
  have hp : Function.Injective p := fun x y h ↦
    (hs x).symm.trans (((he _ _).mp h).trans (hs y))
  exact ⟨Equiv.ofBijective p hp.bijective_of_finite, fun i ↦ (he _ _).mpr (hs _)⟩

private theorem refinement {f : ι → α} {g : ι → β} (hf : Function.Surjective f)
    (hg : Function.Surjective g) (hfg : ∀ x y, g x = g y → f x = f y)
    (ht : ∀ i j : ι, ∃ e : Equiv.Perm ι, e i = j ∧
      (∀ x y, f (e x) = f (e y) ↔ f x = f y) ∧
      (∀ x y, g (e x) = g (e y) ↔ g x = g y)) :
    ∃ b : ℕ, Fintype.card β = b * Fintype.card α ∧
      ∃ digit : ι → Fin b, ∀ i j, g i = g j ↔ f i = f j ∧ digit i = digit j := by
  classical
  obtain ⟨s, hs⟩ := hg.hasRightInverse
  let p := fun y ↦ f (s y)
  have hp (i : ι) : p (g i) = f i := hfg _ _ (hs _)
  let fiber := fun x ↦ {y : β // p y = x}
  have heq (x z : α) : Fintype.card (fiber x) = Fintype.card (fiber z) := by
    obtain ⟨i, rfl⟩ := hf x
    obtain ⟨j, rfl⟩ := hf z
    obtain ⟨e, rfl, he, he'⟩ := ht i j
    obtain ⟨u, hu⟩ := lift_perm hg e he'
    apply Fintype.card_congr
    apply Equiv.subtypeEquiv u
    intro y
    obtain ⟨k, rfl⟩ := hg y
    rw [hu, hp, hp, he]
  let b := Fintype.card (fiber (f (Classical.arbitrary ι)))
  let d (x : α) : fiber x ≃ Fin b := Fintype.equivFinOfCardEq (heq x _)
  refine ⟨b, ?_, fun i ↦ d (p (g i)) ⟨g i, rfl⟩, ?_⟩
  · rw [← Fintype.card_congr (Equiv.sigmaFiberEquiv p), Fintype.card_sigma]
    rw [Finset.sum_eq_card_nsmul (b := b) (fun x _ ↦ heq x _)]
    simp [mul_comm]
  · intro i j
    constructor
    · intro hij
      exact ⟨hfg _ _ hij, congrArg (fun y ↦ d (p y) ⟨y, rfl⟩) hij⟩
    · rintro ⟨he, hd⟩
      have h (x y : β) (hxy : p x = p y)
          (heq : d (p x) ⟨x, rfl⟩ = d (p y) ⟨y, rfl⟩) : x = y := by
        have h' : d (p x) ⟨y, hxy.symm⟩ = d (p y) ⟨y, rfl⟩ := by
          clear heq
          generalize p x = a at hxy ⊢
          subst a
          rfl
        exact congrArg Subtype.val ((d (p x)).injective (heq.trans h'.symm))
      exact h _ _ (by rw [hp, hp, he]) hd

variable {Y : ℕ → Type*} [∀ r, Fintype (Y r)] (f : ∀ r, ι → Y r)
  (hf : ∀ r, Function.Surjective (f r)) (ht : TransitiveLevels f)
  (hn : ∀ r i j, f (r + 1) i = f (r + 1) j → f r i = f r j)

include hf ht hn in
theorem number_levels (h₀ : Fintype.card (Y 0) = 1) (N : ℕ) :
    let c := fun r ↦ Fintype.card (Y r)
    (∀ i j, i ≤ j → j ≤ N → c i ∣ c j) ∧
    ∃ l : ι → Fin (c N), ∀ r ≤ N, ∀ i j, f r i = f r j ↔ (l i).val % c r = (l j).val % c r := by
  intro c
  induction N with
  | zero =>
    have h1 : c 0 = 1 := h₀
    refine ⟨fun i j hi hj ↦ by simp [show i = j by omega], fun _ ↦ ⟨0, by omega⟩, ?_⟩
    obtain ⟨x, hx⟩ := Fintype.card_eq_one_iff.mp h₀
    intro r hr i j
    rw [Nat.eq_zero_of_le_zero hr]
    exact iff_of_true ((hx _).trans (hx _).symm) rfl
  | succ N ih =>
    obtain ⟨hd, l, hl⟩ := ih
    obtain ⟨b, hb, d, he⟩ := refinement (hf N) (hf (N + 1)) (hn N) (by
      intro i j
      obtain ⟨e, he, he'⟩ := ht i j
      exact ⟨e, he, he' N, he' _⟩)
    have hc : c (N + 1) = b * c N := hb
    have hd' : c N ∣ c (N + 1) := hc.symm ▸ dvd_mul_left _ _
    let L (i : ι) := (finProdFinEquiv (d i, l i)).cast hc.symm
    have hmod (i : ι) : (L i).val % c N = (l i).val := by
      change ((l i).val + c N * (d i).val) % c N = _
      rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (l i).isLt]
    have hl' (i j : ι) : f N i = f N j ↔ l i = l j := by
      rw [hl N le_rfl, Nat.mod_eq_of_lt (l i).isLt, Nat.mod_eq_of_lt (l j).isLt, Fin.ext_iff]
    refine ⟨?_, L, ?_⟩
    · intro i j hi hj
      by_cases h : j ≤ N
      · exact hd i j hi h
      by_cases h' : i = j
      · rw [h']
      rw [show j = N + 1 by omega]
      exact (hd i N (by omega) le_rfl).trans hd'
    · intro r hr i j
      by_cases h : r ≤ N
      · rw [← Nat.mod_mod_of_dvd _ (hd r N h le_rfl), hmod,
          ← Nat.mod_mod_of_dvd (L j).val (hd r N h le_rfl), hmod, hl r h]
      rw [show r = N + 1 by omega, Nat.mod_eq_of_lt (L i).isLt,
        Nat.mod_eq_of_lt (L j).isLt, he, hl', ← Fin.ext_iff]
      simp [L, and_comm]

end Ramification.Dedekind
