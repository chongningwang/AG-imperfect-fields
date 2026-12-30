/-
Copyright (c) 2026 The Ramification contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Ramification contributors
-/
module

public import Ramification.EightMarked
public import Ramification.FourCount

/-! # Counting the three singular branches -/

@[expose] public section
noncomputable section

open CategoryTheory AlgebraicGeometry TauCeti TauCeti.AlgebraicGeometry Module IsLocalRing
open Curves Curves.Cover Curves.Modification Ramification.Curve

universe u

namespace Ramification.Five

variable {k : Type u} [Field k]

open Four Place
variable {V W : Scheme.{u}} [V.Over (Spec (.of k))] [V.IsCurveOver k] [IsRegular V]
  [W.Over (Spec (.of k))] [W.IsCurveOver k]
  [Algebra (RatFunc k) V.functionField] [IsScalarTower k (RatFunc k) V.functionField]
  [FiniteDimensional (RatFunc k) V.functionField]
  (ν : V ⟶ W) [IsFinite ν] [IsModification ν] [ν.IsOver (Spec (.of k))]
  (hi : Function.Injective ν) (w : closedPoints V)
  (hd : finrank (RatFunc k) V.functionField = 1)

variable [CharP k 2] {a b : k} {E : Type u} [Field E] [Algebra V.functionField E]
  [CharP E 2] {y : E}
  (hy : y ^ 2 = algebraMap V.functionField E (algebraMap (RatFunc k) V.functionField (rad a b)))
  (hg : IntermediateField.adjoin V.functionField {y} = ⊤)
  (him : ∀ w : closedPoints V, PowerImage V.functionField E 2 (stalkAlg k ν w.val).range)


include hd hi hy hg him in
theorem deltas (ha : ∀ d : k, d ^ 2 + a ≠ 0) (hb : b ≠ 0) (hb' : b ≠ 1) :
    branchDeltas k ν hi = {1, 1, 2} ∧
    ∀ z : closedPoints V, completedDelta ν k z.val ≠ 0 →
      Algebra.IsSeparable k (V.residueField z.val) := by
  classical
  let T : Finset k := {0, 1, b}
  let s := support (k := k) ν hi
  let D (c : k) : ℕ := if c = b then 2 else 1
  have hm (c : k) (hc : c ∈ T) (z : closedPoints V) (hz : below k z = point c) :
      finrank k (V.residueField z.val) = 1 ∧ completedDelta ν k z.val = D c := by
    unfold D
    split
    · exact marked ν hi z hd hy hg (him z) ha hb hb' hz (e := 2) (by decide) (by decide)
        (.inr ⟨by assumption, rfl⟩)
    · exact marked ν hi z hd hy hg (him z) ha hb hb' hz (e := 1) (by decide) (by decide)
        (.inl ⟨by simp [T] at hc; tauto, rfl⟩)
  have hs : ∀ z ∈ s, below k z ∈ T.image point := by
    intro z hz
    change z ∈ (completedDelta_finite_support ν k hi).toFinset at hz
    rw [Set.Finite.mem_toFinset, Function.mem_support] at hz
    by_cases h : below k z = infty k
    · exact (hz (infinity ν hi z hd hy (him z) h)).elim
    by_contra hn
    simp only [T, Finset.image_insert, Finset.image_singleton, Finset.mem_insert,
      Finset.mem_singleton, not_or] at hn
    exact hz (ordinary ν hi z hy (him z) h hn.1 hn.2.1 hn.2.2
      (Algebra.finrank_eq_one_iff_bijective_algebraMap.mp hd).2)
  constructor
  · have : Algebra.IsSeparable (RatFunc k) V.functionField := by
      constructor
      intro x
      obtain ⟨r, rfl⟩ := (Algebra.finrank_eq_one_iff_bijective_algebraMap.mp hd).2 x
      exact isSeparable_algebraMap r
    unfold branchDeltas copies
    rw [← Finset.sum_fiberwise_of_maps_to hs, Finset.sum_image
      (show Function.Injective (point (k := k)) from adicOfIrreducible_X_sub_C_injective).injOn]
    trans ∑ c ∈ T, ({D c} : Multiset ℕ)
    · apply Finset.sum_congr rfl
      intro c hc
      let U := s.filter fun z ↦ below k z = point c
      have hu : ∀ z, z ∈ U ↔ below k z = point c := by
        intro z
        apply Finset.mem_filter.trans
        apply and_iff_right_of_imp
        intro hz
        apply (Set.Finite.mem_toFinset _).mpr
        change completedDelta ν k z.val ≠ 0
        rw [(hm c hc z hz).2]
        unfold D
        split <;> decide
      have he := rational_fiber k (point c) (degree_adicOfIrreducible_X_sub_C c) U hu
        (fun z hz ↦ (hm c hc z ((hu z).mp hz)).1)
      rw [Finset.sum_congr rfl (fun z _ ↦ index_one z hd), Finset.sum_const, smul_eq_mul,
        mul_one, hd] at he
      rw [← one_smul ℕ ({D c} : Multiset ℕ), ← he, ← Finset.sum_const]
      apply Finset.sum_congr rfl
      intro z hz
      obtain ⟨hr, hd'⟩ := hm c hc z ((hu z).mp hz)
      simp [branchDelta, hr, hd']
    · simp [T, D, hb.symm, hb'.symm, Multiset.singleton_add]
  · intro z hz
    obtain ⟨c, hc, he⟩ := Finset.mem_image.mp (hs z ((Set.Finite.mem_toFinset _).mpr hz))
    constructor
    intro x
    obtain ⟨r, rfl⟩ := (Algebra.finrank_eq_one_iff_bijective_algebraMap.mp
      (hm c hc z he.symm).1).2 x
    exact isSeparable_algebraMap r


end Ramification.Five
