/-
Copyright (c) 2026 The Ramification contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Ramification contributors
-/
module

public import Ramification.FourBranches

/-! # Local invariants over the marked points -/

@[expose] public section
noncomputable section

open TauCeti TauCeti.Place IntermediateField

universe u

namespace Ramification.Four

variable {k : Type u} [Field k]

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry Curves Curves.Modification Module
open Ramification.Curve

variable {V W : Scheme.{u}} [V.Over (Spec (.of k))] [V.IsCurveOver k] [IsRegular V]
  [W.Over (Spec (.of k))] [W.IsCurveOver k]
  [Algebra (RatFunc k) V.functionField] [IsScalarTower k (RatFunc k) V.functionField]
  [FiniteDimensional (RatFunc k) V.functionField]
  (ν : V ⟶ W) [IsFinite ν] [IsModification ν] [ν.IsOver (Spec (.of k))]
  (hi : Function.Injective ν) (hw : StalkPowers ν 2)

open Classical in
structure Marks (a : k) (S T : Finset k) : Prop where
  disjoint : Disjoint S T
  split : ∀ b ∈ T, ∃ c : k, c ^ 2 - c = value S b
  nonsquare : ∀ b ∈ S ∪ T, ∀ d : k, d ^ 2 + (a + b * evalProduct T b ^ 2) ≠ 0

open Classical in
structure Table (S T : Finset k) : Prop where
  marked : ∀ (w : closedPoints V) (b : k), b ∈ S ∪ T → below k w = point b →
    finrank k (V.residueField w.val) = 1 ∧
    (pointPlace k w).ramificationIdx (RatFunc k) = (if b ∈ S then 2 else 1) ∧
    completedDelta ν k w.val = 1 ∧ normalizationLocalLoss ν 2 k hi (by decide) hw w = unitLoss
  other : ∀ w : closedPoints V, (∀ b ∈ S ∪ T, below k w ≠ point b) →
    completedDelta ν k w.val = 0

theorem table [CharP k 2] {S T : Finset k} {a : k} (hm : Marks a S T)
  {z : V.functionField} (hz : z ^ 2 - z = algebraMap (RatFunc k) V.functionField (rhs S))
  (hg : adjoin (RatFunc k) {z} = ⊤) (hd : finrank (RatFunc k) V.functionField = 2)
  {E : Type u} [Field E] [Algebra V.functionField E] [CharP E 2]
  {y : E} (hy : y ^ 2 = algebraMap V.functionField E
    (algebraMap (RatFunc k) V.functionField (radicand a T)))
  (hgen : adjoin V.functionField {y} = ⊤)
  (him : ∀ w : closedPoints V, PowerImage V.functionField E 2 (stalkAlg k ν w.val).range) :
    Table ν hi hw S T := by
  classical
  constructor
  · intro w b hb he
    have := stalk_local k ν w.val
    have ha : DivisionClosed (stalkAlg k ν w.val).range := divisionClosed_range (stalkAlg k ν w.val)
    have hc : finrank k (V.residueField w.val) = 1 ∧
        (pointPlace k w).ramificationIdx (RatFunc k) = (if b ∈ S then 2 else 1) ∧
        CuspData (stalkAlg k ν w.val).range := by
      split_ifs with hs
      · exact ramified_branch w hz hg hd hy hgen ha (him w) (hm.nonsquare b hb) he hs
          (Finset.disjoint_left.mp hm.disjoint hs)
      · have ht := (Finset.mem_union.mp hb).resolve_left hs
        exact split_branch w hz hg hy hgen ha (him w) (hm.nonsquare b hb) he hs ht (hm.split b ht)
    obtain ⟨hr, hi', hn, t, ht, ht'⟩ := hc
    exact ⟨hr, hi', cusp_loss ν hi hw w hr ht ((him w).pow_mem t) ht' (fun h ↦ hn h)⟩
  · intro w hn
    by_cases h : below k w = infty k
    · obtain ⟨hr, t, ht, hm'⟩ := infinity_branch w hz hg hd hy (him w) h
      exact delta_of_parameter ν hi w hr ht hm'
    have := stalk_local k ν w.val
    exact completedDelta_of_surjective k ν hi w.val
      (ordinary w hz hg hy (divisionClosed_range _) (him w) h
        (fun b hb ↦ hn b (Finset.mem_union_left _ hb))
        (fun b hb ↦ hn b (Finset.mem_union_right _ hb)))

end Ramification.Four
