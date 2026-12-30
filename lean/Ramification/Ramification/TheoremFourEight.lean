/-
Copyright (c) 2026 The Ramification contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Ramification contributors
-/
module

public import Ramification.FourStable
public import Ramification.FourMarks
public import TauCeti.AlgebraicGeometry.Curves.TwoChartModel.ProjectiveEmbedding

/-! # Theorem 4.8 — equal fiber losses and different geometric genera -/

@[expose] public section
noncomputable section

open TauCeti TauCeti.Place IntermediateField

universe u

namespace Ramification.Four

variable {k : Type u} [Field k]


open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry Curves.Cover Module
open Sharp Curves Ramification.Curve

attribute [local instance] line_regular lineModel_regular


variable [CharP k 2]

/-- All assertions for the member of geometric genus r, with common fiber profile L. -/
def Member (m r : ℕ) (L : closedPoints (projectiveLine k) → ℝ → ℝ) (s : Source k 2 1) : Prop :=
  let _ := s.cover.functionFieldMap.hom.toAlgebra
  finrank (projectiveLine k).functionField s.curve.functionField = 4 ∧
  Field.finInsepDegree (projectiveLine k).functionField s.curve.functionField = 2 ∧
  s.curve.IsCurveOver k ∧ IsRegular s.curve ∧ s.curve.IsProjectiveOver k ∧
  IsFinite s.cover ∧ IsDominant s.cover ∧ s.cover.IsOver (Spec (.of k)) ∧
  ∃ hg : GeometricallyIntegral (s.curve ↘ Spec (.of k)),
    s.curve.genus k = 2 * m ∧ geometricGenus k s.curve = r ∧
    geometricDeltas k s.curve = Multiset.replicate (2 * m - r) 1 ∧
    IsGreatest {δ | δ ∈ geometricDeltas k s.curve} 1 ∧
    (∀ t, coverLoss k s.cover (fun _ ↦ hg) t =
      -(2 * (m : ℝ) + 1) * Real.log ((1 + Real.exp (-(2 * t))) / 2)) ∧
    HasProfile s L

open Classical in
theorem member {m r : ℕ} (hm : 0 < m) {S T : Finset k} {a : k}
    (hs : S.card = r) (ht : S.card + T.card = m) (ha : Marks a S T) :
    ∃ s : Source k 2 1, Member m r (profile (S ∪ T)) s := by
  obtain ⟨s, h⟩ := models a S T
  have hg := geometric s h
  obtain ⟨_, hd, hp⟩ := stable s h ha
  rw [show S.card + 2 * T.card = 2 * m - r by omega] at hd
  have (x : CodimensionOnePoint s.curve) : IsDiscreteValuationRing (s.curve.presheaf.stalk x.val) :=
    CodimensionOnePoint.isDiscreteValuationRing_stalk x
  refine ⟨s, s.degrees.2.2, s.degrees.2.1, inferInstance, inferInstance, inferInstance,
    inferInstance, inferInstance, inferInstance, hg,
    ?_, (geometric_genus s h).trans hs, hd, ?_, ?_, hp⟩
  · rw [arithmetic s h ha, ht]
  · rw [hd]
    exact ⟨Multiset.mem_replicate.mpr ⟨by omega, rfl⟩,
      fun _ hδ ↦ (Multiset.mem_replicate.mp hδ).2.le⟩
  · intro t
    rw [loss s h ha, ← ht, Nat.cast_add]

open Classical in
theorem family [IsAlgClosed k] (m : ℕ) (hm : 0 < m) :
    ∃ (U : Finset k) (s : Fin (m + 1) → Source (RatFunc k) 2 1), U.card = m ∧
      ∀ r, Member m r.val (profile (extend (RatFunc k) U)) (s r) := by
  obtain ⟨U, hu⟩ := Infinite.exists_subset_card_eq k m
  have H (r : Fin (m + 1)) :
      ∃ s : Source (RatFunc k) 2 1, Member m r.val (profile (extend (RatFunc k) U)) s := by
    obtain ⟨S, hs, hr⟩ := Finset.exists_subset_card_eq (show r.val ≤ U.card by omega)
    have he : extend (RatFunc k) U = extend (RatFunc k) S ∪ extend (RatFunc k) (U \ S) := by
      rw [extend, extend, extend, ← Finset.map_union, Finset.union_sdiff_of_subset hs]
    rw [he]
    apply member hm _ _ (marks (S := S) (T := U \ S) Finset.disjoint_sdiff)
    · simpa [extend] using hr
    · simp only [extend, Finset.card_map, Finset.card_sdiff_of_subset hs]
      omega
  choose s hs using H
  exact ⟨U, s, hu, hs⟩

/-- Theorem 4.8 over the rational function field in one variable over the
algebraic closure of the prime field of characteristic two. -/
theorem theoremFourEight (m : ℕ) (hm : 0 < m) :
    let K := RatFunc (AlgebraicClosure (ZMod 2))
    ∃ (s : Fin (m + 1) → Source K 2 1) (L : closedPoints (projectiveLine K) → ℝ → ℝ),
      ∀ r, Member m r.val L (s r) := by
  obtain ⟨U, s, _, hs⟩ := family (k := AlgebraicClosure (ZMod 2)) m hm
  exact ⟨s, _, hs⟩

end Ramification.Four
