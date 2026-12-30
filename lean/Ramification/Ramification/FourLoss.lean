/-
Copyright (c) 2026 The Ramification contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Ramification contributors
-/
module

public import Ramification.FourTwist

/-! # Summing the separable contributions over the line -/

@[expose] public section
noncomputable section

open TauCeti TauCeti.Place IntermediateField

universe u

namespace Ramification.Four

variable {k : Type u} [Field k]

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry Curves.Cover Module
open Sharp Curves Ramification.Curve

attribute [local instance] line_regular lineModel_regular

variable [CharP k 2] {a : k} {S T : Finset k}
  (s : Source k 2 1) (h : Equations a S T s.E) (d : SeparableFactor k s.cover)

def unitLoss (t : ℝ) : ℝ := -Real.log ((1 + Real.exp (-(2 * t))) / 2)

theorem unitLoss_eq {f : ℝ → ℝ}
    (hf : ∀ t, Real.exp (-f t) = EvenSigns.geometric 2 (2 * t) / 2) :
    f = unitLoss := by
  funext t
  rw [unitLoss, show 1 + Real.exp (-(2 * t)) = EvenSigns.geometric 2 (2 * t) by
    simp [EvenSigns.geometric, Finset.sum_range_succ], ← hf, Real.log_exp, neg_neg]

abbrev target (P : Place k (RatFunc k)) :=
  modelPoint (projectiveLine.functionFieldEquiv k) P

include h in
theorem pole_points :
    let _ := s.cover.functionFieldMap.hom.toAlgebra
    let _ := d.overK
    let _ := d.curve
    let _ := d.regular
    let _ := d.hDominant
    let _ := d.hFinite
    let _ := d.hOver
    ∃ j : ↥(poles S) ↪ closedPoints d.Z, ∀ P,
      onClosed d.h (j P) = target P.val ∧ differentExponent k d.h d.separable (j P) = 2 ∧
      separableLocalLoss k d.h d.separable (j P) = unitLoss := by
  intro _ _ _ _ _ _ _
  have H (P : ↥(poles S)) := pole s h d P.property
  unfold PoleFactor at H
  dsimp only at H
  choose j hj using H
  have hinj : Function.Injective j := by
    intro P Q hPQ
    apply Subtype.ext
    apply modelPoint_injective (projectiveLine.functionFieldEquiv k)
    rw [← (hj P).1, hPQ, (hj Q).1]
  exact ⟨⟨j, hinj⟩, fun P ↦ ⟨(hj P).1, (hj P).2.1, unitLoss_eq (by
    intro t; simpa using (hj P).2.2 t)⟩⟩

omit [CharP k 2] in
theorem pole_sum {ι : Type*} (j : ↥(poles S) ↪ ι) (f : ι → ℕ) (hf : ∀ P, f (j P) = 2) :
    ∑ x ∈ Finset.univ.map j, (f x : ℤ) = 2 * ((2 : ℤ) - 1) + 2 * S.card := by
  rw [Finset.sum_map]
  simp only [hf, Finset.sum_const, Finset.card_univ, Fintype.card_coe, poles_card, nsmul_eq_mul]
  push_cast
  ring

include h in
theorem separable_sum (t : ℝ) :
    separablePart k s.cover t = (S.card + 1 : ℝ) * unitLoss t := by
  let _ := s.cover.functionFieldMap.hom.toAlgebra
  obtain ⟨d⟩ := exists_separableFactor k s.cover
  let _ := d.overK
  have := d.curve
  have := d.regular
  have := d.hDominant
  have := d.hFinite
  have := d.hOver
  have := d.πDominant
  have := d.πFinite
  have := d.πOver
  have := geometric s h
  have := ConstantExtension.geometric_cover d.π k
  let _ := d.h.functionFieldMap.hom.toAlgebra
  have hd := d.degree.trans s.degrees.1
  obtain ⟨j, hj⟩ := pole_points s h d
  rw [separablePart_eq k s.cover (s.inseparable (by decide)) d,
    line_loss_sum k d.h d.separable (Finset.univ.map j) ?_, Finset.sum_map]
  · simp only [fun P ↦ (hj P).2.2, Finset.sum_const, Finset.card_univ, Fintype.card_coe,
      poles_card, nsmul_eq_mul, Nat.cast_add, Nat.cast_one]
  · intro _
    rw [hd, twist_genus s h d, Nat.cast_ofNat]
    exact pole_sum j _ (fun P ↦ (hj P).2.1)

include h in
theorem separable_support :
    let _ := s.cover.functionFieldMap.hom.toAlgebra
    let _ := d.overK
    let _ := d.curve
    let _ := d.regular
    let _ := d.hDominant
    let _ := d.hFinite
    let _ := d.hOver
    ∃ j : ↥(poles S) ↪ closedPoints d.Z,
      (∀ P, onClosed d.h (j P) = target P.val ∧
        finrank k (d.Z.residueField (j P).val) = 1 ∧
        separableLocalLoss k d.h d.separable (j P) = unitLoss) ∧
      ∀ x ∉ Set.range j, separableLocalLoss k d.h d.separable x = 0 := by
  intro _ _ _ _ _ _ _
  have := d.πDominant
  have := d.πFinite
  have := d.πOver
  have := geometric s h
  have := ConstantExtension.geometric_cover d.π k
  let _ := d.h.functionFieldMap.hom.toAlgebra
  obtain ⟨j, hj⟩ := pole_points s h d
  have he := line_different k d.h d.separable
  dsimp only at he
  rw [d.degree.trans s.degrees.1, twist_genus s h d, Nat.cast_ofNat,
    ← pole_sum j _ (fun P ↦ (hj P).2.1)] at he
  have hw (x : closedPoints d.Z) : 0 < finrank k (d.Z.residueField x.val) := by
    have := finite_residueField k x
    exact finrank_pos
  obtain ⟨hs, hr⟩ := weighted_support _ _ hw (differentExponent_finite_support k d.h d.separable)
    (Finset.univ.map j) he
  refine ⟨j, fun P ↦ ⟨(hj P).1, hr _ (Finset.mem_map_of_mem _ (Finset.mem_univ P))
    (by rw [(hj P).2.1]; decide), (hj P).2.2⟩, ?_⟩
  intro x hx
  apply (separableLocalLoss_spec k d.h d.separable x).2.mpr
  by_contra hn
  obtain ⟨P, _, hP⟩ := Finset.mem_map.mp (hs hn)
  exact hx ⟨P, hP⟩

end Ramification.Four
