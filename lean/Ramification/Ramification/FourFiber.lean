/-
Copyright (c) 2026 The Ramification contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Ramification contributors
-/
module

public import Ramification.FourCount
public import Curves.ModelFiber

/-! # The weighted tensor loss in each closed fiber -/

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
  (ν : V ⟶ W) [IsFinite ν] [IsModification ν] [ν.IsOver (Spec (.of k))]
  (hi : Function.Injective ν) (hw : StalkPowers ν 2)

open Curves.Cover Sharp

attribute [local instance] line_regular

variable (g : V ⟶ projectiveLine k) [IsFinite g]

def fiber (Q : closedPoints (projectiveLine k)) : Finset (closedPoints V) :=
  (show {w | onClosed g w = Q}.Finite from finite_closedFiber g Q).toFinset

omit [V.Over (Spec (.of k))] [V.IsCurveOver k] [IsRegular V] in
theorem mem_fiber (w : closedPoints V) (Q : closedPoints (projectiveLine k)) :
    w ∈ fiber g Q ↔ onClosed g w = Q := Set.Finite.mem_toFinset _

variable [IsDominant g] [g.IsOver (Spec (.of k))] (hs : Separable g)

def fiberLoss (Q : closedPoints (projectiveLine k)) (t : ℝ) : ℝ :=
  ∑ w ∈ fiber g Q, (finrank k (V.residueField w.val) : ℝ) *
    (tensorAt k g hs ν 2 hi (by decide) hw w).val t

open Classical in
def profile (U : Finset k) (Q : closedPoints (projectiveLine k)) (t : ℝ) : ℝ :=
  if Q = target (infty k) then unitLoss t
  else if ∃ b ∈ U, target (point b) = Q then 2 * unitLoss t else 0

variable {S T : Finset k}

open Classical in
theorem sep_fiber (j : ↥(poles S) ↪ closedPoints V)
    (hj : ∀ P, onClosed g (j P) = target P.val ∧ finrank k (V.residueField (j P).val) = 1 ∧
      separableLocalLoss k g hs (j P) = unitLoss)
    (hz : ∀ w ∉ Set.range j, separableLocalLoss k g hs w = 0)
    (P : Place k (RatFunc k)) (t : ℝ) :
    ∑ w ∈ fiber g (target P), (finrank k (V.residueField w.val) : ℝ) *
      separableLocalLoss k g hs w t = if P ∈ poles S then unitLoss t else 0 := by
  have he (w : closedPoints V) (hw' : w ∈ fiber g (target P)) (R : ↥(poles S)) (hr : j R = w) :
      R.val = P := modelPoint_injective (projectiveLine.functionFieldEquiv k)
    ((hj R).1.symm.trans (hr.symm ▸ (mem_fiber g w _).mp hw'))
  split_ifs with hp
  · let R : ↥(poles S) := ⟨P, hp⟩
    rw [Finset.sum_eq_single_of_mem (j R) ((mem_fiber g _ _).mpr (hj R).1)]
    · simp [(hj R).2.1, (hj R).2.2]
    · intro w hw' hn
      have ha : w ∉ Set.range j := by
        rintro ⟨A, ha⟩
        exact hn (ha.symm.trans (congrArg j (Subtype.ext (he w hw' A ha))))
      simp [hz w ha]
  · apply Finset.sum_eq_zero
    intro w hw'
    have ha : w ∉ Set.range j := by
      rintro ⟨A, ha⟩
      exact hp ((he w hw' A ha) ▸ A.property)
    simp [hz w ha]


variable {ν hi hw} [Algebra (RatFunc k) V.functionField]
  [IsScalarTower k (RatFunc k) V.functionField] [FiniteDimensional (RatFunc k) V.functionField]
  [Algebra.IsSeparable (RatFunc k) V.functionField]
  (h : Table ν hi hw S T) (hd : finrank (RatFunc k) V.functionField = 2)
  (hc : ∀ r : RatFunc k, algebraMap (RatFunc k) V.functionField r =
    g.functionFieldMap.hom (lineFunction r))

include h hd hc

omit [g.IsOver (Spec (.of k))] in
open Classical in
theorem normal_fiber (P : Place k (RatFunc k)) (t : ℝ) :
    ∑ w ∈ fiber g (target P), (finrank k (V.residueField w.val) : ℝ) *
      normalizationLocalLoss ν 2 k hi (by decide) hw w t =
      if P ∈ (S ∪ T).image point then
        (if P ∈ S.image point then 1 else 2 : ℝ) * unitLoss t else 0 := by
  have hf (w : closedPoints V) : w ∈ fiber g (target P) ↔ below k w = P :=
    (mem_fiber g w _).trans (model_fiber k (projectiveLine.functionFieldEquiv k) g hc w P)
  by_cases hp : P ∈ (S ∪ T).image point
  · rw [ite_eq_left hp]
    obtain ⟨b, hb, rfl⟩ := Finset.mem_image.mp hp
    have he : fiber g (target (point b)) =
        {w ∈ support (k := k) ν hi | below k w = point b} := by
      ext w
      rw [hf, Finset.mem_filter, and_iff_right_of_imp
        (fun e ↦ (marked_iff h w).mpr ⟨b, hb, e⟩)]
    have hb' : point b ∈ S.image point ↔ b ∈ S :=
      by simp [Finset.mem_image, (show Function.Injective (point (k := k)) from
        adicOfIrreducible_X_sub_C_injective).eq_iff]
    simp only [hb']
    rw [Finset.sum_congr rfl (g := fun _ ↦ unitLoss t) (by
      intro w hw'
      obtain ⟨hr, _, hl⟩ := (h.marked w b hb ((hf w).mp hw'))
      simp [hr, hl]), Finset.sum_const, he, marked_count h hd b hb]
    split_ifs <;> simp [nsmul_eq_mul]
  · rw [ite_eq_right hp]
    apply Finset.sum_eq_zero
    intro w hw'
    have he := h.other w (fun b hb e ↦ hp
      (Finset.mem_image.mpr ⟨b, hb, e.symm.trans ((hf w).mp hw')⟩))
    simp [(normalizationLocalLoss_spec ν 2 k hi (by decide) hw w).2.mpr he]



open Classical in
theorem fiber_eq (j : ↥(poles S) ↪ closedPoints V)
    (hj : ∀ P, onClosed g (j P) = target P.val ∧ finrank k (V.residueField (j P).val) = 1 ∧
      separableLocalLoss k g hs (j P) = unitLoss)
    (hz : ∀ w ∉ Set.range j, separableLocalLoss k g hs w = 0) :
    fiberLoss ν hi hw g hs = profile (S ∪ T) := by
  funext Q t
  obtain ⟨P, rfl⟩ := modelPoint_surjective k (projectiveLine.functionFieldEquiv k) Q
  change fiberLoss ν hi hw g hs (target P) t = profile _ (target P) t
  simp only [fiberLoss, (tensorAt k g hs ν 2 hi (by decide) hw _).property,
    factorLocalLoss, Pi.add_apply, mul_add, Finset.sum_add_distrib]
  rw [sep_fiber g hs j hj hz, normal_fiber g h hd hc]
  have hin : Function.Injective (target (k := k)) :=
    modelPoint_injective (projectiveLine.functionFieldEquiv k)
  simp only [profile, hin.eq_iff, poles, Finset.mem_insert]
  simp only [← Finset.mem_image]
  have hsub : S.image point ⊆ (S ∪ T).image point :=
    Finset.image_mono point Finset.subset_union_left
  by_cases hp : P = infty k
  · subst P
    have hn : infty k ∉ (S ∪ T).image point := by
      simp [Finset.mem_image, point_ne]
    simp [hn]
  by_cases hu : P ∈ (S ∪ T).image point
  · by_cases hs' : P ∈ S.image point <;> simp [hp, hu, hs']; ring
  · simp [hp, hu, mt (@hsub _) hu]


end Ramification.Four
