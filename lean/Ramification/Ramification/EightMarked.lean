/-
Copyright (c) 2026 The Ramification contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Ramification contributors
-/
module

public import Ramification.EightRoots

/-! # Local colengths over the roots of Q -/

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
  (him : PowerImage V.functionField E 2 (stalkAlg k ν w.val).range)

omit [IsRegular V] [FiniteDimensional (RatFunc k) V.functionField] [CharP E 2] [CharP k 2] in
include hy in
theorem local_eq {t : V.presheaf.stalk w.val}
    (ht : algebraMap _ V.functionField t = algebraMap (RatFunc k) V.functionField RatFunc.X) :
    y ^ 2 = algebraMap V.functionField E (algebraMap _ V.functionField
      (algebraMap k _ a + t * Q (algebraMap k _ b) t ^ 2)) := by
  rw [hy]
  simp only [rad, Q, map_add, map_sub, map_one, map_mul, map_pow, ht,
    ← RatFunc.algebraMap_eq_C, ← IsScalarTower.algebraMap_apply]

include hi hd hy hg him in
theorem marked (ha : ∀ d : k, d ^ 2 + a ≠ 0) (hb : b ≠ 0) (hb' : b ≠ 1)
    {c : k} (hw : below k w = point c) {e d : ℕ} (he : 0 < e) (hd' : 2 * d = 2 ^ e)
    (hc : ((c = 0 ∨ c = 1) ∧ d = 1) ∨ (c = b ∧ d = 2)) :
    finrank k (V.residueField w.val) = 1 ∧ completedDelta ν k w.val = d := by
  have := closedPoint_dvr k w
  let B := V.presheaf.stalk w.val
  have := charP_of_injective_algebraMap (algebraMap k B).injective 2
  have hr := rational w hd (by rw [hw]; exact degree_adicOfIrreducible_X_sub_C c)
  have hr' : finrank k (ResidueField B) = 1 := hr
  have ho := at_point (pointPlace k w) hw
  rw [index_one w hd, Nat.cast_one] at ho
  obtain ⟨u, hu, hir⟩ := point_parameter w ho
  let t := u + algebraMap k B c
  have ht : algebraMap B V.functionField t = algebraMap (RatFunc k) V.functionField RatFunc.X := by
    rw [show t = _ from rfl, map_add, hu, map_sub, ← RatFunc.algebraMap_eq_C,
      ← IsScalarTower.algebraMap_apply, ← IsScalarTower.algebraMap_apply, sub_add_cancel]
  have hu' : t - algebraMap k B c = u := add_sub_cancel_right _ _
  obtain ⟨v, hv, hq⟩ := roots hb hb' (t := t) (c := c) (hu' ▸ hir.not_isUnit) hc
  rw [hu'] at hq
  let r := algebraMap k B a + t * Q (algebraMap k B b) t ^ 2
  have heq : r = algebraMap k B a + algebraMap k B c * Q (algebraMap k B b) t ^ 2 +
      v ^ 2 * u ^ (2 ^ e + 1) := by
    unfold r
    rw [hq, mul_pow, ← pow_mul, mul_comm d 2, hd', pow_succ u]
    unfold t; ring
  have hn : ∀ z : ResidueField B, z ^ 2 + residue B r ≠ 0 := by
    apply residue_nonsquare hr' ha
    unfold r
    rw [add_sub_cancel_left, hq]
    have hd0 : 0 < d := by rcases hc with h | h <;> omega
    exact Ideal.mul_mem_left _ _ (Ideal.pow_mem_of_mem _
      (Ideal.mul_mem_right _ _ (Ideal.pow_mem_of_mem _ hir.not_isUnit _ hd0)) _ (by decide))
  have hloc := local_eq w hy ht
  let A := (stalkAlg k ν w.val).range
  have hrA : r ∈ A := him.mem hloc.symm
  have := stalk_local k ν w.val
  have hdiv : DivisionClosed A := divisionClosed_range _
  have hm : u ^ (2 ^ e + 1) ∈ A := by
    apply hdiv (hv.pow 2) (him.pow_mem v)
    rw [heq] at hrA
    rw [← add_sub_cancel_left (algebraMap k B a + algebraMap k B c * Q (algebraMap k B b) t ^ 2)
      (v ^ 2 * u ^ (2 ^ e + 1))]
    exact A.sub_mem hrA (A.add_mem (A.algebraMap_mem a)
      (A.mul_mem (A.algebraMap_mem c) (him.pow_mem (Q (algebraMap k B b) t))))
  refine ⟨hr, Nat.eq_of_mul_eq_mul_left (by decide : 0 < 2) (Eq.trans ?_ hd'.symm)⟩
  apply marked_delta ν w hi hr hir he (him.pow_mem u) hm
  intro C hs hs'
  apply square_le him (c := r) hloc hg hn hs
  rw [heq]
  exact C.add_mem (C.add_mem (C.algebraMap_mem _) (C.mul_mem (C.algebraMap_mem _) (hs _)))
    (C.mul_mem (hs _) hs')

include hi hd hy him
omit [CharP E 2] [CharP k 2] in
theorem infinity (hw : below k w = infty k) : completedDelta ν k w.val = 0 := by
  have hr := rational w hd (by rw [hw, degree_infty])
  let x := (RatFunc.X : RatFunc k)
  let r := Q (RatFunc.C b) x
  have hx : x ≠ 0 := RatFunc.X_ne_zero
  have hr' : r ≠ 0 := q_ne b
  have ho : (pointPlace k w).ord (algebraMap (RatFunc k) V.functionField x⁻¹) = 1 := by
    rw [ord_algebraMap_restrict k, index_one w hd,
      show restrict k (RatFunc k) (pointPlace k w) = _ from hw, ord_inv, ord_infty, neg_neg]
    simp [x]
  obtain ⟨u, hu, hir⟩ := point_parameter w ho
  have hs : (x * r)⁻¹ ∈ (below k w).integers := by
    rw [hw, mem_integers_iff_ord_nonneg, ord_inv, ord_infty, neg_neg,
      RatFunc.intDegree_mul hx hr', RatFunc.intDegree_X, q_degree]
    decide
  obtain ⟨v, hv⟩ := point_regular w ((mem_integers_restrict_iff k _ (pointPlace k w) _).mp hs)
  let A := (stalkAlg k ν w.val).range
  have hm : u + algebraMap k _ a * v ^ 2 ∈ A := by
    apply him.mem (ξ := y * algebraMap V.functionField E (algebraMap _ V.functionField (x*r)⁻¹))
    rw [mul_pow, hy, ← map_pow, ← map_pow, ← map_mul, ← map_mul, map_add, hu, map_mul, map_pow,
      hv, ← IsScalarTower.algebraMap_apply, IsScalarTower.algebraMap_apply k (RatFunc k)
        V.functionField, RatFunc.algebraMap_eq_C, ← map_pow, ← map_mul, ← map_add]
    congr 2
    change x⁻¹ + RatFunc.C a * ((x * r)⁻¹) ^ 2 = (RatFunc.C a + x * r ^ 2) * ((x*r)⁻¹)^2
    field_simp
    ring
  exact delta_of_parameter ν hi w hr hir (by
    change u ∈ A
    simpa only [add_sub_cancel_right] using
      A.sub_mem hm (A.mul_mem (A.algebraMap_mem a) (him.pow_mem v)))

omit hd [CharP E 2] [CharP k 2] in
theorem ordinary (h₁ : below k w ≠ infty k) (h₂ : below k w ≠ point 0)
    (h₃ : below k w ≠ point 1) (h₄ : below k w ≠ point b)
    (hs : Function.Surjective (algebraMap (RatFunc k) V.functionField)) :
    completedDelta ν k w.val = 0 := by
  have := closedPoint_dvr k w
  have := stalk_local k ν w.val
  let A := (stalkAlg k ν w.val).range
  have ha : DivisionClosed A := divisionClosed_range _
  obtain ⟨t, ht⟩ := local_coordinate w h₁
  have hu : IsUnit (Q (algebraMap k _ b) t) :=
    ((show IsUnit t by simpa using local_unit w ht h₁ h₂).mul
      (by simpa using local_unit w ht h₁ h₃)).mul ((local_unit w ht h₁ h₄).pow 2)
  have hm : t ∈ A := by
    apply ha (hu.pow 2) (him.pow_mem _)
    rw [mul_comm]
    simpa using A.sub_mem (him.mem (local_eq w hy ht).symm) (A.algebraMap_mem a)
  apply completedDelta_of_surjective k ν hi w.val
  intro x
  obtain ⟨r, hr⟩ := hs (algebraMap _ V.functionField x)
  exact contains_rational ha RatFunc.transcendental_X RatFunc.adjoin_X hm ht x r hr.symm

end Ramification.Five
