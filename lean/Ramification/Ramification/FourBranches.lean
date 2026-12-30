/-
Copyright (c) 2026 The Ramification contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Ramification contributors
-/
module

public import Ramification.FourLocal

/-! # Branch classification on the intermediate double cover -/

@[expose] public section
noncomputable section

open TauCeti TauCeti.Place IntermediateField

universe u

namespace Ramification.Four

variable {k : Type u} [Field k]

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry Curves Module IsLocalRing

variable {V : Scheme.{u}} [V.Over (Spec (.of k))] [V.IsCurveOver k] [IsRegular V]
  [Algebra (RatFunc k) V.functionField] [IsScalarTower k (RatFunc k) V.functionField]
  [FiniteDimensional (RatFunc k) V.functionField] (w : closedPoints V)

variable [CharP k 2] {S T : Finset k} {a b : k}
  {z : V.functionField} (hz : z ^ 2 - z = algebraMap (RatFunc k) V.functionField (rhs S))
  (hg : adjoin (RatFunc k) {z} = ⊤) (hd : finrank (RatFunc k) V.functionField = 2)
  {E : Type u} [Field E] [Algebra V.functionField E] [CharP E 2]
  {y : E} (hy : y ^ 2 = algebraMap V.functionField E
    (algebraMap (RatFunc k) V.functionField (radicand a T)))
  (hgen : adjoin V.functionField {y} = ⊤)
  {A : Subalgebra k (V.presheaf.stalk w.val)} (ha : DivisionClosed A)
  (hi : PowerImage V.functionField E 2 A)
  (hc : ∀ d : k, d ^ 2 + (a + b * evalProduct T b ^ 2) ≠ 0)

def CuspData {B : Type u} [CommRing B] [Algebra k B] (A : Subalgebra k B) : Prop :=
  (¬ ∀ x, x ∈ A) ∧ ∃ u : B, Irreducible u ∧ u ^ 3 ∈ A

include hz hg hy ha hi

omit [CharP E 2] in
theorem ordinary (hn : below k w ≠ infty k) (hs : ∀ b ∈ S, below k w ≠ point b)
    (ht : ∀ b ∈ T, below k w ≠ point b) : ∀ x, x ∈ A := by
  have := closedPoint_dvr k w
  have := charP_of_injective_algebraMap (algebraMap k V.functionField).injective 2
  obtain ⟨t, he⟩ := local_coordinate w hn
  exact finite_chart he hz hg ha (fun b hb ↦ local_unit w he hn (hs b hb))
    (recover_t ha hi.pow_mem (fun b hb ↦ local_unit w he hn (ht b hb))
      (local_product he hy hi)) hi.pow_mem

omit ha [CharP k 2] in
include hd in
theorem infinity_branch (hn : below k w = infty k) :
    finrank k (V.residueField w.val) = 1 ∧
    ∃ u : V.presheaf.stalk w.val, Irreducible u ∧ u ∈ A := by
  classical
  have hp : below k w ∈ poles S := by rw [hn]; exact Finset.mem_insert_self _ _
  obtain ⟨u, hu, hir⟩ := point_parameter w (infinity_parameter hz hg _ hn a T)
  obtain ⟨x, hx⟩ := infinity_square hz hy
  exact ⟨(pointPlace_degree k w).symm.trans (pole_degree hz hg _ hd hp), u, hir,
    hi.mem (ξ := x) (by rw [hu, hx])⟩

include hgen hc

theorem split_branch (hb : below k w = point b) (hs : b ∉ S) (ht : b ∈ T)
    (hv : ∃ c : k, c ^ 2 - c = value S b) :
    finrank k (V.residueField w.val) = 1 ∧ (pointPlace k w).ramificationIdx (RatFunc k) = 1 ∧
      CuspData A := by
  have := closedPoint_dvr k w
  have := charP_of_injective_algebraMap (algebraMap k V.functionField).injective 2
  have := charP_of_injective_algebraMap (algebraMap k (V.presheaf.stalk w.val)).injective 2
  obtain ⟨t, he⟩ := local_coordinate w (hb ▸ point_ne b)
  have hn := local_nonunit w he hb
  obtain ⟨hir, hr⟩ := split_parameter he hs hn hz hg hv
  refine ⟨hr, ?_, missing_split he hy hi hgen hr hc ht hn, _, hir,
    recover_cube ha hi.pow_mem ht hn (local_product he hy hi)⟩
  have ho := local_order w he hb
  rw [order_parameter w hir] at ho
  exact_mod_cast ho.symm

include hd in
theorem ramified_branch (hb : below k w = point b) (hs : b ∈ S) (ht : b ∉ T) :
    finrank k (V.residueField w.val) = 1 ∧ (pointPlace k w).ramificationIdx (RatFunc k) = 2 ∧
      CuspData A := by
  classical
  have := closedPoint_dvr k w
  have := charP_of_injective_algebraMap (algebraMap k (V.presheaf.stalk w.val)).injective 2
  have hp : below k w ∈ poles S := by
    rw [hb]; exact Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ hs)
  have hr := (pointPlace_degree k w).symm.trans (pole_degree hz hg _ hd hp)
  obtain ⟨ho, hidx⟩ := pole_orders hz hg _ hp
  have hn := hb.trans_ne (point_ne b)
  obtain ⟨t, he⟩ := local_coordinate w hn
  have hm := recover_t ha hi.pow_mem (T := T) (fun c h ↦ local_unit w he hn
    (fun h' ↦ ht ((adicOfIrreducible_X_sub_C_injective (h'.symm.trans hb)) ▸ h)))
    (local_product he hy hi)
  have h2 : (pointPlace k w).ord z⁻¹ = 1 := by rw [ord_inv, ho]; decide
  obtain ⟨u, hu, hir⟩ := point_parameter w h2
  refine ⟨hr, hidx, missing_parameter he hy hi hgen hr hc ?_, u, hir,
    pole_cube hz ha hi.pow_mem he hm hu hir.not_isUnit ?_ ?_⟩
  · apply point_power (k := k) w
    rw [local_order w he hb, hidx]
  · intro h
    rw [h, ord_zero] at ho
    contradiction
  · rw [hz]
    intro h
    have hrhs := (algebraMap (RatFunc k) V.functionField).injective (h.trans (map_zero _).symm)
    have hdeg := rhs_degree S
    simp [hrhs] at hdeg

end Ramification.Four

namespace Ramification.Four

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry Curves Module Modification

variable {k : Type u} [Field k]

theorem delta_of_parameter {V W : Scheme.{u}} [V.Over (Spec (.of k))] [V.IsCurveOver k]
    [IsRegular V] [W.Over (Spec (.of k))] [W.IsCurveOver k] (ν : V ⟶ W)
    [IsFinite ν] [IsModification ν] [ν.IsOver (Spec (.of k))]
    (hi : Function.Injective ν) (w : closedPoints V) (hr : finrank k (V.residueField w.val) = 1)
    {t : V.presheaf.stalk w.val} (ht : Irreducible t) (hm : t ∈ (stalkAlg k ν w.val).range) :
    completedDelta ν k w.val = 0 := by
  have := closedPoint_dvr k w
  have := (completed_spec ν k w.val (fun _ h ↦ hi h)).1
  obtain ⟨b, rfl⟩ := hm
  have h := all_of_uniformizer (completed_residue k w hr) (completed_uniformizer ht)
    (of_mem_completedBase ν k w.val b)
  have he : (completedBase ν k w.val).toSubmodule = ⊤ := top_unique (fun x _ ↦ h x)
  rw [completedDelta, he]
  exact Module.finrank_zero_of_subsingleton

end Ramification.Four
