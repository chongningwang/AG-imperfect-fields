/-
Copyright (c) 2026 The Ramification contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Ramification contributors
-/
module

public import Ramification.FourSplit
public import Curves.SquareResidue

/-! # Recognizing a delta-one branch before completion -/

@[expose] public section
noncomputable section

open TauCeti TauCeti.Place IntermediateField

universe u

namespace Ramification.Four

variable {k : Type u} [Field k]

open Curves Module IsLocalRing PowerSeries

variable {B : Type u} [CommRing B] [Algebra k B] [IsDomain B] [IsDiscreteValuationRing B]
  {A : Subalgebra k B} {u : B} (hu : Irreducible u)

theorem constant_proper (k : Type u) [Field k] [Algebra k B] :
    ¬ ∀ b : B, b ∈ constantMod k (maximalIdeal B ^ 2) := by
  intro h
  obtain ⟨t, ht⟩ := IsDiscreteValuationRing.exists_irreducible B
  have hn : maximalIdeal B ≠ ⊥ := by
    rw [ht.maximalIdeal_eq, ne_eq, Ideal.span_singleton_eq_bot]
    exact ht.ne_zero
  have hl := Ideal.pow_right_strictAnti _ hn (maximalIdeal.isMaximal B).ne_top
    (by decide : 1 < 2)
  simp only [pow_one] at hl
  exact hl.ne (constantMod_maximal k _ hl.le h).symm

variable [CharP k 2] [FiniteDimensional k (B ⧸ A.toSubmodule)]
  [FiniteDimensional k (ResidueField B)] (hr : finrank k (ResidueField B) = 1)

include hu hr in
theorem cusp_bound [IsAdicComplete (maximalIdeal B) B] (hp : u ^ 2 ∈ A) (hs : u ^ 3 ∈ A) :
    finrank k (B ⧸ A.toSubmodule) ≤ 1 := by
  obtain ⟨v, hv⟩ := Normalization.exists_parameter k (show u ^ 2 ∈ maximalIdeal B from
    Ideal.pow_mem_of_mem _ hu.not_isUnit _ (by decide))
  let _ := v.toRingHom.toAlgebra
  have : IsScalarTower k k⟦X⟧ B := .of_algebraMap_eq fun c ↦ (v.commutes c).symm
  have ht : algebraMap k⟦X⟧ B X = u ^ 2 ^ 1 := hv
  have := Cusp.finite_algebra k hu ht hr (dvd_pow_self 2 (by decide)) (by decide)
  have hd := Cusp.parameter_delta hu hr (by decide) ht
  have hl : (Cusp.algebra k u 2 (2 ^ 1)).toSubmodule ≤ A.toSubmodule := by
    intro b hb
    change b ∈ Algebra.adjoin k⟦X⟧ {u ^ 2, u ^ 3} at hb
    change b ∈ A
    induction hb using Algebra.adjoin_induction with
    | mem a ha =>
      rcases ha with rfl | h
      · exact hp
      · exact Set.singleton_subset_iff.mpr hs h
    | algebraMap a => exact Normalization.parameter_mem A hu (by decide) hp v hv a
    | add _ _ _ _ ha hb => exact A.add_mem ha hb
    | mul _ _ _ _ ha hb => exact A.mul_mem ha hb
  have h := LinearMap.finrank_le_finrank_of_surjective (Submodule.factor_surjective hl)
  omega

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry Curves.Modification

variable {V W : Scheme.{u}} [V.Over (Spec (.of k))] [V.IsCurveOver k] [IsRegular V]
  [W.Over (Spec (.of k))] [W.IsCurveOver k]
  (ν : V ⟶ W) [IsFinite ν] [IsModification ν] [ν.IsOver (Spec (.of k))]
  (hi : Function.Injective ν)

omit [CharP k 2] [IsRegular V] in
include hi in
theorem surjective_of_zero (x : V) (h : completedDelta ν k x = 0) :
    Function.Surjective (stalkAlg k ν x) := by
  rw [(completed_spec ν k x (fun _ h ↦ hi h)).2] at h
  let _ := (ν.stalkMap x).hom.toAlgebra
  have := stalkTower ν k x
  have := finite_localQuotient ν k x (fun _ h ↦ hi h)
  intro b
  let U := (1 : Submodule (W.presheaf.stalk (ν x)) (V.presheaf.stalk x))
  obtain ⟨a, ha, he⟩ := Module.finrank_eq_zero_iff.mp h (U.mkQ b)
  exact Submodule.mem_one.mp ((Submodule.Quotient.mk_eq_zero U).mp
    ((smul_eq_zero.mp he).resolve_left ha))

include hi in
theorem cusp_delta (w : closedPoints V) (hw : finrank k (V.residueField w.val) = 1)
    {t : V.presheaf.stalk w.val} (ht : Irreducible t)
    (hp : t ^ 2 ∈ (stalkAlg k ν w.val).range) (hs : t ^ 3 ∈ (stalkAlg k ν w.val).range)
    (hn : ¬ Function.Surjective (stalkAlg k ν w.val)) : completedDelta ν k w.val = 1 := by
  have := closedPoint_dvr k w
  have := (completed_spec ν k w.val (fun _ h ↦ hi h)).1
  have hr' := completed_residue k w hw
  have := Module.finite_of_finrank_pos (hr'.symm ▸ one_pos : 0 < finrank k
    (ResidueField (completedStalk w.val)))
  exact le_antisymm (cusp_bound (completed_uniformizer ht) hr' (completed_power k ν _ hp)
    (completed_power k ν _ hs)) (Nat.pos_of_ne_zero fun h ↦ hn (surjective_of_zero ν hi _ h))

open Ramification.Curve

theorem cusp_loss (hw : StalkPowers ν 2) (w : closedPoints V)
    (hr : finrank k (V.residueField w.val) = 1)
    {t : V.presheaf.stalk w.val} (ht : Irreducible t)
    (hp : t ^ 2 ∈ (stalkAlg k ν w.val).range) (hs : t ^ 3 ∈ (stalkAlg k ν w.val).range)
    (hn : ¬ Function.Surjective (stalkAlg k ν w.val)) :
    completedDelta ν k w.val = 1 ∧ normalizationLocalLoss ν 2 k hi (by decide) hw w = unitLoss := by
  have hd := cusp_delta ν hi w hr ht hp hs hn
  refine ⟨hd, unitLoss_eq ?_⟩
  have he := Sharp.cusp_local ν hi (p := 2) (e := 1) (by decide) hw w hr
    (by rw [hd]; decide) ht hp hs
  intro t'
  change normalizationLocalLoss ν 2 k hi (by decide) hw w = _ at he
  rw [he]
  simpa using Cusp.cusp_factor k (e := 1) (by decide) 2 t'

end Ramification.Four
