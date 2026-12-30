/-
Copyright (c) 2026 The Ramification contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Ramification contributors
-/
module

public import Ramification.NormalizationIso
public import Curves.NormalizationComparison

/-! # Transport of the normalization loss along a target isomorphism -/

@[expose] public section
noncomputable section

open CategoryTheory MonoidalCategory AlgebraicGeometry TauCeti.AlgebraicGeometry
open AlgebraicGeometry.Scheme.Modules Curves.Modification Module IsLocalRing

universe u

namespace Ramification.Curve

variable (k : Type u) [Field k] {V W : Scheme.{u}}
  [V.Over (Spec (.of k))] [V.IsCurveOver k] [IsRegular V]
  [W.Over (Spec (.of k))] [W.IsCurveOver k]
  (ν : V ⟶ W) [IsFinite ν] [IsModification ν] [ν.IsOver (Spec (.of k))]
  (q : ℕ) (hi : Function.Injective ν) (hq : 0 < q) (hp : StalkPowers ν q)

variable {T : Scheme.{u}} [T.Over (Spec (.of k))] [T.IsCurveOver k]
  (i : W ⟶ T) [IsIso i] [i.IsOver (Spec (.of k))]

omit [V.IsCurveOver k] [W.IsCurveOver k] [T.IsCurveOver k] [IsRegular V]
    [IsFinite ν] [IsModification ν] in
theorem completedBase_post (x : V) : completedBase (ν ≫ i) k x = completedBase ν k x := by
  rw [completedBase_eq_range, completedBase_eq_range, completedPull_comp]
  ext b
  constructor
  · rintro ⟨z, rfl⟩
    exact ⟨_, rfl⟩
  · rintro ⟨z, rfl⟩
    obtain ⟨a, rfl⟩ := (completedIso k i (ν x)).surjective z
    have he : (completedIso k i (ν x)).toAlgHom = completedPull k i (ν x) :=
      AdicCompletion.toAlgHom_congrₐ (AlgEquiv.ofBijective (stalkAlg k i (ν x))
        (asIso (i.stalkMap (ν x))).commRingCatIsoToRingEquiv.bijective)
        (map_maximalIdeal_of_surjective (i.stalkMap (ν x)).hom
          (asIso (i.stalkMap (ν x))).commRingCatIsoToRingEquiv.surjective)
    exact ⟨a, congrArg (completedPull k ν x) (DFunLike.congr_fun he.symm a)⟩

omit [V.Over (Spec (.of k))] [W.Over (Spec (.of k))] [T.Over (Spec (.of k))]
    [V.IsCurveOver k] [W.IsCurveOver k] [T.IsCurveOver k] [IsRegular V]
    [IsFinite ν] [IsModification ν] [ν.IsOver (Spec (.of k))] [i.IsOver (Spec (.of k))] in
include hp in
theorem powers_post : StalkPowers (ν ≫ i) q := by
  intro x b
  obtain ⟨a, ha⟩ := hp x b
  obtain ⟨z, rfl⟩ := (ConcreteCategory.bijective_of_isIso (i.stalkMap (ν x.val))).2 a
  exact ⟨z, (ConcreteCategory.congr_hom (Scheme.Hom.stalkMap_comp ν i x.val) z).trans ha⟩

variable [IsModification (ν ≫ i)] (hj : Function.Injective (ν ≫ i))
  (hw : StalkPowers (ν ≫ i) q)

theorem normalizationLocalLoss_post (x : closedPoints V) :
    normalizationLocalLoss ν q k hi hq hp x = normalizationLocalLoss (ν ≫ i) q k hj hq hw x := by
  have := Curves.closedPoint_dvr k x
  have : Module.Finite k (ResidueField (V.presheaf.stalk x.val)) :=
    Curves.finite_residueField k x
  have := (completed_spec ν k x.val (fun _ h ↦ hi h)).1
  have := (completed_spec (ν ≫ i) k x.val (fun _ h ↦ hj h)).1
  have := Module.Finite.equiv (residueEquiv k (V.presheaf.stalk x.val)).toLinearEquiv
  exact Normalization.loss_iso (AlgEquiv.refl : completedStalk x.val ≃ₐ[k] completedStalk x.val)
    (by rw [completedBase_post]; ext b; simp) hq (completed_powers ν q k hi hp x)
    (completed_powers (ν ≫ i) q k hj hw x)

theorem normalizationLoss_post :
    normalizationLoss ν q k hi hq hp = normalizationLoss (ν ≫ i) q k hj hq hw := by
  funext t
  exact finsum_congr fun x ↦ congrArg ((finrank k (V.residueField x.val) : ℝ) * ·)
    (congrFun (normalizationLocalLoss_post k ν q hi hq hp i hj hw x) t)

section Models

variable {Z : Scheme.{u}} [Z.Over (Spec (.of k))] [Z.IsCurveOver k] [IsRegular Z]
  (μ : Z ⟶ W) [IsFinite μ] [IsModification μ] [μ.IsOver (Spec (.of k))]
  (hm : Function.Injective μ) (hu : StalkPowers μ q)

theorem normalizationLoss_models :
    normalizationLoss ν q k hi hq hp = normalizationLoss μ q k hm hq hu := by
  obtain ⟨a, ha⟩ := normalization_iso ν k
  obtain ⟨b, hb⟩ := normalization_iso μ k
  let c := a ≪≫ b.symm
  have hc : c.hom ≫ μ = ν := by
    rw [← hb, show c.hom = a.hom ≫ b.inv from rfl, Category.assoc, b.inv_hom_id_assoc, ha]
  have : c.hom.IsOver (Spec (.of k)) := by
    refine ⟨?_⟩
    rw [← comp_over μ (Spec (.of k)), ← Category.assoc, hc, comp_over]
  exact normalizationLoss_iso k c ν μ q hi hm hq hp hu hc

end Models

end Ramification.Curve
