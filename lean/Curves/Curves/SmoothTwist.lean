/-
Copyright (c) 2026 The Curves contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Ramification contributors
-/
module

public import Curves.SmoothModification
public import Curves.AdjustedSmooth
public import Curves.ConstantExtension

/-! # Regular points on a positive Frobenius twist are smooth -/

@[expose] public section
noncomputable section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry MonoidalCategory
open AlgebraicGeometry.Scheme.Modules

universe u

namespace Curves

open ConstantExtension Modification
attribute [local instance] ConstantExtension.over

variable (k K : Type u) [Field k] [Field K] [Algebra k K]
  (X : Scheme.{u}) [X.Over (Spec (.of k))]
  {p : ℕ} [Fact p.Prime] [CharP K p]
  (hj : ∀ a : k, ∃ b : K, algebraMap k K a = b ^ p)

include hj in
theorem adjust_chart {U : X.Opens} (hU : IsAffineOpen U) :
    AdjustsConstants (K := K) (((base k K X).baseRingToStructurePresheaf K).app
      (.op (projection k K X ⁻¹ᵁ U))).hom :=
  AdjustsConstants.pushout _ hj _ _ _
    (isPushout_baseRingToStructurePresheaf_app_of_flat (square k K X)
      hU.isCompact hU.isQuasiSeparated rfl)

include hj in
theorem adjust_stalk (x : base k K X) :
    AdjustsConstants (algebraMap K ((base k K X).presheaf.stalk x)) := by
  obtain ⟨U, hU, hx, _⟩ := exists_isAffineOpen_mem_and_subset
    (TopologicalSpace.Opens.mem_top (projection k K X x))
  let W := base k K X
  let V : W.Opens := projection k K X ⁻¹ᵁ U
  let y : V := ⟨x, hx⟩
  let _ : Algebra K Γ(W, V) := ((W.baseRingToStructurePresheaf K).app (.op V)).hom.toAlgebra
  have := Scheme.isScalarTower_base_section_stalk K W y
  have : IsAffineHom (projection k K X) :=
    MorphismProperty.of_isPullback (square k K X).flip inferInstance
  let _ := W.presheaf.algebra_section_stalk y
  have hV : IsAffineOpen V := hU.preimage (projection k K X)
  have := hV.isLocalization_stalk y
  change AdjustsConstants (algebraMap K (W.presheaf.stalk y))
  rw [IsScalarTower.algebraMap_eq K Γ(W, V) (W.presheaf.stalk y)]
  exact AdjustsConstants.localization (hV.primeIdealOf y).asIdeal.primeCompl
    (adjust_chart k K X hj hU)

variable [(base k K X).IsCurveOver K]

include hj in
theorem smoothAt_twist (x : base k K X)
    [IsRegularLocalRing ((base k K X).presheaf.stalk x)] :
    x ∈ (base k K X ↘ Spec (.of K)).smoothLocus := by
  have := essFiniteType_stalk K (base k K X) x
  exact (smoothAt_iff K (base k K X) x).mpr (adjust_stalk k K X hj x).formallySmooth

include hj in
theorem smooth_of_regular_twist [IsRegular (base k K X)] : Smooth (X ↘ Spec (.of k)) := by
  apply (smooth_iff_base k K X).mpr
  rw [← Scheme.Hom.smoothLocus_eq_top_iff]
  exact top_unique fun x _ ↦ smoothAt_twist k K X hj x

variable {V : Scheme.{u}} [V.Over (Spec (.of K))] [V.IsCurveOver K] [IsRegular V]
  (ν : V ⟶ base k K X) [ν.IsOver (Spec (.of K))] [IsFinite ν] [IsModification ν]

include hj in
theorem smooth_normalized_twist (hi : Function.Injective ν)
    (hs : ∀ x : closedPoints V, completedDelta ν K x.val ≠ 0 →
      Algebra.IsSeparable K (V.residueField x.val)) :
    Smooth (V ↘ Spec (.of K)) := by
  apply smooth_of_separable_support K ν hi hs
  intro x hx
  have := stalk_iso_of_delta_zero K ν hi x.val hx
  have : IsRegularLocalRing ((base k K X).presheaf.stalk (ν x.val)) :=
    .of_ringEquiv (asIso (ν.stalkMap x.val)).commRingCatIsoToRingEquiv.symm
  exact smoothAt_twist k K X hj _

end Curves
