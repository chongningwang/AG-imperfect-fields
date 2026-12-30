/-
Copyright (c) 2026 The Surfaces contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Surfaces contributors
-/
module

public import Surfaces.Geonormal.NonnormalCases
import Surfaces.Eff.FiniteWitness
import TauCeti.RingTheory.CohenMacaulay.Flat
public import TauCeti.AlgebraicGeometry.Scheme.CohenMacaulay
import TauCeti.AlgebraicGeometry.Morphisms.CodimensionOne.Normal
import TauCeti.RingTheory.SerreCondition.Normal

/-! # Detecting nonnormality in codimension one after finite base change -/

public section
noncomputable section

open CategoryTheory Limits AlgebraicGeometry TauCeti.AlgebraicGeometry Surfaces.Red Surfaces.Eff

namespace Surfaces.Geonormal

universe u
variable {X Y : Scheme.{u}}

/-- A finite flat algebra over a Cohen–Macaulay ring has Artinian fibres. -/
theorem finite_flat_cm {A B : Type u} [CommRing A] [CommRing B] [Algebra A B]
    [Module.Finite A B] [Module.Flat A B] [TauCeti.Ring.IsCohenMacaulay A]
    [IsNoetherianRing B] : TauCeti.Ring.IsCohenMacaulay B := by
  apply TauCeti.Ring.IsCohenMacaulay.of_flat (R := A)
  intro p prime
  have := IsArtinianRing.of_finite p.ResidueField (p.Fiber B)
  exact TauCeti.Ring.IsCohenMacaulay.of_krullDimLE_zero

open TauCeti in
/-- Serre's criterion on a finite flat cover. On each affine preimage,
only integral closedness at points of codimension one needs checking. -/
theorem normal_of_finite_flat [X.IsCohenMacaulay] [IsIntegral Y] [IsLocallyNoetherian Y]
    (f : Y ⟶ X) [IsFinite f] [Flat f]
    (good : ∀ y : CodimensionOnePoint Y, IsIntegrallyClosed (Y.presheaf.stalk (y : Y))) :
    IsNormalScheme Y := by
  refine isNormalScheme_iff_forall_exists_affineOpens.mpr fun y ↦ ?_
  obtain ⟨_, ⟨U, hu, rfl⟩, mem, -⟩ := X.isBasis_affineOpens.exists_subset_of_mem_open
    (Set.mem_univ (f y)) isOpen_univ
  let V := f ⁻¹ᵁ U
  have hv := hu.preimage f
  refine ⟨⟨V, hv⟩, mem, ?_⟩
  let B := Γ(Y, V)
  have : Nonempty V := ⟨⟨y, mem⟩⟩
  have : IsNoetherianRing B := IsLocallyNoetherian.component_noetherian ⟨V, hv⟩
  let _ := (f.app U).hom.toAlgebra
  have : Module.Finite Γ(X, U) B := f.finite_app U hu
  have flat := f.flat_appLE hu hv le_rfl
  rw [Scheme.Hom.appLE_eq_app] at flat
  have : Module.Flat Γ(X, U) B := RingHom.flat_algebraMap_iff.mp flat
  have := hu.isCohenMacaulay
  have cm : TauCeti.Ring.IsCohenMacaulay B := finite_flat_cm (A := Γ(X, U))
  apply (isNormalScheme_Spec_iff_forall_localization B).mpr
  apply forall_isDomain_and_isIntegrallyClosed_iff_satisfiesSerreR_one_and_satisfiesSerreS_two.mpr
  refine ⟨Ring.satisfiesSerreR_iff.mpr ?_,
    TauCeti.Ring.isCohenMacaulay_iff_forall_satisfiesSerreS.mp cm 2⟩
  intro p prime hp
  have dim : ringKrullDim (Localization.AtPrime p) ≤ 1 := by
    rw [IsLocalization.AtPrime.ringKrullDim_eq_height p]
    exact_mod_cast hp
  rcases hp.lt_or_eq with lt | eq
  · have : Ring.KrullDimLE 0 (Localization.AtPrime p) := by
      apply Ring.krullDimLE_iff.mpr
      rw [IsLocalization.AtPrime.ringKrullDim_eq_height p]
      exact_mod_cast (show p.height ≤ 0 from Order.le_of_lt_succ lt)
    have field := Ring.KrullDimLE.isField_of_isReduced (R := Localization.AtPrime p)
    have := field.isPrincipalIdealRing
    infer_instance
  let z : Spec B := ⟨p, prime⟩
  have cod : Order.coheight (hv.fromSpec z) = 1 := by
    rw [coheight_eq_of_isOpenImmersion, ← idealHeight_eq_coheight]
    exact eq
  have := good ⟨_, cod⟩
  let e := (asIso (hv.fromSpec.stalkMap z)).commRingCatIsoToRingEquiv.trans
    (Spec.stalkIso B z).commRingCatIsoToRingEquiv
  have : IsIntegrallyClosed (Localization.AtPrime p) := .of_equiv e
  have := IsDiscreteValuationRing.of_ringKrullDim_eq_one (R := Localization.AtPrime p)
    (by rw [IsLocalization.AtPrime.ringKrullDim_eq_height p, eq]; rfl)
  infer_instance

variable {k : Type u} [Field k] [X.Over (Spec (.of k))] {p : ℕ}
  {h : RegularSurface k X} {ω : InvertibleSheaf X}

/-- No neighbourhood of the generic point of this curve is geometrically normal. -/
def DefectAt (k : Type u) [Field k] {X : Scheme.{u}} [X.Over (Spec (.of k))]
    (i : CodimensionOnePoint X) : Prop :=
  ∀ U : X.Opens, (i : X) ∈ U → ¬ geometrically IsNormalScheme (U.ι ≫ X ↘ Spec (.of k))

theorem Nonnormal.exists_defect [CharP k p] (hp : 1 < p) (nn : Nonnormal h ω) :
    ∃ i : CodimensionOnePoint X, DefectAt k i := by
  have : Fact p.Prime := ⟨CharP.char_is_prime_of_two_le k p hp⟩
  obtain ⟨K, field, alg, w⟩ := exists_witness hp h nn.bad
  have := w.finite
  have := h.integral
  have := h.proper
  have := h.regularScheme
  have := isNoetherian_of_finiteType (X ↘ Spec (.of k))
  have := nn.integral.geometrically_isIntegral _ _ _ (Extend.square k K X)
  have : IsFinite (Spec.algebraMap k K) :=
    (IsFinite.SpecMap_iff _).mpr (RingHom.finite_algebraMap.mpr inferInstance)
  let f := Extend.fst k K X
  have : IsFinite f := MorphismProperty.of_isPullback (Extend.square k K X).flip inferInstance
  have := isNoetherian_of_finiteType f
  by_contra no
  apply w.reduced (h.integral_iff_reduced.mp nn.integral)
  apply normal_of_finite_flat f
  intro y
  have cod : Order.coheight (f y) = 1 := (f.coheight_apply_eq_coheight _).trans y.property
  have ex : ¬ DefectAt k (⟨_, cod⟩ : CodimensionOnePoint X) := fun d ↦ no ⟨_, d⟩
  unfold DefectAt at ex
  push Not at ex
  obtain ⟨U, mem, hn⟩ := ex
  let V := f ⁻¹ᵁ U
  have n : IsNormalScheme V :=
    hn _ _ _ ((isPullback_morphismRestrict f U).paste_vert (Extend.square k K X))
  exact ((V.ι.isDomain_and_isIntegrallyClosed_stalk_iff_of_isOpenImmersion ⟨y, mem⟩).mpr
    (isNormalScheme_iff_forall_stalk.mp n _)).2

end Surfaces.Geonormal
