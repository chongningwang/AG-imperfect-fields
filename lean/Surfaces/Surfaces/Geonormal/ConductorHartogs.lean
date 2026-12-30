/-
Copyright (c) 2026 The Surfaces contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Surfaces contributors
-/
module

public import Surfaces.Geonormal.ConductorAdjunction
import Surfaces.Red.Models.Contractions.Modification
import all Surfaces.Geonormal.CompositeConductor
import all Surfaces.Geonormal.ConductorAdjunction
import TauCeti.RingTheory.Conductor
import TauCeti.RingTheory.LocalRing.ResidueField.Fiber
import TauCeti.RingTheory.CohenMacaulay.Flat
import TauCeti.RingTheory.SerreCondition.Normal
import TauCeti.AlgebraicGeometry.Morphisms.Proper
import TauCeti.AlgebraicGeometry.Scheme.Regular

/-! # Extension from codimension one on the nonnormal base change -/

public section
noncomputable section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry
open scoped nonZeroDivisors

namespace Surfaces.Geonormal.Conductor

universe u
variable {X Y : Scheme.{u}}

/-- The fibres can be integral over a field without being finite over it. -/
theorem integral_flat_cm {A B : Type u} [CommRing A] [CommRing B] [Algebra A B]
    [Algebra.IsIntegral A B] [Module.Flat A B] [TauCeti.Ring.IsCohenMacaulay A]
    [IsNoetherianRing B] : TauCeti.Ring.IsCohenMacaulay B := by
  apply TauCeti.Ring.IsCohenMacaulay.of_flat (R := A)
  intro p prime
  have : Ring.KrullDimLE 0 (p.Fiber B) := by
    apply Ring.krullDimLE_zero_iff.mpr
    intro q hq
    apply Ideal.isMaximal_of_isIntegral_of_isMaximal_under (R := p.ResidueField)
    exact Ring.krullDimLE_zero_iff.mp inferInstance _ inferInstance
  exact TauCeti.Ring.IsCohenMacaulay.of_krullDimLE_zero

theorem cm_of_integral_flat [X.IsCohenMacaulay] [IsLocallyNoetherian Y]
    (f : Y ⟶ X) [IsIntegralHom f] [Flat f] : Y.IsCohenMacaulay := by
  constructor
  intro y
  obtain ⟨_, ⟨U, hu, rfl⟩, mem, -⟩ := X.isBasis_affineOpens.exists_subset_of_mem_open
    (Set.mem_univ (f y)) isOpen_univ
  let V := f ⁻¹ᵁ U
  have hv := hu.preimage f
  let B := Γ(Y, V)
  have : IsNoetherianRing B := IsLocallyNoetherian.component_noetherian ⟨V, hv⟩
  let _ := (f.app U).hom.toAlgebra
  have : Algebra.IsIntegral Γ(X, U) B :=
    algebraMap_isIntegral_iff.mp (f.isIntegral_app_of_universallyClosed hu)
  have flat := f.flat_appLE hu hv le_rfl
  rw [Scheme.Hom.appLE_eq_app] at flat
  have : Module.Flat Γ(X, U) B := RingHom.flat_algebraMap_iff.mp flat
  have := hu.isCohenMacaulay
  have cm : TauCeti.Ring.IsCohenMacaulay B := integral_flat_cm (A := Γ(X, U))
  exact (Scheme.isCohenMacaulay_stalk_iff_of_isAffineOpen hv ⟨y, mem⟩).mpr
    (cm.isCohenMacaulay_localization _)

open Ideal in
private theorem extend_fraction {R : Type u} [CommRing R] [IsNoetherianRing R] [IsDomain R]
    (hS : Module.SatisfiesSerreS 2 R R) {K : Type u} [Field K] [Algebra R K]
    [IsFractionRing R K] {z : K} (hz : ∀ P : Ideal R, P.IsPrime → P.height = 1 →
      ∃ s ∉ P, algebraMap R K s * z ∈ (algebraMap R K).range) :
    z ∈ (algebraMap R K).range := by
  obtain ⟨⟨a, ⟨b, hb⟩⟩, rfl⟩ := IsLocalization.mk'_surjective R⁰ z
  obtain ⟨r, hr⟩ := mem_span_singleton'.mp <|
    hS.mem_span_singleton_of_forall_height_eq_one hb fun P hP hP1 ↦ by
      obtain ⟨s, hs, t, ht⟩ := hz P hP hP1
      refine ⟨s, hs, mem_span_singleton'.mpr ⟨t, IsFractionRing.injective R K ?_⟩⟩
      rw [map_mul, map_mul, ht, mul_assoc, IsLocalization.mk'_spec]
  exact ⟨r, by rw [IsLocalization.eq_mk'_iff_mul_eq, ← map_mul, hr]⟩

/-- A Cohen–Macaulay domain satisfies S₂ even when its height-one rings are singular. -/
theorem extend_section [IsIntegral X] [X.IsCohenMacaulay] {U : X.Opens} [Nonempty U]
    (z : X.functionField)
    (reg : ∀ i : CodimensionOnePoint X, (i : X) ∈ U →
      z ∈ (algebraMap (X.presheaf.stalk (i : X)) X.functionField).range) :
    ∃ a : Γ(X, U), X.germToFunctionField U a = z := by
  apply Scheme.exists_germToFunctionField_eq_of_forall_mem_range
  intro x hx
  have cm := TauCeti.Ring.isCohenMacaulay_iff_of_isLocalRing.mpr
    (Scheme.IsCohenMacaulay.isCohenMacaulay_stalk x)
  apply extend_fraction (TauCeti.Ring.isCohenMacaulay_iff_forall_satisfiesSerreS.mp cm 2)
  intro Q hQ one
  obtain ⟨y, cod, sp, rfl⟩ := Scheme.exists_specializes_and_comap_stalkSpecializes_maximalIdeal_eq Q
  rw [one] at cod
  let _ := (X.presheaf.stalkSpecializes sp).hom.toAlgebra
  have := Scheme.isLocalization_stalkSpecializes sp
  obtain ⟨c, hc⟩ := reg ⟨y, cod⟩ (sp.mem_open U.isOpen hx)
  obtain ⟨⟨r, s⟩, hrs⟩ := IsLocalization.surj
    ((IsLocalRing.maximalIdeal _).comap (X.presheaf.stalkSpecializes sp).hom).primeCompl c
  refine ⟨s, s.property, r, ?_⟩
  have eq := congrArg (algebraMap (X.presheaf.stalk y) X.functionField) hrs
  rw [map_mul, hc] at eq
  rw [← Scheme.algebraMap_stalkSpecializes sp, ← Scheme.algebraMap_stalkSpecializes sp, mul_comm]
  exact eq.symm

open Scheme.IdealSheafData

variable (f : Y ⟶ X) [IsFinite f] (hf : IsHomeomorph f)

include hf in
/-- The extended conductor ideal at a point maps back into the original local ring.
Shrink a representative of the multiplier to the preimage of an affine open. -/
theorem stalk_range (y : Y) {b : Y.presheaf.stalk y}
    (mem : b ∈ (sourceConductor f).stalkIdeal y) : b ∈ (f.stalkMap y).hom.range := by
  let A := (f.stalkMap y).hom.range
  suffices le : (sourceConductor f).stalkIdeal y ≤ A.conductor by
    simpa only [mul_one] using (Subring.mem_conductor_iff.mp (le mem) 1)
  obtain ⟨_, ⟨U, aff, rfl⟩, hy, -⟩ := X.isBasis_affineOpens.exists_subset_of_mem_open
    (Set.mem_univ (f y)) isOpen_univ
  rw [sourceConductor, stalkIdeal_comap, f.conductor.stalkIdeal_eq_map ⟨U, aff⟩ (f y) hy,
    Ideal.map_le_iff_le_comap, Ideal.map_le_iff_le_comap]
  intro a ha
  apply Subring.mem_conductor_iff.mpr
  intro z
  obtain ⟨V, hv, s, rfl⟩ := Y.presheaf.exists_germ_eq z
  obtain ⟨O, ho, eq⟩ := hf.isInducing.isOpen_iff.mp V.isOpen
  have inside : y ∈ f ⁻¹' O := eq.ge hv
  obtain ⟨_, ⟨W, hw, rfl⟩, memW, sub⟩ := X.isBasis_affineOpens.exists_subset_of_mem_open
    (show f y ∈ (U : Set X) ∩ O from ⟨hy, inside⟩) (U.isOpen.inter ho)
  have i : (⟨W, hw⟩ : X.affineOpens) ≤ ⟨U, aff⟩ := fun _ h ↦ (sub h).1
  let j := homOfLE (show f ⁻¹ᵁ W ≤ V from fun _ h ↦ eq.le (sub h).2)
  have ha' := f.conductor.ideal_le_comap_ideal i ha
  obtain ⟨c, hc⟩ := (Scheme.Hom.mem_conductor_ideal_iff f).mp ha' (Y.presheaf.map j.op s)
  refine ⟨X.presheaf.germ W (f y) memW c, ?_⟩
  change f.stalkMap y (X.presheaf.germ W (f y) memW c) =
    f.stalkMap y (X.presheaf.germ U (f y) hy a) * _
  erw [f.germ_stalkMap_apply, hc, map_mul, ← f.germ_stalkMap_apply,
    X.presheaf.germ_res_apply (homOfLE i) (f y) memW a, Y.presheaf.germ_res_apply j y memW s]

variable [IsIntegral X] [IsIntegral Y] [IsNoetherian Y] [IsNormalScheme Y] [IsModification f]

include hf in
theorem descends [X.IsCohenMacaulay] : Descends f := by
  intro E part U ne z bound
  apply extend_section z
  intro j hj
  obtain ⟨i, rfl⟩ := (primeEquiv hf).surjective j
  change z ∈ (algebraMap (X.presheaf.stalk (f i)) X.functionField).range
  rcases bound i hj with zero | ord
  · rw [zero]; exact zero_mem _
  by_cases hz : z = 0
  · rw [hz]; exact zero_mem _
  have := IsNormalScheme.isDiscreteValuationRing_stalk _ i.property
  obtain ⟨a, eq⟩ := Submodule.IsPrincipal.principal ((sourceConductor f).stalkIdeal i)
  have ha : a ≠ 0 := by
    intro he
    apply stalkIdeal_ne_bot_of_generic _ (sourceConductor_generic f) i
    rw [eq, he]
    exact Ideal.span_singleton_zero
  have nz := Scheme.algebraMap_functionField_ne_zero ha
  have pos : 0 ≤ Y.ord (f.functionFieldMap z / algebraMap _ Y.functionField a) (i : Y) := by
    rw [Scheme.ord_div _ ((map_ne_zero_iff _ (Surfaces.Red.Modification.bijective f).1).mpr hz) nz,
      part i a ha eq]
    exact sub_nonneg.mpr ord
  obtain ⟨u, hu⟩ := Scheme.exists_algebraMap_stalk_eq_of_ord_nonneg pos
  have mem : u * a ∈ (sourceConductor f).stalkIdeal i := by
    rw [eq, Ideal.mem_span_singleton]
    exact dvd_mul_left _ _
  obtain ⟨r, hr⟩ := stalk_range f hf i mem
  refine ⟨r, (Surfaces.Red.Modification.bijective f).1 ?_⟩
  rw [f.functionFieldMap_algebraMap_stalk, hr, map_mul, hu, div_mul_cancel₀ _ nz]

include hf in
/-- Finite duality for a normalization homeomorphism with Cohen–Macaulay target. -/
theorem finite_adjunction [X.IsCohenMacaulay] : ConductorAdjunction f :=
  adjunction f hf (descends f hf)

end Surfaces.Geonormal.Conductor
