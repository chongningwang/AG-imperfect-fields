/-
Copyright (c) 2026 The Surfaces contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Surfaces contributors
-/
module

public import Surfaces.Eff.RationalBlowup

/-! # The chart of a generator of a blowup ideal -/

public section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry Scheme.IdealSheafData

namespace Surfaces.Eff

namespace BlowupChart

universe u

variable {Y : Scheme.{u}} (I : Y.IdealSheafData) {U : Y.Opens} (hU : IsAffineOpen U)
    {a : Γ(Y, U)} (ha : a ∈ I.ideal ⟨U, hU⟩)

noncomputable abbrev chart :
    Spec (.of ((I.ideal ⟨U, hU⟩).affineBlowup a (Localization.Away a))) ⟶ I.blowup :=
  affineBlowupι (Localization.Away a) ha ≫ I.blowupChart hU

instance : IsOpenImmersion (chart I hU ha) := by
  unfold chart
  exact IsOpenImmersion.comp _ _

theorem chart_over :
    chart I hU ha ≫ I.blowupToBase = Spec.map (CommRingCat.ofHom
      (algebraMap Γ(Y, U) ((I.ideal ⟨U, hU⟩).affineBlowup a (Localization.Away a)))) ≫
        hU.fromSpec := by
  unfold chart
  rw [Category.assoc, blowupChart_blowupToBase, ← Category.assoc,
    toSpecCoeff_reesAlgebra, affineBlowupι_toSpecZero]

theorem chart_le : (chart I hU ha).opensRange ≤ I.blowupToBase ⁻¹ᵁ U := by
  rintro _ ⟨p, rfl⟩
  change (chart I hU ha ≫ I.blowupToBase) p ∈ U
  rw [chart_over, Scheme.Hom.comp_apply]
  exact hU.range_fromSpec.subset (Set.mem_range_self _)

variable {V : I.blowup.Opens} (hV : IsAffineOpen V) (le : V ≤ I.blowupToBase ⁻¹ᵁ U)

include ha hV in
theorem span_of_le (inside : V ≤ (chart I hU ha).opensRange) :
    (I.ideal ⟨U, hU⟩).map (I.blowupToBase.appLE U V le).hom ≤
      Ideal.span {I.blowupToBase.appLE U V le a} := by
  have sub : Set.range hV.fromSpec ⊆ Set.range (chart I hU ha) :=
    hV.range_fromSpec.subset.trans inside
  let h := IsOpenImmersion.lift (chart I hU ha) hV.fromSpec sub
  let g := Spec.preimage h
  let m := CommRingCat.ofHom
    (algebraMap Γ(Y, U) ((I.ideal ⟨U, hU⟩).affineBlowup a (Localization.Away a)))
  have eq : I.blowupToBase.appLE U V le = m ≫ g := by
    apply Spec.map_injective
    rw [← cancel_mono hU.fromSpec, IsAffineOpen.SpecMap_appLE_fromSpec _ hU hV le,
      Spec.map_comp, Category.assoc, ← chart_over I hU ha]
    unfold g h
    rw [Spec.map_preimage, ← Category.assoc, IsOpenImmersion.lift_fac]
  rw [eq, CommRingCat.hom_comp, ← Ideal.map_map]
  change ((I.ideal ⟨U, hU⟩).map (algebraMap _ _)).map g.hom ≤ _
  rw [Ideal.map_algebraMap_affineBlowup ha, Ideal.map_span, Set.image_singleton]
  exact le_rfl

include ha hV in
theorem le_of_span [IsIntegral Y] [IsIntegral I.blowup] [IsDominant I.blowupToBase]
    [Nonempty V] (ne : a ≠ 0)
    (gen : (I.ideal ⟨U, hU⟩).map (I.blowupToBase.appLE U V le).hom ≤
      Ideal.span {I.blowupToBase.appLE U V le a}) :
    V ≤ (chart I hU ha).opensRange := by
  let ψ := I.blowupToBase.appLE U V le
  let _ := ψ.hom.toAlgebra
  have nz : ψ.hom a ≠ 0 :=
    (map_ne_zero_iff _ (I.blowupToBase.appLE_injective_of_isDominant U V le)).mpr ne
  have reg : IsLeftRegular (algebraMap Γ(Y, U) Γ(I.blowup, V) a) :=
    fun _ _ e ↦ mul_left_cancel₀ nz e
  let φ := Ideal.affineBlowupLift (I.ideal ⟨U, hU⟩) a (Localization.Away a) gen reg
  let j := Spec.map (CommRingCat.ofHom φ.toRingHom)
  have eq : hV.fromSpec = j ≫ chart I hU ha := by
    apply I.blowup_hom_ext
    · rw [Category.assoc, chart_over, ← IsAffineOpen.SpecMap_appLE_fromSpec _ hU
        hV le, ← Category.assoc]
      unfold j
      rw [← Spec.map_comp]
      congr 2
      ext r
      exact (φ.commutes r).symm
    rw [comap_comp]
    exact I.isEffectiveCartier_comap_blowupToBase.comap _
  change (V : Set I.blowup) ⊆ Set.range (chart I hU ha)
  rw [← hV.range_fromSpec, eq, Scheme.Hom.comp_base, TopCat.coe_comp]
  exact Set.range_comp_subset_range _ _

end BlowupChart

end Surfaces.Eff
