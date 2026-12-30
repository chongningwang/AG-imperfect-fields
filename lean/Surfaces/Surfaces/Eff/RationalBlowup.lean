/-
Copyright (c) 2026 The Surfaces contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Surfaces contributors
-/
module

public import Surfaces.Eff.NormalChart
public import Surfaces.Eff.BlowupPowers

/-! # Normality of blowups of reduced centers on rational surfaces -/

public section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry Scheme.IdealSheafData
open Surfaces.Red

namespace Surfaces.Eff

universe u

theorem normal_rees_proj {R : Type u} [CommRing R] [IsDomain R] [IsIntegrallyClosed R]
    (I : Ideal R) (det : NormalChart.DetectsPowers I) :
    IsNormalScheme (Proj (reesAlgebra.grade I)) := by
  let s : Set R := (I : Set R) \ {0}
  have gen : Ideal.span (Set.range ((↑) : s → R)) = I := by
    unfold s
    rw [Subtype.range_coe, Ideal.span_sdiff_singleton_zero, Ideal.span_eq]
  apply IsNormalScheme.of_forall_exists_isOpenImmersion
  intro x
  have cover := iSup_opensRange_affineBlowupι gen
  obtain ⟨⟨a, ha, na⟩, hx⟩ := TopologicalSpace.Opens.mem_iSup.mp (cover.ge (Set.mem_univ x))
  have ne : a ≠ 0 := na
  have := IsLocalization.Away.isDomain (Localization.Away a) ne
  have := NormalChart.normal (S := Localization.Away a) (show a ∈ I from ha) ne det
  refine ⟨_, affineBlowupι (Localization.Away a) (show a ∈ I from ha), inferInstance,
    inferInstance, ?_⟩
  rw [← Scheme.Hom.coe_opensRange]
  exact hx

variable {X Y W : Scheme.{u}} [IsIntegral Y] [IsNormalScheme Y]

omit [IsNormalScheme Y] in
/-- Test membership upstairs on affine opens on which the transform is principal. -/
theorem detects_powers_on_model [IsIntegral X] [IsNormalScheme X]
    (f : X ⟶ Y) [IsModification f] (I : Y.IdealSheafData)
    (eff : (I.comap f).IsEffectiveCartier)
    (eq : ∀ n : ℕ, ((I.comap f) ^ n).map f = I ^ n) (U : Y.affineOpens) :
    NormalChart.DetectsPowers (I.ideal U) := by
  intro n b test
  suffices b ∈ (((I.comap f) ^ n).map f).ideal U by
    rw [eq] at this
    exact this
  rw [ideal_map_sections]
  refine ((I.comap f) ^ n).mem_sections_of_forall_exists fun x hx ↦ ?_
  obtain ⟨V, le, mem, t, _, pr⟩ := eff.exists_eq_span_singleton_le (f ⁻¹ᵁ U.val) hx
  have : Nonempty V.val := ⟨⟨x, mem⟩⟩
  have : IsIntegrallyClosed Γ(X, V.val) :=
    V.property.isIntegrallyClosed_iff_forall_stalk.mpr fun _ _ ↦ inferInstance
  refine ⟨V.val, homOfLE le, mem, ?_⟩
  rw [sections_eq_ideal, ideal_pow, Pi.pow_apply, ideal_comap_of_le I f U V le]
  apply test _ (f.appLE U.val V.val le).hom (f.appLE_injective_of_isDominant _ _ le)
  rw [← ideal_comap_of_le I f U V le, pr]
  exact ⟨t, rfl⟩

theorem normal_blowup_of_detects (I : Y.IdealSheafData)
    (det : ∀ U : Y.affineOpens, NormalChart.DetectsPowers (I.ideal U)) :
    IsNormalScheme I.blowup := by
  apply IsNormalScheme.of_forall_exists_isOpenImmersion
  intro x
  obtain ⟨U, aff, mem, _⟩ := exists_isAffineOpen_mem_and_subset
    (show I.blowupToBase x ∈ ⊤ from trivial)
  have : Nonempty U := ⟨⟨_, mem⟩⟩
  have : IsIntegrallyClosed Γ(Y, U) :=
    aff.isIntegrallyClosed_iff_forall_stalk.mpr fun _ _ ↦ inferInstance
  refine ⟨_, I.blowupChart aff, inferInstance, normal_rees_proj _ (det ⟨U, aff⟩), ?_⟩
  rw [← Scheme.Hom.coe_opensRange, I.opensRange_blowupChart]
  exact mem

variable {k : Type u} [Field k] [Y.Over (Spec (.of k))] [IsProper (Y ↘ Spec (.of k))]

include k

/-- On a normal proper surface with rational modifications over affine
opens, blowing up any nonzero ideal of a reduced center preserves normality. -/
theorem rational_blowup_normal (dim : topologicalKrullDim Y = 2)
    (rat : ∀ U : Y.Opens, IsAffineOpen U → RationalModifications U.toScheme)
    [IsReduced W] (i : W ⟶ Y) [QuasiCompact i] (nz : i.ker ≠ ⊥) :
    IsNormalScheme i.ker.blowup := by
  obtain ⟨Z, int, norm, g, modif, ample, h⟩ :=
    simultaneous_cartier (Y ↘ Spec (.of k)) (fun _ : Unit ↦ i.ker) (fun _ ↦ nz) {()}
  let _ : Z.Over (Spec (.of k)) := ⟨g ≫ Y ↘ Spec (.of k)⟩
  have : IsProper (Z ↘ Spec (.of k)) := inferInstanceAs (IsProper (g ≫ Y ↘ Spec (.of k)))
  have eff : (i.ker.comap g).IsEffectiveCartier := h () (Finset.mem_singleton_self _)
  exact normal_blowup_of_detects _ (detects_powers_on_model g _ eff
    (rational_center_powers (k := k) g ample dim rat i eff))

/-- The point may be singular and its residue field need not equal the base field. -/
theorem rational_point_blowup_normal (dim : topologicalKrullDim Y = 2)
    (rat : ∀ U : Y.Opens, IsAffineOpen U → RationalModifications U.toScheme)
    (y : Y) (cl : IsClosed {y}) :
    IsNormalScheme (Y.fromSpecResidueField y).ker.blowup := by
  have := isNoetherian_of_finiteType (Y ↘ Spec (.of k))
  apply rational_blowup_normal (k := k) dim rat (Y.fromSpecResidueField y)
  exact point_center_nonzero (k := k) dim y cl

end Surfaces.Eff
