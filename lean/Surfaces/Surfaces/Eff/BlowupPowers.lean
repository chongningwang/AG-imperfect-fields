/-
Copyright (c) 2026 The Surfaces contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Surfaces contributors
-/
module

public import Surfaces.Eff.RationalPowers
public import Surfaces.Eff.SimultaneousCartier

/-! # Sections of powers of the exceptional ideal on the blowup -/

public section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry Scheme.Modules Scheme.IdealSheafData
open Surfaces.Red

namespace Surfaces.Eff

universe u

variable {k : Type u} [Field k] {X Y W : Scheme.{u}} [Y.Over (Spec (.of k))]
  [IsProper (Y ↘ Spec (.of k))] [IsIntegral Y] [IsNormalScheme Y]

include k

/-- The contraction calculation descends through a further modification.
In particular it applies before normality of the blowup has been established. -/
theorem rational_cartier_powers [IsIntegral X] (f : X ⟶ Y) [IsModification f]
    (dim : topologicalKrullDim Y = 2)
    (rat : ∀ U : Y.Opens, IsAffineOpen U → RationalModifications U.toScheme)
    [IsReduced W] (i : W ⟶ Y) [QuasiCompact i] (nz : i.ker ≠ ⊥)
    (eff : (i.ker.comap f).IsEffectiveCartier) (n : ℕ) :
    ((i.ker.comap f) ^ n).map f = i.ker ^ n := by
  obtain ⟨D, int, norm, q, modif, ample⟩ :=
    projective_normal_domination (f ≫ Y ↘ Spec (.of k))
  let _ : D.Over (Spec (.of k)) := ⟨(q ≫ f) ≫ Y ↘ Spec (.of k)⟩
  have : IsProper (D ↘ Spec (.of k)) :=
    inferInstanceAs (IsProper ((q ≫ f) ≫ Y ↘ Spec (.of k)))
  have eq := rational_center_powers (k := k) (q ≫ f) ample dim rat i
    (cartier_further nz f eff q) n
  rw [comap_comp, ← comap_pow, map_comp] at eq
  refine le_antisymm ((map_mono f (((i.ker.comap f) ^ n).le_map_comap q)).trans eq.le) ?_
  rw [← comap_pow]
  exact le_map_comap _ _

omit k [IsIntegral Y] [IsNormalScheme Y] in
theorem ideal_map_sections (f : X ⟶ Y) [QuasiCompact f] (J : X.IdealSheafData)
    (U : Y.affineOpens) (a : Γ(Y, U.val)) :
    a ∈ (J.map f).ideal U ↔ f.app U.val a ∈ J.sections (f ⁻¹ᵁ U.val) := by
  rw [Scheme.IdealSheafData.map, Scheme.Hom.ker_apply, RingHom.mem_ker, mem_sections_iff]
  rfl

/-- On the actual blowup, the sections of the nth exceptional power are
precisely the pullbacks of elements of the nth power of the center. -/
theorem rational_blowup_sections (dim : topologicalKrullDim Y = 2)
    (rat : ∀ U : Y.Opens, IsAffineOpen U → RationalModifications U.toScheme)
    [IsReduced W] (i : W ⟶ Y) [QuasiCompact i] (nz : i.ker ≠ ⊥)
    (U : Y.affineOpens) (n : ℕ) :
    let f := i.ker.blowupToBase
    Set.BijOn (f.app U.val) (↑((i.ker.ideal U) ^ n))
      (↑(((i.ker.comap f) ^ n).sections (f ⁻¹ᵁ U.val))) := by
  have := isNoetherian_of_finiteType (Y ↘ Spec (.of k))
  let f := i.ker.blowupToBase
  have := blowup_nonzero i.ker nz
  have := PointBlowup.reduced i.ker
  have := (IsModification.birational f).irreducibleSpace
  have := isIntegral_of_irreducibleSpace_of_isReduced i.ker.blowup
  have := Modification.contraction f
  have := IsContraction.isIso_app (f := f) U.val
  have bij := ConcreteCategory.bijective_of_isIso (f.app U.val)
  have eq := rational_cartier_powers (k := k) f dim rat i nz
    i.ker.isEffectiveCartier_comap_blowupToBase n
  have mem (a : Γ(Y, U.val)) :
      a ∈ (i.ker.ideal U) ^ n ↔ f.app U.val a ∈ ((i.ker.comap f) ^ n).sections (f ⁻¹ᵁ U.val) := by
    rw [← ideal_map_sections f _ U, eq]
    rfl
  refine ⟨fun a ↦ (mem a).mp, bij.injective.injOn, ?_⟩
  intro b hb
  obtain ⟨a, rfl⟩ := bij.surjective b
  exact ⟨a, (mem a).mpr hb, rfl⟩

/-- Passing to a further integral modification of the blowup adds no
sections of any exceptional power over the inverse image of an affine open. -/
theorem rational_exceptional_comparison (dim : topologicalKrullDim Y = 2)
    (rat : ∀ U : Y.Opens, IsAffineOpen U → RationalModifications U.toScheme)
    [IsReduced W] (i : W ⟶ Y) [QuasiCompact i] (nz : i.ker ≠ ⊥)
    [IsIntegral X] (q : X ⟶ i.ker.blowup) [IsModification q]
    (U : Y.affineOpens) (n : ℕ) :
    let f := i.ker.blowupToBase
    Set.BijOn (q.app (f ⁻¹ᵁ U.val)) (↑(((i.ker.comap f) ^ n).sections (f ⁻¹ᵁ U.val)))
      (↑(((i.ker.comap (q ≫ f)) ^ n).sections (q ⁻¹ᵁ f ⁻¹ᵁ U.val))) := by
  have := isNoetherian_of_finiteType (Y ↘ Spec (.of k))
  let f := i.ker.blowupToBase
  have := blowup_nonzero i.ker nz
  have := PointBlowup.reduced i.ker
  have := (IsModification.birational f).irreducibleSpace
  have := isIntegral_of_irreducibleSpace_of_isReduced i.ker.blowup
  have : IsSchemeTheoreticallyDominant q := .of_isDominant q
  have := Modification.contraction (q ≫ f)
  have := IsContraction.isIso_app (f := q ≫ f) U.val
  have bij := ConcreteCategory.bijective_of_isIso ((q ≫ f).app U.val)
  have eq := rational_cartier_powers (k := k) (q ≫ f) dim rat i nz
    (cartier_further nz f i.ker.isEffectiveCartier_comap_blowupToBase q) n
  have mem (a : Γ(Y, U.val)) : a ∈ (i.ker.ideal U) ^ n ↔
      (q ≫ f).app U.val a ∈ ((i.ker.comap (q ≫ f)) ^ n).sections ((q ≫ f) ⁻¹ᵁ U.val) := by
    rw [← ideal_map_sections (q ≫ f) _ U, eq]
    rfl
  have old := rational_blowup_sections (k := k) dim rat i nz U n
  refine ⟨?_, (q.app_injective _).injOn, ?_⟩
  · intro b hb
    obtain ⟨a, ha, rfl⟩ := old.surjOn hb
    exact (mem a).mp ha
  intro b hb
  obtain ⟨a, rfl⟩ := bij.surjective b
  exact ⟨f.app U.val a, old.mapsTo ((mem a).mpr hb), rfl⟩

omit [IsNormalScheme Y] in
theorem point_center_nonzero (dim : topologicalKrullDim Y = 2) (y : Y) (cl : IsClosed {y}) :
    (Y.fromSpecResidueField y).ker ≠ ⊥ := by
  intro h
  have eq : ((Y.fromSpecResidueField y).ker.support : Set Y) = {y} :=
    (Y.fromSpecResidueField y).support_ker.trans
      (by rw [Scheme.range_fromSpecResidueField, cl.closure_eq])
  have e : genericPoint Y = y := by
    change genericPoint Y ∈ ({y} : Set Y)
    rw [← eq, support_eq_top_iff.mpr h]
    trivial
  have d := (ringKrullDim_stalk_eq_topologicalKrullDim_of_isClosed
    (Y ↘ Spec (.of k)) cl).trans dim
  rw [ringKrullDim_stalk_eq_coheight, ← e,
    Order.coheight_eq_zero.mpr Scheme.isMax_genericPoint] at d
  simp at d

theorem rational_point_blowup_sections (dim : topologicalKrullDim Y = 2)
    (rat : ∀ U : Y.Opens, IsAffineOpen U → RationalModifications U.toScheme)
    (y : Y) (cl : IsClosed {y}) (U : Y.affineOpens) (n : ℕ) :
    let I := (Y.fromSpecResidueField y).ker
    let f := I.blowupToBase
    Set.BijOn (f.app U.val) (↑((I.ideal U) ^ n))
      (↑(((I.comap f) ^ n).sections (f ⁻¹ᵁ U.val))) := by
  have := isNoetherian_of_finiteType (Y ↘ Spec (.of k))
  apply rational_blowup_sections (k := k) dim rat (Y.fromSpecResidueField y)
  exact point_center_nonzero (k := k) dim y cl

end Surfaces.Eff
