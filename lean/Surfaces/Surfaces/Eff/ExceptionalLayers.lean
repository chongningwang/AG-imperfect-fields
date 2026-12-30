/-
Copyright (c) 2026 The Surfaces contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Surfaces contributors
-/
module

public import Surfaces.Eff.RationalTower
public import Surfaces.Eff.ThickeningFrame
public import TauCeti.AlgebraicGeometry.Cohomology.PushforwardAcyclic.Affine

/-! # Cohomology of the nonnegative twists on an exceptional divisor -/

public section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry Surfaces.Red
open Scheme.Modules Scheme.IdealSheafData MonoidalCategory

namespace Surfaces.Eff

universe u

variable {X Y W : Scheme.{u}} {k : Type u} [Field k]

theorem cartier_restriction_one {A B : X.IdealSheafData}
    (a : A.IsEffectiveCartier) (b : B.IsEffectiveCartier)
    (one : Subsingleton (Cohomology A.sheaf 1))
    (two : Subsingleton (Cohomology (A * B).sheaf 2)) :
    Subsingleton (Cohomology ((pullback B.subschemeι).obj A.sheaf) 1) := by
  have lf : A.sheaf.IsLocallyFree := by rw [← a.toInvertibleSheaf_obj]; infer_instance
  have ft : A.sheaf.IsFiniteType := by rw [← a.toInvertibleSheaf_obj]; infer_instance
  have := iso_sheafMul A b
  let e := (cohomologyFunctor _ 2).mapIso (asIso (A.sheafMul B))
  let r := (cohomologyFunctor _ 1).mapIso (ρ_ A.sheaf)
  have van : Subsingleton (Cohomology (A.sheaf ⊗ B.pushforwardSubscheme) 1) :=
    subsingleton_cohomology_X₃ (B.shortExact_tensor_toPushforwardSubscheme A.sheaf) 1 2 rfl
      (@Equiv.subsingleton _ _ r.addCommGroupIsoToAddEquiv.toEquiv one)
      (@Equiv.subsingleton _ _ e.addCommGroupIsoToAddEquiv.toEquiv two)
  obtain ⟨p⟩ := pushed_restriction B a.toInvertibleSheaf
  rw [InvertibleSheaf.pullback_obj_obj, a.toInvertibleSheaf_obj] at p
  let q := (cohomologyFunctor _ 1).mapIso p ≪≫
    B.subschemeι.cohomologyPushforwardIsoOfIsAffineHom _ 1
  exact @Equiv.subsingleton _ _ q.symm.addCommGroupIsoToAddEquiv.toEquiv van

/-- On the inverse image of an affine open, H¹(E, O_E(−nE)) vanishes
for every n ≥ 0, where E is the exceptional Cartier divisor. -/
theorem RationalModel.exceptional_one {base : Y ⟶ Spec (.of k)} (h : RationalModel base)
    [IsReduced W] (i : W ⟶ Y) [QuasiCompact i] (nz : i.ker ≠ ⊥)
    (U : Y.affineOpens) (n : ℕ) :
    let f := i.ker.blowupToBase
    let B := (i.ker.comap f).comap (f ⁻¹ᵁ U.val).ι
    Subsingleton (Cohomology ((pullback B.subschemeι).obj (B ^ n).sheaf) 1) := by
  intro f B
  obtain ⟨m, z⟩ := h.blowup i nz
  let _ : Y.Over (Spec (.of k)) := ⟨base⟩
  let _ : i.ker.blowup.Over (Spec (.of k)) := ⟨f ≫ base⟩
  have := h.integral
  have := h.normal
  have := z.integral
  have := z.normal
  have : IsProper (Y ↘ Spec (.of k)) := h.proper
  have : IsProper (i.ker.blowup ↘ Spec (.of k)) := z.proper
  have := isNoetherian_of_finiteType (i.ker.blowup ↘ Spec (.of k))
  let V := f ⁻¹ᵁ U.val
  have : IsNoetherian V.toScheme := isNoetherian_of_finiteType V.ι
  have b : B.IsEffectiveCartier := i.ker.isEffectiveCartier_comap_blowupToBase.comap V.ι
  apply cartier_restriction_one (TauCeti.isEffectiveCartier_pow b n) b
  · have v := restrict_ideal_one _ V
      (rational_ideal_power_one (k := k) f z.ample h.dim h.rational i.ker n U.val U.property)
    rw [comap_pow] at v
    exact v
  · obtain ⟨_, _, q, _, _⟩ := z.ample.finite_map (k := k)
    have := ideal_coherent (B ^ n * B)
    exact ResolutionDimensionOne.modification_vanishing z.dim q f U.val U.property _ 0

end Surfaces.Eff
