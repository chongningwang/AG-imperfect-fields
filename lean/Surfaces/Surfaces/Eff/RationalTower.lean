/-
Copyright (c) 2026 The Surfaces contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Surfaces contributors
-/
module

public import Surfaces.Eff.BlowupAmple

/-! # Iterating blowups of closed points on surfaces with rational singularities -/

public section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry Surfaces.Red

namespace Surfaces.Eff

universe u

variable {k : Type u} [Field k] {Y Z W : Scheme.{u}}

/-- The geometric properties needed at each stage of resolution.
The rationality condition is vanishing on modifications of affine opens. -/
structure RationalModel (base : Y ⟶ Spec (.of k)) : Prop where
  integral : IsIntegral Y
  normal : IsNormalScheme Y
  proper : IsProper base
  dim : topologicalKrullDim Y = 2
  ample : HasAmpleLine Y
  rational : ∀ U : Y.Opens, IsAffineOpen U → RationalModifications U.toScheme

variable {base : Y ⟶ Spec (.of k)}

theorem RationalModel.blowup (h : RationalModel base) [IsReduced W]
    (i : W ⟶ Y) [QuasiCompact i] (nz : i.ker ≠ ⊥) :
    IsModification i.ker.blowupToBase ∧ RationalModel (i.ker.blowupToBase ≫ base) := by
  let f := i.ker.blowupToBase
  let _ : Y.Over (Spec (.of k)) := ⟨base⟩
  let _ : i.ker.blowup.Over (Spec (.of k)) := ⟨f ≫ base⟩
  have := h.integral
  have := h.normal
  have := h.proper
  have : IsProper (Y ↘ Spec (.of k)) := h.proper
  have := isNoetherian_of_finiteType base
  have := blowup_nonzero i.ker nz
  have := PointBlowup.reduced i.ker
  have := (IsModification.birational f).irreducibleSpace
  have := isIntegral_of_irreducibleSpace_of_isReduced i.ker.blowup
  have norm := rational_blowup_normal (k := k) h.dim h.rational i nz
  have ample := blowup_ample i.ker nz h.ample
  have : IsProper (i.ker.blowup ↘ Spec (.of k)) := inferInstanceAs (IsProper (f ≫ base))
  exact ⟨inferInstance, inferInstance, norm, inferInstance,
    ((IsModification.birational f).topologicalKrullDim_eq_of_locallyOfFiniteType
      (f ≫ base) base).trans h.dim, ample,
    rational_persistence (k := k) f h.dim h.ample ample h.rational⟩

theorem RationalModel.point (h : RationalModel base) (y : Y) (cl : IsClosed {y}) :
    let f := (Y.fromSpecResidueField y).ker.blowupToBase
    IsModification f ∧ RationalModel (f ≫ base) := by
  let _ : Y.Over (Spec (.of k)) := ⟨base⟩
  have := h.integral
  have : IsProper (Y ↘ Spec (.of k)) := h.proper
  have := isNoetherian_of_finiteType (Y ↘ Spec (.of k))
  exact h.blowup _ (point_center_nonzero (k := k) h.dim y cl)

/-- The centers can be singular. The earlier regular-center tower remains
available for the principalization argument on a regular surface. -/
inductive ClosedPointTower {T : Scheme.{u}} : {X : Scheme.{u}} → (X ⟶ T) → Prop
  | id : ClosedPointTower (𝟙 T)
  | step {X : Scheme.{u}} {f : X ⟶ T} (prev : ClosedPointTower f) (x : X)
      (cl : IsClosed {x}) : ClosedPointTower ((X.fromSpecResidueField x).ker.blowupToBase ≫ f)

theorem RationalModel.tower (h : RationalModel base) {g : Z ⟶ Y} (t : ClosedPointTower g) :
    IsModification g ∧ RationalModel (g ≫ base) := by
  induction t with
  | id => exact ⟨inferInstance, by simpa using h⟩
  | step prev x cl ih =>
    obtain ⟨modif, model⟩ := ih
    obtain ⟨step, nextModel⟩ := model.point x cl
    exact ⟨inferInstance, by rw [Category.assoc]; exact nextModel⟩

end Surfaces.Eff
