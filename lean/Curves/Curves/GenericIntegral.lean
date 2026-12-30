/-
Copyright (c) 2026 The Curves contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Curves contributors
-/
module

public import Mathlib.AlgebraicGeometry.Geometrically.Integral
public import TauCeti.AlgebraicGeometry.Scheme.BaseAlgebra

/-! # Geometric integrality detected by the generic field -/

@[expose] public section

open CategoryTheory Limits AlgebraicGeometry
open scoped TensorProduct

universe u

namespace Curves

variable {X Y S : Scheme.{u}}

theorem integral_descent (i : X ⟶ Y) [IsSchemeTheoreticallyDominant i] [QuasiCompact i]
    [IsIntegral X] : IsIntegral Y := by
  refine (isIntegral_iff_irreducibleSpace_and_isReduced _).mpr
    ⟨?_, IsSchemeTheoreticallyDominant.isReduced i⟩
  have h := (IrreducibleSpace.isIrreducible_univ X).image i i.continuous.continuousOn
  rw [Set.image_univ] at h
  rw [irreducibleSpace_def, Set.top_eq_univ, ← (IsDominant.denseRange (f := i)).closure_range]
  exact h.closure

theorem integral_base_change (i : X ⟶ Y) (f : Y ⟶ S) {T : Scheme.{u}} (g : T ⟶ S)
    [IsReduced Y] [IsDominant i] [QuasiCompact i] [Flat g]
    [IsIntegral (pullback (i ≫ f) g)] : IsIntegral (pullback f g) := by
  have := IsSchemeTheoreticallyDominant.of_isDominant i
  have := integral_descent (pullbackRightPullbackFstIso f g i).inv
  exact integral_descent (pullback.snd i (pullback.fst f g))

variable {k : Type u} [Field k] [X.Over (Spec (.of k))] [IsIntegral X]

theorem generic_dominant (X : Scheme.{u}) [IsIntegral X] :
    IsDominant (X.fromSpecStalk (genericPoint X)) := by
  constructor
  intro x
  have h := genericPoint_specializes x
  exact h.mem_closed isClosed_closure (subset_closure
    ⟨_, Scheme.fromSpecStalk_closedPoint⟩)

theorem generic_integral (L : Type u) [Field L] [Algebra k L]
    [IsDomain (X.functionField ⊗[k] L)] :
    IsIntegral (pullback (X ↘ Spec (.of k)) (Spec.map (CommRingCat.ofHom (algebraMap k L)))) := by
  have := generic_dominant X
  have : IsIntegral (Spec (.of (X.functionField ⊗[k] L))) := (affine_isIntegral_iff _).mpr ‹_›
  apply +allowSynthFailures integral_base_change (X.fromSpecStalk (genericPoint X))
  rw [Scheme.fromSpecStalk_genericPoint_comp_over]
  exact integral_descent (pullbackSpecIso k X.functionField L).inv

theorem geometrically_integral
    (h : ∀ (L : Type u) [Field L] [Algebra k L], IsDomain (X.functionField ⊗[k] L)) :
    GeometricallyIntegral (X ↘ Spec (.of k)) := by
  constructor
  intro L _ g Z fst snd hp
  obtain ⟨φ, rfl⟩ := Spec.map_surjective g
  let _ := φ.hom.toAlgebra
  have := h L
  have := generic_integral (X := X) (k := k) L
  exact integral_descent hp.isoPullback.inv

end Curves
