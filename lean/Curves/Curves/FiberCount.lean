/-
Copyright (c) 2026 The Curves contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Ramification contributors
-/
module

public import Curves.GeometricFiber
public import Mathlib.FieldTheory.SeparableDegree
public import Curves.ClosedPoints
public import Mathlib.AlgebraicGeometry.AlgClosed.Basic

/-! # Separable degree counts geometric points -/

@[expose] public section
noncomputable section

open CategoryTheory Limits AlgebraicGeometry TauCeti.AlgebraicGeometry MonoidalCategory
open AlgebraicGeometry.Scheme.Modules

universe u

namespace Curves.ConstantExtension

attribute [local instance] over

variable (k K : Type u) [Field k] [Field K] [Algebra k K]
  (X : Scheme.{u}) [X.Over (Spec (.of k))] (x : X)

variable [IsAlgClosed K] [(base k K X).IsCurveOver K]

def fiberPoint (σ : X.residueField x →ₐ[k] K) :
    {y : closedPoints (base k K X) // projection k K X y.val = x} := by
  let s := embeddingPoint k K X x σ
  refine ⟨pointEquivClosedPoint (base k K X ↘ Spec (.of K))
    ⟨s, embeddingPoint_over k K X x σ⟩, ?_⟩
  change (embeddingPoint k K X x σ ≫ projection k K X) (IsLocalRing.closedPoint K) = x
  rw [embeddingPoint_fst]
  erw [Scheme.Hom.comp_apply, Scheme.fromSpecResidueField_apply]

theorem fiberPoint_bijective : Function.Bijective (fiberPoint k K X x) := by
  let E := pointEquivClosedPoint (base k K X ↘ Spec (.of K))
  constructor
  · intro σ τ he
    have h : E ⟨embeddingPoint k K X x σ, embeddingPoint_over k K X x σ⟩ =
        E ⟨embeddingPoint k K X x τ, embeddingPoint_over k K X x τ⟩ :=
      congrArg Subtype.val he
    exact embeddingPoint_injective k K X x (congrArg Subtype.val (E.injective h))
  · rintro ⟨y, hy⟩
    obtain ⟨⟨s, hs⟩, rfl⟩ := E.surjective y
    obtain ⟨σ, rfl⟩ := embeddingPoint_surjective k K X x s hs hy
    exact ⟨σ, rfl⟩

def fiberEquiv : (X.residueField x →ₐ[k] K) ≃
    {y : closedPoints (base k K X) // projection k K X y.val = x} :=
  Equiv.ofBijective _ (fiberPoint_bijective k K X x)

variable [X.IsCurveOver k]

theorem fiber_card (z : closedPoints X) :
    Nat.card {y : closedPoints (base k K X) // projection k K X y.val = z.val} =
      Field.finSepDegree k (X.residueField z.val) := by
  have := finite_residueField k z
  exact (Nat.card_congr (fiberEquiv k K X z.val).symm).trans
    (Field.finSepDegree_eq_of_isAlgClosed k (X.residueField z.val) K).symm

theorem fiber_card_separable (z : closedPoints X)
    [Algebra.IsSeparable k (X.residueField z.val)] :
    Nat.card {y : closedPoints (base k K X) // projection k K X y.val = z.val} =
      Module.finrank k (X.residueField z.val) := by
  rw [fiber_card, Field.finSepDegree_eq_finrank_of_isSeparable]

end Curves.ConstantExtension
