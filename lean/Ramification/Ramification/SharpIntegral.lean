/-
Copyright (c) 2026 The Ramification contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Ramification contributors
-/
module

public import Ramification.SharpModels
public import Ramification.SharpRegular
public import Curves.GenericIntegral

/-! # Geometric integrality of the second cover -/

@[expose] public section
noncomputable section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry Curves.Cover Module

universe u

namespace Ramification.Sharp

open scoped TensorProduct

variable {k : Type u} [Field k] {p e : ℕ} (s : Source k p e)

theorem Source.geometric (h : ∀ (L : Type u) [Field L] [Algebra k L], IsDomain (s.E ⊗[k] L)) :
    GeometricallyIntegral (s.curve ↘ Spec (.of k)) := by
  apply Curves.geometrically_integral
  intro L _ _
  have := h L
  let i := Algebra.TensorProduct.congr (lineEquiv k s.E) (AlgEquiv.refl : L ≃ₐ[k] L)
  exact Function.Injective.isDomain i i.injective

theorem Source.second_geometric [Fact p.Prime] [CharP k p] (he : 0 < e)
    (h : Second k p e s.E) : GeometricallyIntegral (s.curve ↘ Spec (.of k)) :=
  s.geometric fun L _ _ ↦ second_domain he h L

end Ramification.Sharp
