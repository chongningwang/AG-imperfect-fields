/-
Copyright (c) 2026 The Surfaces contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Surfaces contributors
-/
module

public import Curves.HeightOne.FiniteMap
public import Surfaces.Red.Canonical.Existence
public import Surfaces.Red.Duality.Cover
public import Mathlib.RingTheory.Algebraic.Integral

/-! # Duality for finite maps on coherent sheaves and on affine charts -/

public section
noncomputable section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry
open Scheme.Modules
open scoped nonZeroDivisors

namespace Surfaces.Red.Canonical

universe u

variable {k : Type u} [Field k] {X Y : Scheme.{u}} [X.Over (Spec (.of k))]
  [Y.Over (Spec (.of k))]

/-- For a finite map, the functor represented downstairs by the canonical
sheaf evaluates on the pushforward as the dual of top cohomology upstairs. -/
theorem finite_trace [IsLocallyNoetherian X] (f : Y ⟶ X) [IsFinite f]
    [f.IsOver (Spec (.of k))] {ω : InvertibleSheaf X} (can : IsCanonical k X ω) :
    ∃ tr : Cohomology ω.obj 2 →ₗ[k] k, ∀ M : Y.Modules, ∀ [M.IsFinitePresentation],
      Function.Bijective (fun α : (pushforward f).obj M ⟶ ω.obj ↦
        (tr.comp (cohomologyMapBaseLinear k X α 2)).comp
          (f.cohomologyPushforwardBaseLinearEquivOfIsAffineHom k M 2).symm.toLinearMap) := by
  obtain ⟨tr, ht⟩ := can
  refine ⟨tr, fun M _ ↦ ?_⟩
  let e := f.cohomologyPushforwardBaseLinearEquivOfIsAffineHom k M 2
  exact e.symm.dualMap.bijective.comp (ht ((pushforward f).obj M) inferInstance)

end Surfaces.Red.Canonical
