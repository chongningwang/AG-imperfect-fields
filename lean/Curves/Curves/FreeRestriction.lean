/-
Copyright (c) 2026 The Curves contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Curves contributors
-/
module

public import Curves.GraphBundle

/-! # Restriction of the free bundle to an open subscheme -/

@[expose] public section
noncomputable section

open CategoryTheory MonoidalCategory AlgebraicGeometry TauCeti.AlgebraicGeometry
open AlgebraicGeometry.Scheme.Modules FiniteLocallyFreeSheaf

universe u

namespace Curves

variable {X : Scheme.{u}}

def restrictFreeIso (U : X.Opens) (I : Type u) [Finite I] :
    (FiniteLocallyFreeSheaf.free X I).obj.restrict U.ι ≅
      SheafOfModules.free (R := U.toScheme.ringCatSheaf) I := by
  let e := (Scheme.Modules.isFiniteLocallyFree _).ι.mapIso (pullbackFreeIso U.ι I)
  refine (restrictFunctorIsoPullback U.ι).app _ ≪≫ ?_
  rw [← pullback_obj_obj, ← free_obj]
  exact e

end Curves
