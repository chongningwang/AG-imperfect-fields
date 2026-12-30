/-
Copyright (c) 2026 The Curves contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Curves contributors
-/
module

public import TauCeti.FieldTheory.FunctionField.GeometricDegree

/-! # Coordinates after a constant field extension -/

@[expose] public section

open TauCeti IntermediateField

namespace Curves

variable {k K F E : Type*} [Field k] [Field K] [Field F] [Field E]
  [Algebra k F] [Algebra k K] [Algebra k E] [Algebra K E] [Algebra F E]
  [IsScalarTower k F E] [IsScalarTower k K E]

theorem compositum_generators {S : Set F} (hg : adjoin k S = ⊤)
    (h : constantCompositum F K E = ⊤) :
    adjoin K (algebraMap F E '' S) = ⊤ := by
  rw [← constantCompositum_eq_adjoin_of_adjoin_eq_top K F E S hg]
  rw [constantCompositum_def] at h
  exact constantCompositum_eq_top_of_adjoin_eq_top K F E h

theorem compositum_pair {x y : F} (hg : adjoin k {x, y} = ⊤)
    (h : constantCompositum F K E = ⊤) :
    adjoin K {algebraMap F E x, algebraMap F E y} = ⊤ := by
  simpa only [Set.image_insert_eq, Set.image_singleton] using compositum_generators hg h

theorem compositum_transcendental [Algebra.IsAlgebraic k K] {x : F} (hx : Transcendental k x) :
    Transcendental K (algebraMap F E x) :=
  ((transcendental_algebraMap_iff (algebraMap F E).injective).mpr hx).extendScalars K

end Curves
