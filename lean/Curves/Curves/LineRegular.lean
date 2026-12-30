/-
Copyright (c) 2026 The Curves contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Curves contributors
-/
module

public import Curves.LineCover

/-! # Regularity of the projective line -/

@[expose] public section
noncomputable section

open CategoryTheory AlgebraicGeometry TauCeti TauCeti.AlgebraicGeometry Module

universe u

namespace Curves.Cover

theorem line_regular (k : Type u) [Field k] : IsRegular (projectiveLine k) := by
  have := Scheme.IsCurveOver.isNoetherian k (projectiveLine k)
  exact isRegular_iff_forall_stalk.mpr ⟨inferInstance, fun _ ↦ inferInstance⟩

end Curves.Cover
