/-
Copyright (c) 2026 The Curves contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Curves contributors
-/
module

public import Curves.LineCover
public import TauCeti.AlgebraicGeometry.Curves.TwoChartModel.Genus

/-! # The genus of the regular model of a finite extension of k(t) -/

@[expose] public section
noncomputable section

open CategoryTheory AlgebraicGeometry TauCeti TauCeti.AlgebraicGeometry Module

universe u

namespace Curves.Cover

variable (k F : Type u) [Field k] [Field F] [Algebra k F] [Algebra (RatFunc k) F]
  [IsScalarTower k (RatFunc k) F] [FiniteDimensional (RatFunc k) F]

theorem line_genus (hk : IsIntegrallyClosedIn k F) :
    (lineModel k F).genus k = genus k F :=
  twoChartModel.genus_eq_genus (parameter_transcendental k F) hk

end Curves.Cover
