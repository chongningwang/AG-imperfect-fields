/-
Copyright (c) 2026 The Curves contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Ramification contributors
-/
module

public import Curves.ReductionEuler
public import TauCeti.AlgebraicGeometry.Cohomology.FlatBaseChange

/-! # Euler characteristics under change of constants and reduction -/

@[expose] public section
noncomputable section

open CategoryTheory Limits AlgebraicGeometry TauCeti.AlgebraicGeometry MonoidalCategory
open AlgebraicGeometry.Scheme.Modules

universe u

namespace Curves.ConstantExtension

attribute [local instance] over

variable (k K : Type u) [Field k] [Field K] [Algebra k K]
  (C : Scheme.{u}) [C.Over (Spec (.of k))] [C.IsCurveOver k]

/-- The structure sheaf Euler characteristic is unchanged by extension of the
ground field, including when the base change is nonreduced. -/
theorem euler :
    eulerCharBelow K (base k K C) (𝟙_ (base k K C).Modules) 2 =
      eulerCharBelow k C (𝟙_ C.Modules) 2 := by
  have : CompactSpace C := QuasiCompact.compactSpace_of_compactSpace (C ↘ Spec (.of k))
  have : QuasiSeparatedSpace C := quasiSeparatedSpace_of_quasiSeparated (C ↘ Spec (.of k))
  refine (eulerCharBelow_congr K (InvertibleSheaf.trivialObjIsoUnit (base k K C)) 2).symm.trans
    (Eq.trans ?_ (eulerCharBelow_congr k (InvertibleSheaf.trivialObjIsoUnit C) 2))
  rw [eulerCharBelow_two, eulerCharBelow_two,
    finrank_cohomology_trivial_eq_of_isPullback (square k K C),
    finrank_cohomology_trivial_eq_of_isPullback (square k K C)]

/-- The nilradical accounts for the entire change from C to the reduction of its
constant extension. The field extension need not be finite. -/
theorem euler_reduction [IsRegular C] {p e : ℕ} [ExpChar k p]
    (hK : HasPowers (p ^ e) (algebraMap k K)) :
    let X := base k K C
    eulerCharBelow k C (𝟙_ C.Modules) 2 =
      eulerCharBelow K X X.nilradical.sheaf 2 +
      eulerCharBelow K X.nilradical.subscheme (𝟙_ X.nilradical.subscheme.Modules) 2 := by
  intro X
  have := proper k K C
  have := reduction_curve k K C hK
  rw [← euler k K C]
  exact euler_closed K X.nilradical (affine_cover k K C) fun n ↦
    finiteDimensional_cohomology_trivial_of_isPullback_of_isProper (square k K C) n

end Curves.ConstantExtension
