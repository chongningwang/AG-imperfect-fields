/-
Copyright (c) 2026 The Curves contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Curves contributors
-/
module

public import Curves.FreeRestriction
public import TauCeti.AlgebraicGeometry.Cohomology.Biproduct

/-! # Riemann–Roch for a vector bundle and its dual on a regular curve -/

@[expose] public section
noncomputable section

open CategoryTheory MonoidalCategory AlgebraicGeometry TauCeti.AlgebraicGeometry
open AlgebraicGeometry.Scheme.Modules FiniteLocallyFreeSheaf

universe u

namespace Curves

variable {X : Scheme.{u}} (k : Type u) [Field k] [X.Over (Spec (.of k))]

private theorem free_euler (I : Type u) [Finite I] :
    eulerCharBelow k X (FiniteLocallyFreeSheaf.free X I).obj 2 +
      eulerCharBelow k X (FiniteLocallyFreeSheaf.free X I).dual.obj 2 =
      2 * ((Nat.card I : ℤ) * eulerCharBelow k X (𝟙_ X.Modules) 2) := by
  let _ := Fintype.ofFinite I
  let e := (Scheme.Modules.isFiniteLocallyFree X).ι.mapIso (freeIsoDual X I)
  have h : eulerCharBelow k X (FiniteLocallyFreeSheaf.free X I).obj 2 =
      eulerCharBelow k X (FiniteLocallyFreeSheaf.free X I).dual.obj 2 :=
    eulerCharBelow_congr k e 2
  rw [← h, two_mul, free_obj, eulerCharBelow_free, Nat.card_eq_fintype_card]
  rfl

variable [X.IsCurveOver k] [∀ x : X, IsRegularLocalRing (X.presheaf.stalk x)]

/-- The degree terms of a vector bundle and its dual cancel. This form of Riemann–Roch
uses Euler characteristics over the ground field, allowing a larger field of constants. -/
theorem euler_add_dual (E : FiniteLocallyFreeSheaf X) :
    eulerCharBelow k X E.obj 2 + eulerCharBelow k X E.dual.obj 2 =
      2 * ((E.rank (genericPoint X) : ℤ) * eulerCharBelow k X (𝟙_ X.Modules) 2) := by
  obtain ⟨U, hu, σ, hσ, hfin⟩ := E.exists_generatingSections (genericPoint X)
  let F := FiniteLocallyFreeSheaf.free X σ.I
  let e : E.obj.restrict U.ι ≅ F.obj.restrict U.ι :=
    restrictIsoFreeOfOverIsoFree E.obj U (asIso σ.π).symm ≪≫ (restrictFreeIso U σ.I).symm
  obtain ⟨H, i, j, hi, hj, hE, hF⟩ := common_bundle E F k U hu e
  rw [← euler_add_dual_of_mono k H E i hE, euler_add_dual_of_mono k H F j hF,
    E.rank_apply_eq_natCard hu σ]
  exact free_euler k σ.I

end Curves
