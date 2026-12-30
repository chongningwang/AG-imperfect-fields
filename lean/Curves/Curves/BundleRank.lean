/-
Copyright (c) 2026 The Curves contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Curves contributors
-/
module

public import Curves.Generic
public import TauCeti.AlgebraicGeometry.Modules.Pullback.ResidueField
public import TauCeti.AlgebraicGeometry.VectorBundle.Affine.Basic
public import TauCeti.AlgebraicGeometry.VectorBundle.Dual.Pullback

/-! # Rank of a bundle, its stalks and its dual -/

@[expose] public section
noncomputable section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry
open AlgebraicGeometry.Scheme.Modules FiniteLocallyFreeSheaf

universe u

namespace Curves

variable {Y : Scheme.{u}} (E : FiniteLocallyFreeSheaf Y)

private theorem rank_iso {Z : Scheme.{u}} {A B : FiniteLocallyFreeSheaf Z}
    (e : A ≅ B) : A.rank = B.rank :=
  rank_eq_of_iso ((Scheme.Modules.isFiniteLocallyFree _).ι.mapIso e)

private theorem rank_free_dual {Z : Scheme.{u}} {A : FiniteLocallyFreeSheaf Z} {I : Type u}
    [Finite I] (e : A ≅ FiniteLocallyFreeSheaf.free Z I) : A.dual.rank = A.rank := by
  have h := rank_iso (dualFunctor.mapIso e.op)
  rw [dualFunctor_obj, dualFunctor_obj] at h
  exact h.symm.trans ((rank_iso (freeIsoDual Z I)).symm.trans (rank_iso e).symm)

private theorem rank_dual_local {R : CommRingCat.{u}} [IsLocalRing R]
    (A : FiniteLocallyFreeSheaf (Spec R)) : A.dual.rank = A.rank :=
  rank_free_dual (A.isoFreeOfIsLocalRing (n := A.rank (IsLocalRing.closedPoint R)) rfl)

private theorem rank_fiber (y : Y) :
    ((FiniteLocallyFreeSheaf.pullback (Y.fromSpecResidueField y)).obj E).rank
      (IsLocalRing.closedPoint (Y.residueField y)) = E.rank y :=
  (rank_pullback_apply (Y.fromSpecResidueField y) E _).trans
    (congrArg E.rank (Scheme.fromSpecResidueField_apply _ _))

theorem rank_dual (y : Y) : E.dual.rank y = E.rank y := by
  have h := (rank_iso (pullbackDualIso (Y.fromSpecResidueField y) E)).trans (rank_dual_local _)
  exact (rank_fiber E.dual y).symm.trans ((DFunLike.congr_fun h _).trans (rank_fiber E y))

theorem finrank_stalk_eq_rank (y : Y) :
    Module.finrank (Y.presheaf.stalk y) (E.obj.presheaf.stalk y) = E.rank y := by
  obtain ⟨_, hfree⟩ := finite_free_stalk E.property y
  have he := (residueFieldPullbackSectionsEquiv y E.obj).finrank_eq
  rw [Module.finrank_baseChange] at he
  have h := (finrank_moduleSpecΓ _ _).trans (rank_fiber E y)
  rw [FiniteLocallyFreeSheaf.pullback_obj_obj] at h
  exact he.trans h

/-- On an integral scheme the rank can be computed on any affine neighbourhood. -/
theorem rank_eq_finrank_sections [IsIntegral Y] {U : Y.Opens} (hu : IsAffineOpen U) (y : U) :
    E.rank y = Module.finrank Γ(Y, U) Γ(E.obj, U) := by
  have : Nonempty U := ⟨y⟩
  obtain ⟨hfin, hproj⟩ :=
    (isFiniteLocallyFree_iff_forall_isAffineOpen E.obj).mp E.property U hu
  have := (finite_free_stalk E.property y.val).2
  have h := Module.rankAtStalk_isBaseChange (E.obj.isBaseChange_germₗ y hu)
    (IsLocalRing.closedPoint (Y.presheaf.stalk y.val))
  rw [Module.rankAtStalk_eq_finrank_of_free, Module.rankAtStalk_eq,
    Ideal.finrank_fiber_eq_finrank] at h
  exact (finrank_stalk_eq_rank E y.val).symm.trans h

end Curves
