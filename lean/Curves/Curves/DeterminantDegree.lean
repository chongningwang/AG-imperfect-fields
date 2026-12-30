/-
Copyright (c) 2026 The Curves contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Curves contributors
-/
module

public import Curves.FreeRestriction
public import Curves.ExteriorEuler
public import Curves.BundleSum

/-! # The determinant preserves degree on a regular curve -/

@[expose] public section
noncomputable section

open CategoryTheory MonoidalCategory AlgebraicGeometry TauCeti.AlgebraicGeometry
open AlgebraicGeometry.Scheme.Modules FiniteLocallyFreeSheaf

universe u

namespace Curves

variable {X : Scheme.{u}}

open FixedRank

variable (k : Type u) [Field k] [X.Over (Spec (.of k))] [X.IsCurveOver k]
  [∀ x : X, IsRegularLocalRing (X.presheaf.stalk x)]
  {n : ℕ} (E F : FixedRank X n)

theorem determinant_difference (φ : E.obj.obj ⟶ F.obj.obj) [Mono φ] :
    ((determinant X n).obj F).eulerDegree k - ((determinant X n).obj E).eulerDegree k =
      vectorBundleDegree k F - vectorBundleDegree k E := by
  rw [InvertibleSheaf.eulerDegree_def, InvertibleSheaf.eulerDegree_def, determinant_obj_obj,
    determinant_obj_obj, vectorBundleDegree_def, vectorBundleDegree_def,
    sub_sub_sub_cancel_right, sub_sub_sub_cancel_right]
  exact Exterior.euler_difference E F k φ

include k in
theorem common_free :
    ∃ (H : FixedRank X n) (i : H.obj.obj ⟶ E.obj.obj)
      (j : H.obj.obj ⟶ (FixedRank.free X n).obj.obj), Mono i ∧ Mono j := by
  obtain ⟨U, hu, σ, hσ, hfin⟩ := E.obj.exists_generatingSections (genericPoint X)
  have hc : Nat.card σ.I = Nat.card (ULift.{u} (Fin n)) := by
    rw [← E.obj.rank_apply_eq_natCard hu σ, rank_apply, Nat.card_ulift,
      Nat.card_eq_fintype_card, Fintype.card_fin]
  let g := Classical.choice (Finite.card_eq.mp hc)
  let F := FixedRank.free X n
  let e : E.obj.obj.restrict U.ι ≅ F.obj.obj.restrict U.ι := by
    unfold F
    rw [FixedRank.free_obj]
    exact restrictIsoFreeOfOverIsoFree E.obj.obj U (asIso σ.π).symm ≪≫
      (SheafOfModules.freeFunctor (R := U.toScheme.ringCatSheaf)).mapIso g.toIso ≪≫
      (restrictFreeIso U _).symm
  obtain ⟨H, i, j, hi, hj, hr, -⟩ := common_bundle E.obj F.obj k U hu e
  have h : isConstantRank X n H := (isConstantRank_iff _ _).mpr fun x ↦
    (H.rank.apply_eq_of_preconnectedSpace x _).trans (hr.trans (rank_apply E _))
  exact ⟨⟨H, h⟩, i, j, hi, hj⟩

omit [X.IsCurveOver k] [∀ x : X, IsRegularLocalRing (X.presheaf.stalk x)] in
theorem determinant_free :
    ((determinant X n).obj (FixedRank.free X n)).eulerDegree k = 0 := by
  let i := (SheafOfModules.isInvertible X).ι.mapIso (determinantFreeIso X n)
  exact (InvertibleSheaf.eulerDegree_congr k i).trans (InvertibleSheaf.eulerDegree_trivial k)

theorem determinant_degree :
    ((determinant X n).obj E).eulerDegree k = vectorBundleDegree k E := by
  obtain ⟨H, i, j, hi, hj⟩ := common_free k E
  have h := determinant_difference k H E i
  have h' := determinant_difference k H (FixedRank.free X n) j
  rw [determinant_free, vectorBundleDegree_free] at h'
  omega

end Curves
