/-
Copyright (c) 2026 The Curves contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Ramification contributors
-/
module

public import Curves.RadicialStage
public import Curves.BranchLength
public import Curves.FiberCount

/-! # Comparison of branch lengths after two extensions of constants -/

@[expose] public section
noncomputable section

open CategoryTheory Limits AlgebraicGeometry TauCeti.AlgebraicGeometry MonoidalCategory
open AlgebraicGeometry.Scheme.Modules

universe u

namespace Curves.ConstantExtension

attribute [local instance] over

variable (k K L : Type u) [Field k] [Field K] [Field L]
  [Algebra k K] [Algebra k L] [Algebra K L] (X : Scheme.{u}) [X.Over (Spec (.of k))]
  (h : (algebraMap K L).comp (algebraMap k K) = algebraMap k L)

open Modification

variable {V : Scheme.{u}} [V.Over (Spec (.of K))]
  (ν : V ⟶ base k K X) [ν.IsOver (Spec (.of K))]

def towerProjection : base k L X ⟶ base k K X :=
  (towerIso k K L X h).inv ≫ projection K L (base k K X)

theorem towerMap_square :
    IsPullback (towerMap k K L X h ν) (projection K L V) (towerProjection k K L X h) ν := by
  apply (extendMap_square K L ν).of_iso (Iso.refl _) (towerIso k K L X h)
    (Iso.refl _) (Iso.refl _)
  all_goals simp [towerProjection, towerMap]

theorem towerProjection_flat : Flat (towerProjection k K L X h) := by
  have : Flat (projection K L (base k K X)) :=
    MorphismProperty.of_isPullback (square K L (base k K X)).flip inferInstance
  unfold towerProjection
  infer_instance

variable {p e : ℕ} [ExpChar K p]
  (hp : ∀ x, HasPowers (p ^ e) (ν.stalkMap x).hom)
  (hi : Function.Injective (towerMap k K L X h ν))

include hi hp in
theorem tower_length (x : base K L V) :
    branchLength ν (projection K L V x) ≤ branchLength (towerMap k K L X h ν) x := by
  have := towerProjection_flat k K L X h
  have := expChar_of_injective_algebraMap (algebraMap K L).injective p
  exact branchLength_mono ν (towerMap_square k K L X h ν) hi L x (hp _)

variable [V.IsCurveOver K] [(base K L V).IsCurveOver L] [(base k K X).IsCurveOver K]
  [(base k L X).IsCurveOver L] [IsFinite ν] [IsModification ν]

include hi hp in
theorem tower_branch_le (hj : Function.Injective ν)
    (z : closedPoints V) (x : closedPoints (base K L V)) (hx : projection K L V x.val = z.val) :
    let _ := towerMap_finite k K L X h ν
    let _ := towerMap_modification k K L X h ν
    completedDelta ν K z.val / Module.finrank K (V.residueField z.val) ≤
      delta (towerMap k K L X h ν) L (towerMap k K L X h ν x.val) := by
  intro _ _
  rw [delta_completed L _ hi]
  have hl := tower_length k K L X h ν hp hi x.val
  rw [hx] at hl
  exact (branch_quotient_le ν K hj z).trans
    ((ENat.toNat_le_toNat hl (branchLength_finite _ L hi _)).trans (branchLength_le _ L hi x))

end Curves.ConstantExtension
