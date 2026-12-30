/-
Copyright (c) 2026 The Curves contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Curves contributors
-/
module

public import Curves.TwistFactorization
public import Curves.PieceRank

/-! # Total generic rank and the rank of the direct image -/

@[expose] public section
noncomputable section

open CategoryTheory Limits AlgebraicGeometry TauCeti.AlgebraicGeometry

universe u

namespace Curves.GenericFiltration

variable (T : Scheme.{u}) [IrreducibleSpace T] [IsLocallyNoetherian T]

theorem depth_pos : 0 < depth T :=
  pos_nilpotencyClass_iff.mpr ⟨_, depth_spec T⟩

theorem depth_le_sum : depth T ≤ ∑ j ∈ Finset.range (depth T), pieceRank T j := by
  simpa using Finset.sum_le_sum (s := Finset.range (depth T)) (f := fun _ ↦ 1)
    (g := pieceRank T) (fun j hj ↦ pieceRank_pos T (Finset.mem_range.mp hj))

theorem depth_le_length : depth T ≤ (Module.length (genericRing T) (genericRing T)).toNat :=
  (depth_le_sum T).trans_eq (sum_pieceRank T)

end Curves.GenericFiltration

namespace Curves.Cover

open GenericFiltration

open ConstantExtension
attribute [local instance] ConstantExtension.over

section

variable {Z V T : Scheme.{u}} [IsIntegral Z] [IsIntegral V]
  [IrreducibleSpace T] [IsLocallyNoetherian T]
  (ρ : Z ⟶ V) [IsDominant ρ] [IsFinite ρ] [Flat ρ] [LocallyOfFinitePresentation ρ]

theorem bundle_rank_sum (hd : fieldDegree ρ = (Module.length T.functionField T.functionField).toNat)
    (v : V) :
    (bundle ρ).rank v = ∑ j ∈ Finset.range (depth T), pieceRank T j :=
  (bundle_rank ρ v).trans (hd.trans (sum_pieceRank T).symm)

end

variable (k : Type u) [Field k] {X Z V : Scheme.{u}}
  [X.Over (Spec (.of k))] [X.IsCurveOver k] [Z.Over (Spec (.of k))] [Z.IsCurveOver k]
  [V.Over (Spec (.of k))] [V.IsCurveOver k] [∀ v : V, IsRegularLocalRing (V.presheaf.stalk v)]
  (π : X ⟶ Z) [π.IsOver (Spec (.of k))] [IsDominant π]
  (p : ℕ) [Fact p.Prime] [CharP k p] (e : ℕ)
  [Algebra k k] (hK : HasPowers (p ^ e) (algebraMap k k))
  [IrreducibleSpace (base k k X)] (j : V ⟶ base k k X) [IsDominant j]
  [j.IsOver (Spec (.of k))] (ρ : Z ⟶ V) [IsDominant ρ] [IsFinite ρ] [Flat ρ]
  [LocallyOfFinitePresentation ρ] [ρ.IsOver (Spec (.of k))]

include hK in
theorem twist_rank (hs : Function.Surjective j.functionFieldMap.hom)
    (hd : fieldDegree π = p ^ e) (hx : (p : Γ(X, ⊤)) = 0)
    (fac : π ≫ ρ ≫ j ≫ projection k k X = X.iterateFrobenius p hx e) (v : V) :
    (bundle ρ).rank v = ∑ n ∈ Finset.range (depth (base k k X)), pieceRank (base k k X) n := by
  have := ConstantExtension.proper k k X
  exact bundle_rank_sum ρ (twist_length k π p e hK j ρ hs hd hx fac).symm v

end Curves.Cover
