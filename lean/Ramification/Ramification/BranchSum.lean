/-
Copyright (c) 2026 The Ramification contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Ramification contributors
-/
module

public import Ramification.StableModel

/-! # Total branch colength and comparison with geometric genus -/

@[expose] public section
noncomputable section

open CategoryTheory MonoidalCategory AlgebraicGeometry TauCeti.AlgebraicGeometry
open AlgebraicGeometry.Scheme.Modules Curves.Modification Module IsLocalRing

universe u

namespace Ramification

open Polynomial

theorem copies_sum {ι : Type*} (s : Finset ι) (w a : ι → ℕ) :
    (copies s w a).sum = ∑ i ∈ s, w i * a i := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [copies]
  | @insert i s hi ih =>
    unfold copies at *
    rw [Finset.sum_insert hi, Multiset.sum_add, Multiset.sum_replicate, ih,
      Finset.sum_insert hi, smul_eq_mul]

end Ramification

namespace Ramification.Curve

variable (k : Type u) [Field k] {V W : Scheme.{u}}
  [V.Over (Spec (.of k))] [V.IsCurveOver k] [IsRegular V]
  [W.Over (Spec (.of k))] [W.IsCurveOver k]
  (ν : V ⟶ W) [IsFinite ν] [IsModification ν] [ν.IsOver (Spec (.of k))]
  (q : ℕ) (hi : Function.Injective ν) (hq : 0 < q) (hp : StalkPowers ν q)

open Polynomial

include hq hp in
theorem branchDeltas_sum (h : ∀ x : closedPoints V, completedDelta ν k x.val ≠ 0 →
    Equiresidual k ν x) : (branchDeltas k ν hi).sum = deltaSum k ν hi := by
  rw [branchDeltas, copies_sum, deltaSum]
  exact Finset.sum_congr rfl fun x hx ↦ branchDelta_eq k ν q hi hq hp x
    (h x ((branch_mem_support k ν hi x).mp hx))

open Curves.Cover Curves.ConstantExtension
attribute [local instance] Curves.ConstantExtension.over

variable {X Y : Scheme.{u}}
  [X.Over (Spec (.of k))] [X.IsCurveOver k]
  [Y.Over (Spec (.of k))] [Y.IsCurveOver k]
  (f : X ⟶ Y) [IsDominant f]
  [GeometricallyIntegral (X ↘ Spec (.of k))]
  {p e : ℕ} [Fact p.Prime] [CharP k p] {a : ℝ → ℝ} {D : Multiset ℕ}
  (h : StableModel k f p e a D)

include h in
theorem stableModel_sum :
    ∃ d : SeparableFactor k f, D.sum = genusDrop k f d := by
  obtain ⟨d, hd, ν, hn, hf, hm, fac, hi, hw, hsep, rfl, rfl⟩ := h
  let _ := f.functionFieldMap.hom.toAlgebra
  let _ := d.overK
  have := d.curve
  have := d.regular
  have := d.πDominant
  have := d.πFinite
  have := d.πOver
  let _ : Algebra k k := (iterateFrobenius k p e).toAlgebra
  have := Curves.ConstantExtension.integral k k X
  have := curve k k X
  refine ⟨d, ?_⟩
  unfold genusDrop
  rw [deltaSum_genus k d.π ν hi, Nat.add_sub_cancel_left]
  exact branchDeltas_sum k ν _ hi (pow_pos (expChar_pos k p) e) hw
    (fun x hx ↦ equiresidual_of_separable k ν _ hi hw x rfl (hsep x hx))

include h in
theorem stableModel_degree :
    let _ := f.functionFieldMap.hom.toAlgebra
    Field.finInsepDegree Y.functionField X.functionField = p ^ e := by
  obtain ⟨_, hd, _⟩ := h
  exact hd

omit [GeometricallyIntegral (X ↘ Spec (.of k))] in
theorem genusDrop_le (d : SeparableFactor k f) : genusDrop k f d ≤ X.genus k := by
  unfold genusDrop
  exact Nat.sub_le _ _

end Ramification.Curve
