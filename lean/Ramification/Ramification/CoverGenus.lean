/-
Copyright (c) 2026 The Ramification contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Ramification contributors
-/
module

public import Ramification.SignedGenus
public import Curves.GenusDrop

/-! # The residue and the genus of an intermediate curve -/

@[expose] public section
noncomputable section

open CategoryTheory MonoidalCategory AlgebraicGeometry TauCeti.AlgebraicGeometry
open AlgebraicGeometry.Scheme.Modules Curves.Cover Curves.ConstantExtension

universe u

namespace Ramification.Curve

attribute [local instance] Curves.ConstantExtension.over

variable (k : Type u) [Field k] {X Y : Scheme.{u}}
  [X.Over (Spec (.of k))] [X.IsCurveOver k] [IsRegular X]
  [Y.Over (Spec (.of k))] [Y.IsCurveOver k] [IsRegular Y]
  (f : X ⟶ Y) [IsDominant f] [IsFinite f] [f.IsOver (Spec (.of k))]

variable [GeometricallyIntegral (X ↘ Spec (.of k))]

omit [IsRegular X] [IsRegular Y] in
include f in
theorem deltaSum_genus [Algebra k k] :
    let _ := Curves.ConstantExtension.integral k k X
    let _ := curve k k X
    ∀ (ν : Y ⟶ base k k X) [ν.IsOver (Spec (.of k))] [IsFinite ν] [IsModification ν]
      (hi : Function.Injective ν), X.genus k = Y.genus k + deltaSum k ν hi := by
  intro _ _ ν _ _ _ hi
  have h := deltaSum_twist k X ν hi
  rw [Curves.euler_difference k f] at h
  omega

omit [IsRegular X] [f.IsOver (Spec (.of k))] [GeometricallyIntegral (X ↘ Spec (.of k))] in
theorem inseparable_of_degree {p e : ℕ} (hp : p.Prime) (he : 0 < e)
    (hd : let _ := f.functionFieldMap.hom.toAlgebra
          Field.finInsepDegree Y.functionField X.functionField = p ^ e) : ¬ Separable f := by
  let _ := f.functionFieldMap.hom.toAlgebra
  have := flat k f
  have := finiteExtension f
  intro hs
  exact (Nat.one_lt_pow he.ne' hp.one_lt).ne (hd.symm.trans
    ((isSeparable_iff_finInsepDegree_eq_one _ _).mp hs)).symm

variable (d : SeparableFactor k f)

/-- The genus drop to the regular model of the maximal separable subextension. -/
def genusDrop : ℕ :=
  let _ := f.functionFieldMap.hom.toAlgebra
  let _ := d.overK
  let _ := d.curve
  X.genus k - d.Z.genus k

variable {p e : ℕ} [Fact p.Prime] [CharP k p]
  (he : 0 < e)
  (hd : let _ := f.functionFieldMap.hom.toAlgebra
        Field.finInsepDegree Y.functionField X.functionField = p ^ e)

include hd he in
theorem cover_genus_formula :
    ∃ C : ℕ, HasResidue (coverLoss k f (fun _ ↦ inferInstance))
      (((p ^ e : ℕ) : ℝ) * C - 2 * genusDrop k f d) := by
  let _ := f.functionFieldMap.hom.toAlgebra
  let _ := d.overK
  have := d.curve
  have := d.regular
  have := d.πDominant
  have := d.πFinite
  have := d.πOver
  have := d.hOver
  have := d.hFinite
  have := d.hDominant
  let _ : Algebra k k := (iterateFrobenius k p e).toAlgebra
  have := Curves.ConstantExtension.integral k k X
  have := curve k k X
  obtain ⟨ν, hn, hf, hm, fac⟩ := twist_modification k d.π p e d.purelyInseparable
    (d.insepDegree.trans hd)
  obtain ⟨hi, hw, _⟩ := riemannHurwitz_of_twist_map k f (p := p) e d ν
  let hq := pow_pos (expChar_pos k p) e
  have ht : IsTensorLoss k f p (tensorLoss k d.h d.separable ν (p ^ e) hi hq hw) :=
    ⟨d, e, hd, ν, hn, hf, hm, fac, hi, hw, rfl⟩
  have hs := inseparable_of_degree k f (Fact.out : p.Prime) he hd
  have hδ : genusDrop k f d = deltaSum k ν hi := by
    unfold genusDrop
    rw [deltaSum_genus k d.π ν hi, Nat.add_sub_cancel_left]
  refine ⟨conductorSum k ν (p ^ e) hi, ?_⟩
  rw [coverLoss_eq_tensor k f _ hs ht, hδ]
  exact tensor_residue k d.h d.separable ν _ hi hq hw

end Ramification.Curve
