/-
Copyright (c) 2026 The Ramification contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Ramification contributors
-/
module

public import Ramification.BranchSum
public import Ramification.ConductorSupport
public import Curves.GeometricDeltas

/-! # Stable models for smooth source curves -/

@[expose] public section
noncomputable section

open CategoryTheory MonoidalCategory AlgebraicGeometry TauCeti.AlgebraicGeometry
open Curves.Modification Curves.Cover Curves.ConstantExtension

universe u

namespace Ramification.Curve

attribute [local instance] Curves.ConstantExtension.over

variable (k : Type u) [Field k] {X Y : Scheme.{u}}
  [X.Over (Spec (.of k))] [X.IsCurveOver k] [IsRegular X]
  [Y.Over (Spec (.of k))] [Y.IsCurveOver k] [IsRegular Y]
  (f : X ⟶ Y) [IsDominant f] [IsFinite f] [f.IsOver (Spec (.of k))]

variable [GeometricallyIntegral (X ↘ Spec (.of k))]

variable {p e : ℕ} [Fact p.Prime] [CharP k p]
  (he : 0 < e)
  (hd : let _ := f.functionFieldMap.hom.toAlgebra
        Field.finInsepDegree Y.functionField X.functionField = p ^ e)

variable [Smooth (X ↘ Spec (.of k))]

omit [f.IsOver (Spec (.of k))] in
include hd in
theorem smooth_genusDrop_zero (d : SeparableFactor k f) : genusDrop k f d = 0 := by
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
  have hz := empty_of_smooth k k X ν hi
  have hs := (branchDeltas_zero k ν hi).mp hz
  have h0 : deltaSum k ν hi = 0 := by
    apply Finset.sum_eq_zero
    exact fun x _ ↦ hs x
  unfold genusDrop
  rw [deltaSum_genus k d.π ν hi, h0, add_zero, Nat.sub_self]

include hd in
theorem stableModel_of_smooth : StableModel k f p e 0 (Curves.geometricDeltas k X) := by
  let _ := f.functionFieldMap.hom.toAlgebra
  obtain ⟨d⟩ := exists_separableFactor k f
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
  have hz := empty_of_smooth k k X ν hi
  have hs := (branchDeltas_zero k ν hi).mp hz
  refine ⟨d, hd, ν, hn, hf, hm, fac, hi, hw, fun x hx ↦ (hx (hs x)).elim,
    ?_, ?_⟩
  · exact (normalizationLoss_zero_of_empty k ν _ hi _ hw hz).symm
  · exact ((Curves.geometricDeltas_zero k X).mpr inferInstance).trans hz.symm

include hd he in
theorem finiteBranchData_of_smooth :
    FiniteBranchData p e (coverLoss k f (fun _ ↦ inferInstance)) 0 0 := by
  have hs := stableModel_of_smooth k f hd
  rw [(Curves.geometricDeltas_zero k X).mpr inferInstance] at hs
  exact (stableModel_spec k f hs he).2.2 (by simp)

include hd he in
theorem branchData_of_smooth :
    HasBranchData p e (coverLoss k f (fun _ ↦ inferInstance)) 0 0 := by
  obtain ⟨S, hS, hv, _⟩ := finiteBranchData_of_smooth k f he hd
  exact ⟨S, hS, hv⟩

include hd he in
theorem recover_against_smooth {d : ℕ} {g b : ℝ → ℝ} {E : Multiset ℕ}
    (hg : HasBranchData p d g b E)
    (obs : SameHigherOdd (coverLoss k f (fun _ ↦ inferInstance)) g) : b = 0 ∧ E = 0 := by
  obtain ⟨hb, hE, _⟩ := (branchData_of_smooth k f he hd).recover hg
    (Fact.out : p.Prime).one_lt obs
  exact ⟨hb.symm, hE.symm⟩

end Ramification.Curve
