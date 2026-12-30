/-
Copyright (c) 2026 The Ramification contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Ramification contributors
-/
module

public import Ramification.GeometricBranches
public import Curves.GeometricDescent

/-! # Recovery on the geometric singularities of the original curve -/

@[expose] public section
noncomputable section

open CategoryTheory MonoidalCategory AlgebraicGeometry TauCeti.AlgebraicGeometry
open Curves.Modification Curves.Cover Curves.ConstantExtension Module

universe u

namespace Ramification.Curve

attribute [local instance] Curves.ConstantExtension.over

variable (k : Type u) [Field k] {X Y : Scheme.{u}}
  [X.Over (Spec (.of k))] [X.IsCurveOver k] [IsRegular X]
  [Y.Over (Spec (.of k))] [Y.IsCurveOver k] [IsRegular Y]
  [GeometricallyIntegral (X ↘ Spec (.of k))]
  {p e : ℕ} [Fact p.Prime] [CharP k p]

/-- Separability at the exceptional points of a normalized Frobenius twist. -/
def SeparableSupport (X : Scheme.{u}) [X.Over (Spec (.of k))] [X.IsCurveOver k]
    [GeometricallyIntegral (X ↘ Spec (.of k))] (p : ℕ) [Fact p.Prime] [CharP k p]
    (e : ℕ) : Prop :=
    let _ : Algebra k k := (iterateFrobenius k p e).toAlgebra
    let _ := Curves.ConstantExtension.integral k k X
    let _ := curve k k X
    ∀ {V : Scheme.{u}} [V.Over (Spec (.of k))] [V.IsCurveOver k] [IsRegular V]
      [GeometricallyIntegral (V ↘ Spec (.of k))]
      (ν : V ⟶ base k k X) [ν.IsOver (Spec (.of k))] [IsFinite ν] [IsModification ν],
      Function.Injective ν → ∀ x : closedPoints V, completedDelta ν k x.val ≠ 0 →
        Algebra.IsSeparable k (V.residueField x.val)

variable (f : X ⟶ Y) [IsDominant f] [IsFinite f] [f.IsOver (Spec (.of k))]
  (he : 0 < e)
  (hd : let _ := f.functionFieldMap.hom.toAlgebra
        Field.finInsepDegree Y.functionField X.functionField = p ^ e)
  (hs : SeparableSupport k X p e)

include hd he hs in
theorem stableModel_of_support :
    ∃ a, StableModel k f p e a (Curves.geometricDeltas k X) := by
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
  have := geometric_cover d.π k
  have hsep := hs ν hi
  have hD := branchDeltas_twist k (X := X) (p := p) he ν hi hsep
  exact ⟨_, d, hd, ν, hn, hf, hm, fac, hi, hw, hsep, rfl, hD.symm⟩

include hd he hs in
theorem smoothness_of_support
    (hb : ∀ δ ∈ Curves.geometricDeltas k X, 2 * δ < p ^ e * (p - 1)) :
    Smooth (X ↘ Spec (.of k)) ↔ HigherOddVanish (coverLoss k f (fun _ ↦ inferInstance)) := by
  obtain ⟨_, h⟩ := stableModel_of_support k f he hd hs
  exact stableModel_smoothness k f h he hb

include hd he hs in
theorem recoveryData_of_support
    (hb : ∀ δ ∈ Curves.geometricDeltas k X, 2 * δ < min (2 * p ^ e) (p ^ e + p * (p - 2))) :
    ∃ a, FiniteBranchData p e (coverLoss k f (fun _ ↦ inferInstance)) a
      (Curves.geometricDeltas k X) := by
  obtain ⟨a, h⟩ := stableModel_of_support k f he hd hs
  exact ⟨a, (stableModel_spec k f h he).2.2 hb⟩

omit [IsRegular X] in
theorem separableSupport_of_smooth [Smooth (X ↘ Spec (.of k))] :
    SeparableSupport k X p e := by
  unfold SeparableSupport
  intro _ _ _ V _ _ _ _ ν _ _ _ hi x hx
  exact (hx ((branchDeltas_zero k ν hi).mp (empty_of_smooth k k X ν hi) x)).elim

include hd he hs in
theorem geometric_tate_of_support (δ : ℕ) (hδ : δ ∈ Curves.geometricDeltas k X) :
    p - 1 ∣ 2 * δ := by
  obtain ⟨_, d, _, ν, hn, hf, hm, _, hi, hw, hsep, _, hD⟩ := stableModel_of_support k f he hd hs
  let _ := f.functionFieldMap.hom.toAlgebra
  let _ := d.overK
  have := d.curve
  have := d.regular
  let _ : Algebra k k := (iterateFrobenius k p e).toAlgebra
  have := Curves.ConstantExtension.integral k k X
  have := curve k k X
  rw [hD] at hδ
  obtain ⟨x, hx, _, rfl⟩ := (mem_copies _ _ _ δ).mp hδ
  exact branch_tate k k X ν (frobenius_powers k p e) hi hw x
    (hsep x ((branch_mem_support k ν hi x).mp hx))

end Ramification.Curve
