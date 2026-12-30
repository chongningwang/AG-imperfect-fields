/-
Copyright (c) 2026 The Ramification contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Ramification contributors
-/
module

public import Ramification.SmoothCover
public import Ramification.ConductorTate
public import Ramification.NaturalResidue
public import Ramification.TwistRegularity

/-! # Theorem B for a stabilized model of the original cover -/

@[expose] public section
noncomputable section

open CategoryTheory MonoidalCategory AlgebraicGeometry TauCeti.AlgebraicGeometry
open Curves.Modification
open AlgebraicGeometry.Scheme.Modules Curves.Cover Curves.ConstantExtension

universe u

namespace Ramification.Curve

attribute [local instance] Curves.ConstantExtension.over

variable (k : Type u) [Field k] {X Y : Scheme.{u}}
  [X.Over (Spec (.of k))] [X.IsCurveOver k] [IsRegular X]
  [Y.Over (Spec (.of k))] [Y.IsCurveOver k] [IsRegular Y]
  (f : X ⟶ Y) [IsDominant f] [IsFinite f] [f.IsOver (Spec (.of k))]

variable [GeometricallyIntegral (X ↘ Spec (.of k))]

/-- A normalized twist with the geometric inputs to B(2) and B(3).
The multiset records the local deltas with residue-degree multiplicity. -/
def StableModel (p : ℕ) [Fact p.Prime] [CharP k p] (e : ℕ)
    (a : ℝ → ℝ) (D : Multiset ℕ) : Prop :=
    let _ := f.functionFieldMap.hom.toAlgebra
    ∃ d : SeparableFactor k f, Field.finInsepDegree Y.functionField X.functionField =
      p ^ e ∧
      let _ := d.overK
      let _ := d.curve
      let _ := d.regular
      let _ := d.hOver
      let _ := d.hFinite
      let _ := d.hDominant
      let _ : Algebra k k := (iterateFrobenius k p e).toAlgebra
      let _ := Curves.ConstantExtension.integral k k X
      let _ := curve k k X
      let hq := pow_pos (expChar_pos k p) e
      let hx := Scheme.natCast_eq_zero_of_hom (X ↘ Spec (.of k))
        (Scheme.natCast_spec_eq_zero (CommRingCat.of k) (p := p))
      ∃ (ν : d.Z ⟶ base k k X) (_ : ν.IsOver (Spec (.of k))) (_ : IsFinite ν)
        (_ : IsModification ν), d.π ≫ ν ≫ projection k k X = X.iterateFrobenius p hx e ∧
        ∃ (hi : Function.Injective ν) (hp : StalkPowers ν (p ^ e)),
          (∀ x : closedPoints d.Z, completedDelta ν k x.val ≠ 0 →
            Algebra.IsSeparable k (d.Z.residueField x.val)) ∧
            a = normalizationLoss ν (p ^ e) k hi hq hp ∧ D = branchDeltas k ν hi

variable {p e : ℕ} [Fact p.Prime] [CharP k p] {a : ℝ → ℝ} {D : Multiset ℕ}
  (h : StableModel k f p e a D) (he : 0 < e)

include h he in
theorem stableModel_spec :
    let L := coverLoss k f (fun _ ↦ inferInstance)
    (Smooth (X ↘ Spec (.of k)) ↔ D = 0) ∧
    ((∀ δ ∈ D, 2 * δ < p ^ e * (p - 1)) → (Smooth (X ↘ Spec (.of k)) ↔ HigherOddVanish L)) ∧
    ((∀ δ ∈ D, 2 * δ < min (2 * p ^ e) (p ^ e + p * (p - 2))) →
      FiniteBranchData p e L a D) := by
  obtain ⟨d, hd, ν, hn, hf, hm, fac, hi, hw, hsep, rfl, rfl⟩ := h
  let _ := f.functionFieldMap.hom.toAlgebra
  let _ := d.overK
  have := d.curve
  have := d.regular
  have := d.hOver
  have := d.hFinite
  have := d.hDominant
  let _ : Algebra k k := (iterateFrobenius k p e).toAlgebra
  have := Curves.ConstantExtension.integral k k X
  have := curve k k X
  have H := stable_twist k k X ν (frobenius_powers k p e) hi hw hsep
    (fun x hx ↦ branch_tate k k X ν (frobenius_powers k p e) hi hw x (hsep x hx))
  have hz := smooth_normalized_of_support k (X := X) (p := p) he ν hi H.separable
  let hq := pow_pos (expChar_pos k p) e
  have ht : IsTensorLoss k f p (tensorLoss k d.h d.separable ν (p ^ e) hi hq hw) :=
    ⟨d, e, hd, ν, hn, hf, hm, fac, hi, hw, rfl⟩
  have hs := inseparable_of_degree k f (Fact.out : p.Prime) he hd
  dsimp only
  rw [coverLoss_eq_tensor k f _ hs ht]
  exact ⟨smooth_empty k k X ν hi,
    smooth_iff_tensor_vanish k k X ν _ hi hq hw d.h d.separable Fact.out rfl H,
    stable_recovery_data k ν _ hi hq hw rfl H d.h d.separable Fact.out he⟩

include h he in
theorem stableModel_smoothness (hu : ∀ δ ∈ D, 2 * δ < p ^ e * (p - 1)) :
    Smooth (X ↘ Spec (.of k)) ↔ HigherOddVanish (coverLoss k f (fun _ ↦ inferInstance)) :=
  (stableModel_spec k f h he).2.1 hu

variable (hu : ∀ δ ∈ D, 2 * δ < min (2 * p ^ e) (p ^ e + p * (p - 2)))

include h he hu in
theorem stableModel_data :
    HasBranchData p e (coverLoss k f (fun _ ↦ inferInstance)) a D := by
  obtain ⟨S, hs, hv, _⟩ := (stableModel_spec k f h he).2.2 hu
  exact ⟨S, hs, hv⟩

include h he hu in
theorem stableModel_recovery {d : ℕ} {g b : ℝ → ℝ} {E : Multiset ℕ}
    (hg : HasBranchData p d g b E)
    (obs : SameHigherOdd (coverLoss k f (fun _ ↦ inferInstance)) g) :
    a = b ∧ D = E ∧ (¬ Smooth (X ↘ Spec (.of k)) → p ^ e = p ^ d) := by
  obtain ⟨ha, hd, he'⟩ := (stableModel_data k f h he hu).recover hg
    (Fact.out : p.Prime).one_lt obs
  exact ⟨ha, hd, fun hn ↦ congrArg (p ^ ·) (he' (mt (stableModel_spec k f h he).1.mpr hn))⟩

include h he hu in
theorem stableModel_finite :
    ∃ n : ℕ, ∀ {g b : ℝ → ℝ} {E : Multiset ℕ}, FiniteBranchData p e g b E →
      (∀ r, 1 ≤ r → r ≤ n →
        iteratedDeriv (2 * r + 1) (coverLoss k f (fun _ ↦ inferInstance)) 0 =
          iteratedDeriv (2 * r + 1) g 0) → a = b ∧ D = E := by
  obtain ⟨n, hn⟩ := finite_recovery (Fact.out : p.Prime).one_lt e
  exact ⟨n, fun hg obs ↦ hn ((stableModel_spec k f h he).2.2 hu) hg obs⟩

end Ramification.Curve
