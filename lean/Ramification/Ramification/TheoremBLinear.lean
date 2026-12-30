/-
Copyright (c) 2026 The Ramification contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Ramification contributors
-/
module

public import Ramification.ReconstructionData
public import Ramification.PositiveSmith
public import Ramification.TheoremBTwo

/-! # Theorem B(2) — explicit recovery of the geometric delta multiset -/

@[expose] public section
noncomputable section

open CategoryTheory MonoidalCategory AlgebraicGeometry TauCeti.AlgebraicGeometry
open AlgebraicGeometry.Scheme.Modules Curves.Cover Curves.ConstantExtension Curves.Modification
open Polynomial Ramification.Reconstruction

universe u

namespace Ramification.Curve

attribute [local instance] Curves.ConstantExtension.over

section Branches

variable (k : Type u) [Field k] {V W : Scheme.{u}}
  [V.Over (Spec (.of k))] [V.IsCurveOver k] [IsRegular V]
  [W.Over (Spec (.of k))] [W.IsCurveOver k]
  (ν : V ⟶ W) [IsFinite ν] [IsModification ν] [ν.IsOver (Spec (.of k))]
  (q : ℕ) (hi : Function.Injective ν) (hq : 0 < q) (hp : StalkPowers ν q)

variable {p e : ℕ} (hprime : p.Prime) (he : 0 < e) (heq : q = p ^ e)
  (H : BranchConditions k ν q hi p)

include hprime he heq H in
theorem branchFactors_mem_candidates :
    ∀ P ∈ branchFactors k ν q hi hq hp, P ∈ candidates p q := by
  intro P hP
  refine mem_candidates.mpr ⟨branchFactors_good k ν q hi hq hp hprime he heq H P hP,
    branchFactors_positive k ν q hi hq hp H P hP, ?_⟩
  obtain ⟨x, hx, _, rfl⟩ := (mem_copies _ _ _ P).mp hP
  have hn := (branch_mem_support k ν hi x).mp hx
  obtain ⟨G, hg, _, hd, hf⟩ := split_localSmith k ν q hi hq hp x (H.same x hn)
  refine ⟨G, hg, ?_, hf⟩
  rw [hd, H.conductor x hn, ceilDiv_le_iff_le_mul hq]
  have := (lt_min_iff.mp (H.small x hn)).1
  omega

end Branches

variable (k : Type u) [Field k] {X Y : Scheme.{u}}
  [X.Over (Spec (.of k))] [X.IsCurveOver k] [IsRegular X]
  [Y.Over (Spec (.of k))] [Y.IsCurveOver k] [IsRegular Y]
  (f : X ⟶ Y) [IsDominant f] [IsFinite f] [f.IsOver (Spec (.of k))]

variable [GeometricallyIntegral (X ↘ Spec (.of k))]

variable {p e : ℕ} [Fact p.Prime] [CharP k p]
  (he : 0 < e)
  (hd : let _ := f.functionFieldMap.hom.toAlgebra
        Field.finInsepDegree Y.functionField X.functionField = p ^ e)
  (hb : ∀ δ ∈ Curves.geometricDeltas k X, 2 * δ < min (2 * p ^ e) (p ^ e + p * (p - 2)))

variable {a : ℝ → ℝ} {D : Multiset ℕ}

include he in
theorem stable_candidates (h : StableModel k f p e a D)
    (hu : ∀ δ ∈ D, 2 * δ < min (2 * p ^ e) (p ^ e + p * (p - 2))) :
    ∃ S, GeometricFactors p e (coverLoss k f (fun _ ↦ inferInstance)) a S ∧
      deltaValues (p ^ e) S = D.map (Nat.cast : ℕ → ℚ) ∧
      ∀ P ∈ S, P ∈ candidates p (p ^ e) := by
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
  let hq := pow_pos (expChar_pos k p) e
  have ht : IsTensorLoss k f p (tensorLoss k d.h d.separable ν (p ^ e) hi hq hw) :=
    ⟨d, e, hd, ν, hn, hf, hm, fac, hi, hw, rfl⟩
  have hprime := (Fact.out : p.Prime)
  have hs := inseparable_of_degree k f hprime he hd
  rw [coverLoss_eq_tensor k f _ hs ht]
  have hc := stable_conditions k ν _ hi hq hw rfl H hu
  exact ⟨_, tensor_geometric k ν _ hi hq hw d.h d.separable rfl
    (branchFactors_good k ν _ hi hq hw hprime he rfl hc) (branchFactors_prod k ν _ hi hq hw),
    branchFactors_values k ν _ hi hq hw hprime he rfl hc,
    branchFactors_mem_candidates k ν _ hi hq hw hprime he rfl hc⟩

include he hd hb in
/-- With q fixed, orders 3 through 2L+1 (odd only) give a full-column-rank system.
Its solution counts the factors and the decoder recovers all deltas with multiplicity. -/
theorem theoremB_linear :
    let q := p ^ e
    let U := candidates p q
    let loss := coverLoss k f (fun _ ↦ inferInstance)
    let b := data U loss
    LinearIndependent ℝ (matrix U q).col ∧
      decode U q b = Curves.geometricDeltas k X ∧
      ∃ S, GeometricFactors p e loss (normalizationPart k f (fun _ ↦ inferInstance)) S ∧
        (∀ P ∈ S, P ∈ U) ∧
        (matrix U q).mulVec (counts U S) = b ∧ solve U q b = counts U S := by
  have hm := canonical_stableModel k f (fun _ ↦ inferInstance) he hd
    (fun δ hδ ↦ lt_of_lt_of_le (hb δ hδ) (recovery_bound e))
  obtain ⟨S, hS, hv, hs⟩ := stable_candidates k f he hm hb
  have hp := (Fact.out : p.Prime).pos
  obtain ⟨heq, hsolve, hdecode⟩ := reconstruct hp hs hS hv
  exact ⟨full_column_rank _ p (pow_pos hp e), hdecode, S, hS, hs, heq, hsolve⟩

end Ramification.Curve
