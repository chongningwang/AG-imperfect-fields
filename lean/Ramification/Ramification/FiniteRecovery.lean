/-
Copyright (c) 2026 The Ramification contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Ramification contributors
-/
module

public import Ramification.BranchRecovery
public import Ramification.FactorSequences

/-! # Finite recovery of the branch multiset at fixed q -/

@[expose] public section
noncomputable section

open CategoryTheory MonoidalCategory AlgebraicGeometry TauCeti.AlgebraicGeometry
open AlgebraicGeometry.Scheme.Modules Curves.Modification Module IsLocalRing

universe u

namespace Ramification

open Polynomial

def smithCandidates (q : ℕ) : Set ℚ[X] :=
  Set.range fun t : Fin (q + 1) × Fin (q + 1) × Fin (q + 1) ↦
    smithFactor (C t.1.val + C t.2.1.val * X + C t.2.2.val * X ^ 2)

theorem smithCandidates_finite (q : ℕ) : (smithCandidates q).Finite := Set.finite_range _

theorem smithCandidates_mem {q : ℕ} {G : ℕ[X]} (hg : G.eval 1 = q) (hd : G.natDegree ≤ 2) :
    smithFactor G ∈ smithCandidates q := by
  have := (quadratic_data hd).1
  refine ⟨(⟨G.coeff 0, by omega⟩, ⟨G.coeff 1, by omega⟩, ⟨G.coeff 2, by omega⟩), ?_⟩
  exact congrArg smithFactor (quadratic_form hd).symm

def FiniteBranchData (p e : ℕ) (f a : ℝ → ℝ) (D : Multiset ℕ) : Prop :=
  ∃ S, GeometricFactors p e f a S ∧ deltaValues (p ^ e) S = D.map (Nat.cast : ℕ → ℚ) ∧
    ∀ P ∈ S, P ∈ smithCandidates (p ^ e)

theorem finite_recovery {p : ℕ} (hp : 1 < p) (e : ℕ) :
    ∃ n : ℕ, ∀ {f g a b : ℝ → ℝ} {D E : Multiset ℕ},
      FiniteBranchData p e f a D → FiniteBranchData p e g b E →
      (∀ r, 1 ≤ r → r ≤ n → iteratedDeriv (2 * r + 1) f 0 = iteratedDeriv (2 * r + 1) g 0) →
      a = b ∧ D = E := by
  obtain ⟨n, hn⟩ := finite_odd_prefix _ ((smithCandidates_finite (p ^ e)).image
    (fun P ↦ oddSequence (polynomialLoss (p ^ e) P)))
  refine ⟨n, ?_⟩
  rintro f g a b D E ⟨S, hs, hv, hS⟩ ⟨T, ht, hw, hT⟩ obs
  have h := hn f g (hs.sequence_mem _ hS) (ht.sequence_mem _ hT) obs
  obtain ⟨ha, hd, _⟩ := HasBranchData.recover (D := D) (E := E)
    ⟨S, hs, hv⟩ ⟨T, ht, hw⟩ hp h
  exact ⟨ha, hd⟩

end Ramification

namespace Ramification.Curve

variable (k : Type u) [Field k] {V W : Scheme.{u}}
  [V.Over (Spec (.of k))] [V.IsCurveOver k] [IsRegular V]
  [W.Over (Spec (.of k))] [W.IsCurveOver k]
  (ν : V ⟶ W) [IsFinite ν] [IsModification ν] [ν.IsOver (Spec (.of k))]
  (q : ℕ) (hi : Function.Injective ν) (hq : 0 < q) (hp : StalkPowers ν q)

open Polynomial

variable {Y : Scheme.{u}} [Y.Over (Spec (.of k))] [Y.IsCurveOver k] [IsRegular Y]
  (f : V ⟶ Y) [IsFinite f] [IsDominant f] [f.IsOver (Spec (.of k))] (hs : Curves.Cover.Separable f)
  {p e : ℕ} (hprime : p.Prime) (he : 0 < e) (heq : q = p ^ e)
  (H : BranchConditions k ν q hi p)

include H in
theorem branchFactors_candidates :
    ∀ P ∈ branchFactors k ν q hi hq hp, P ∈ smithCandidates q := by
  intro P hP
  obtain ⟨x, hx, _, rfl⟩ := (mem_copies _ _ _ P).mp hP
  have hn := (branch_mem_support k ν hi x).mp hx
  obtain ⟨G, hg, _, hd, hf⟩ := split_localSmith k ν q hi hq hp x (H.same x hn)
  rw [← hf]
  apply smithCandidates_mem hg
  rw [hd, H.conductor x hn, ceilDiv_le_iff_le_mul hq]
  have := (lt_min_iff.mp (H.small x hn)).1
  omega

include hprime he heq H in
theorem tensor_finiteBranchData :
    FiniteBranchData p e (tensorLoss k f hs ν q hi hq hp)
      (normalizationLoss ν q k hi hq hp) (branchDeltas k ν hi) := by
  refine ⟨_, tensor_geometric k ν q hi hq hp f hs heq
    (branchFactors_good k ν q hi hq hp hprime he heq H) (branchFactors_prod k ν q hi hq hp), ?_⟩
  rw [← heq]
  exact ⟨branchFactors_values k ν q hi hq hp hprime he heq H,
    branchFactors_candidates k ν q hi hq hp H⟩

end Ramification.Curve
