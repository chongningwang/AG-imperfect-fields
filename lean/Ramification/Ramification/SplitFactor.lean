/-
Copyright (c) 2026 The Ramification contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Ramification contributors
-/
module

public import Ramification.BranchDivisibility
public import Ramification.GlobalPolynomial

/-! # Geometric factors at branches with unchanged residue fields -/

@[expose] public section
noncomputable section

open CategoryTheory MonoidalCategory AlgebraicGeometry TauCeti.AlgebraicGeometry
open AlgebraicGeometry.Scheme.Modules Curves.Modification Module IsLocalRing

universe u

namespace Ramification.Curve

variable (k : Type u) [Field k] {V W : Scheme.{u}}
  [V.Over (Spec (.of k))] [V.IsCurveOver k] [IsRegular V]
  [W.Over (Spec (.of k))] [W.IsCurveOver k]
  (ν : V ⟶ W) [IsFinite ν] [IsModification ν] [ν.IsOver (Spec (.of k))]
  (q : ℕ) (hi : Function.Injective ν) (hq : 0 < q) (hp : StalkPowers ν q)

open Polynomial

def Equiresidual (x : closedPoints V) : Prop := by
  have := Curves.closedPoint_dvr k x
  exact Normalization.SameResidue (completedBase ν k x.val)

theorem split_localSmith (x : closedPoints V) (h : Equiresidual k ν x) :
    let w := finrank k (V.residueField x.val)
    ∃ G : ℕ[X], G.eval 1 = q ∧ w * G.derivative.eval 1 = completedDelta ν k x.val ∧
      G.natDegree = localConductor k ν hi x ⌈/⌉ q ∧
      smithFactor G = smithFactor (localSmith k ν q hi hq hp x) := by
  intro w
  have := Curves.closedPoint_dvr k x
  have : Module.Finite k (ResidueField (V.presheaf.stalk x.val)) :=
    Curves.finite_residueField k x
  have := (completed_spec ν k x.val (fun _ h ↦ hi h)).1
  have := Module.Finite.equiv (residueEquiv k (V.presheaf.stalk x.val)).toLinearEquiv
  have he : finrank k (V.residueField x.val) = finrank k (ResidueField (completedStalk x.val)) :=
    (residueEquiv k (V.presheaf.stalk x.val)).toLinearEquiv.finrank_eq
  obtain ⟨z, hz⟩ := IsDiscreteValuationRing.exists_irreducible (completedStalk x.val)
  let H := completed_powers ν q k hi hp x
  let r := Normalization.Parameter.ofUniformizer hq H z hz
  have hl : normalizationLocalLoss ν q k hi hq hp x = r.loss := Normalization.loss_eq hq H r
  have hw : 0 < w := by unfold w; rw [he]; exact finrank_pos
  have hd := Normalization.degree_dvd_polynomial _ r H h
  rw [← he] at hd
  obtain ⟨G, hg⟩ := hd
  refine ⟨G, ?_, ?_, ?_, ?_⟩
  · have h₁ := r.polynomial_one
    rw [hg, eval_mul, eval_C, ← he, mul_comm q] at h₁
    exact mul_left_cancel₀ hw.ne' h₁
  · have h₂ := r.polynomial_derivative
    rw [hg, derivative_C_mul, eval_mul, eval_C] at h₂
    exact h₂
  · have hn := r.polynomial_degree
    rw [hg, natDegree_C_mul hw.ne'] at hn
    exact hn
  · have hfg : smithFactor r.polynomial = smithFactor G := by
      rw [hg, smithFactor_mul hw]
    rw [← hfg]
    apply atExp_injective
    funext t
    have hh := localSmith_loss k ν q hi hq hp x (t / q)
    rw [hl, ← r.factor_loss, mul_div_cancel₀ _ (by exact_mod_cast hq.ne' : (q : ℝ) ≠ 0)] at hh
    exact hh.symm

def branchDelta (x : closedPoints V) : ℕ :=
  completedDelta ν k x.val / finrank k (V.residueField x.val)

include hi hq hp in
theorem branchDelta_eq (x : closedPoints V) (h : Equiresidual k ν x) :
    finrank k (V.residueField x.val) * branchDelta k ν x = completedDelta ν k x.val := by
  obtain ⟨G, _, hg, _⟩ := split_localSmith k ν q hi hq hp x h
  exact Nat.mul_div_cancel' ⟨_, hg.symm⟩

include hi hq hp in
theorem branchDelta_pos (x : closedPoints V) (h : Equiresidual k ν x)
    (hx : completedDelta ν k x.val ≠ 0) : 0 < branchDelta k ν x := by
  have he := branchDelta_eq k ν q hi hq hp x h
  exact Nat.pos_of_ne_zero fun hz ↦ hx (by rw [← he, hz, mul_zero])

theorem split_factor (x : closedPoints V) (h : Equiresidual k ν x)
    {p e : ℕ} (hprime : p.Prime) (he : 0 < e) (heq : q = p ^ e)
    (hx : completedDelta ν k x.val ≠ 0)
    (hc : localConductor k ν hi x = 2 * branchDelta k ν x)
    (ht : p - 1 ∣ 2 * branchDelta k ν x)
    (hu : 2 * branchDelta k ν x < min (2 * q) (q + p * (p - 2))) :
    let F := smithFactor (localSmith k ν q hi hq hp x)
    IsDeltaFactor p F ∧ (q : ℚ) * F.derivative.eval 1 = (branchDelta k ν x : ℚ) := by
  intro F
  obtain ⟨G, hg, hw, hd, hf⟩ := split_localSmith k ν q hi hq hp x h
  have hn : 0 < finrank k (V.residueField x.val) := by
    have := Curves.finite_residueField k x
    exact finrank_pos
  have hv := mul_left_cancel₀ hn.ne' (hw.trans (branchDelta_eq k ν q hi hq hp x h).symm)
  have hδ := branchDelta_pos k ν q hi hq hp x h hx
  unfold F
  rw [← hf]
  refine ⟨smithFactor_isDeltaFactor hprime he hδ (hg.trans heq) hv
    (by rw [hd, hc, heq]) ht (by rwa [← heq]), ?_⟩
  have H := smithFactor_delta (F := G) (by rwa [hg])
  rwa [hg, hv] at H

end Ramification.Curve
