/-
Copyright (c) 2026 The Ramification contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Ramification contributors
-/
module

public import Ramification.LayerConstant

/-! # The weighted normalization loss at one point of a layer -/

@[expose] public section
noncomputable section

open Module IsLocalRing PowerSeries

namespace Ramification.Normalization

variable {k B E : Type*} [Field k] [CommRing B] [IsDomain B] [IsDiscreteValuationRing B]
  [Algebra k B] [AddCommGroup E] [Module B E] [Module k E] [IsScalarTower k B E]
  {A : Subalgebra k B} {q : ℕ}

namespace Layer

variable (G : Layer A E) (p : Parameter A q)

variable [FiniteDimensional k (B ⧸ A.toSubmodule)]
  [FiniteDimensional k (ResidueField B)] [Free B E] [Module.Finite B E] [Nontrivial E]

omit [Nontrivial E] in
theorem polynomial_derivative :
    (G.polynomial p).derivative.eval 1 = finrank k (E ⧸ G.toSubmodule) := by
  let _ := action (E := E) p
  have := towerK (E := E) p
  obtain ⟨_, _, _, hs⟩ := G.free_rank p
  obtain ⟨a, _, ⟨s⟩⟩ := DVR.Diagonal.exists_sorted (G.lattice p) hs
  exact s.hilbert_derivative.trans (dimension k (E ⧸ G.lattice p)).symm

def loss : ℝ → ℝ :=
  letI := action (E := E) p
  haveI := (G.free_rank p).1
  haveI := (G.free_rank p).2.1
  DVR.scaledLoss (G.lattice p).subtype q

omit [IsScalarTower k B E] [Nontrivial E] in
theorem loss_apply (x : ℝ) :
    G.loss p x = -Real.log (atExp (smithFactor (G.polynomial p)) (q * x)) := by
  let _ := action (E := E) p
  unfold loss DVR.scaledLoss DVR.loss DVR.weightedRank
  rw [Submodule.range_subtype, smithFactor_atExp]
  rfl

omit [Nontrivial E] in
theorem loss_eq (p' : Parameter A q) : G.loss p = G.loss p' := by
  funext x
  rw [G.loss_apply, G.loss_apply, G.polynomial_eq p']

omit [IsScalarTower k B E] in
theorem factor_loss (x : ℝ) :
    atExp (smithFactor (G.polynomial p)) (q * x) = Real.exp (-G.loss p x) := by
  let _ := action (E := E) p
  obtain ⟨_, _, hr, hs⟩ := G.free_rank p
  have h := DVR.weightedRank_pos (G.lattice p).subtype (by
    rw [Submodule.range_subtype, hs, hr]
    exact Nat.mul_pos (Nat.mul_pos p.hq finrank_pos) finrank_pos) (q * x)
  rw [DVR.weightedRank, Submodule.range_subtype] at h
  rw [G.loss_apply, neg_neg, Real.exp_log]
  rw [smithFactor_atExp]
  exact div_pos h (Nat.cast_pos.mpr (G.polynomial_one_pos p))

def weighted (x : ℝ) : ℝ :=
  ((finrank k (ResidueField B) * finrank B E : ℕ) : ℝ) * G.loss p x

theorem weighted_slope :
    HasDerivAt (G.weighted p) (finrank k (E ⧸ G.toSubmodule) : ℝ) 0 := by
  let _ := action (E := E) p
  have := towerK (E := E) p
  obtain ⟨_, _, hr, hs⟩ := G.free_rank p
  let U := G.lattice p
  have hu : finrank k⟦X⟧ (LinearMap.range U.subtype) =
      q * finrank k (ResidueField B) * finrank B E := by
    rw [Submodule.range_subtype, hs, hr]
  have hp : 0 < finrank k⟦X⟧ (LinearMap.range U.subtype) := by
    rw [hu]
    exact Nat.mul_pos (Nat.mul_pos p.hq finrank_pos) finrank_pos
  have hl := DVR.length_eq_rank_mul_deriv U.subtype hp
  rw [hu, Submodule.range_subtype, G.torsion p, Submodule.topEquiv.length_eq,
    ← dimension k, Nat.cast_mul, Nat.cast_mul] at hl
  have h : HasDerivAt (DVR.loss U.subtype) (deriv (DVR.loss U.subtype) 0) ((q : ℝ) * 0) := by
    rw [mul_zero]
    exact (DVR.loss_analytic U.subtype hp 0).differentiableAt.hasDerivAt
  have hq : HasDerivAt (fun x : ℝ ↦ (q : ℝ) * x) (q : ℝ) 0 := by
    simpa using (hasDerivAt_id' (0 : ℝ)).const_mul (q : ℝ)
  refine ((h.comp 0 hq).const_mul
    ((finrank k (ResidueField B) * finrank B E : ℕ) : ℝ)).congr_deriv ?_
  change _ = (finrank k (E ⧸ U) : ℝ)
  rw [hl, Nat.cast_mul]
  ring

end Layer

end Ramification.Normalization
