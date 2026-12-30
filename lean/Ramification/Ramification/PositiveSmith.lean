/-
Copyright (c) 2026 The Ramification contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Ramification contributors
-/
module

public import Ramification.SmithConstant
public import Ramification.TheoremTwoTen
public import Ramification.BranchConditions

/-! # Lemma 5.1 — strict positivity of geometric Smith factors -/

@[expose] public section
noncomputable section

open CategoryTheory MonoidalCategory AlgebraicGeometry TauCeti.AlgebraicGeometry
open AlgebraicGeometry.Scheme.Modules Curves.Modification Module IsLocalRing

universe u

namespace Ramification.Normalization.Parameter

open PowerSeries

variable {k B : Type*} [Field k] [CommRing B] [IsDomain B] [IsDiscreteValuationRing B]
  [Algebra k B] {A : Subalgebra k B} {q : ℕ} [FiniteDimensional k (B ⧸ A.toSubmodule)]
  [FiniteDimensional k (ResidueField B)] (r : Parameter A q)

/-- A quadratic Smith polynomial has a linear term. The positive defect
counts pairs summing to one, each of which contains an exponent one. -/
theorem polynomial_coeff_pos
    (he : finrank k (ResidueField B) * conductorOrder A = 2 * finrank k (B ⧸ A.toSubmodule))
    (hc : conductorOrder A < 2 * q) (i : ℕ) (hi : i ≤ r.polynomial.natDegree) :
    0 < r.polynomial.coeff i := by
  by_cases hz : i = 0
  · exact hz.symm ▸ r.polynomial_constant
  by_cases ht : i = r.polynomial.natDegree
  · rw [ht]
    exact Nat.pos_of_ne_zero (Polynomial.leadingCoeff_ne_zero.mpr
      (fun h ↦ by simpa [h] using r.polynomial_constant))
  rw [r.polynomial_degree] at hi ht
  have hm : conductorOrder A ⌈/⌉ q ≤ 2 :=
    (ceilDiv_le_iff_le_mul r.hq).mpr (by omega)
  have h₂ : conductorOrder A ⌈/⌉ q = 2 := by omega
  have h₁ : i = 1 := by omega
  subst i
  let _ := r.algebra
  have := r.finite
  obtain ⟨a, ha, ⟨s⟩⟩ := r.sorted
  have hn := (r.smith_pairs he ha s).2
  rw [h₂] at hn
  have hp := mul_pos (finrank_pos (R := k) (M := ResidueField B))
    (show 0 < q * 2 - conductorOrder A by omega)
  rw [← hn] at hp
  obtain ⟨j, hj⟩ := Finset.card_pos.mp hp
  have hj' := (Finset.mem_filter.mp hj).2
  change 0 < DVR.multiplicity r.lattice.toSubmodule 1
  rw [DVR.multiplicity_eq_count s.smith, DVR.Diagonal.exponent_smith]
  apply Finset.card_pos.mpr
  by_cases h : a j = 1
  · exact ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩⟩
  exact ⟨j.rev, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by omega⟩⟩

end Ramification.Normalization.Parameter

namespace Ramification.Curve

variable (k : Type u) [Field k] {V W : Scheme.{u}}
  [V.Over (Spec (.of k))] [V.IsCurveOver k] [IsRegular V]
  [W.Over (Spec (.of k))] [W.IsCurveOver k]
  (ν : V ⟶ W) [IsFinite ν] [IsModification ν] [ν.IsOver (Spec (.of k))]
  (q : ℕ) (hi : Function.Injective ν) (hq : 0 < q) (hp : StalkPowers ν q)

open Polynomial

variable {p : ℕ} (H : BranchConditions k ν q hi p)

include H in
theorem localSmith_coeff_pos (x : closedPoints V) (hx : completedDelta ν k x.val ≠ 0) :
    let F := smithFactor (localSmith k ν q hi hq hp x)
    ∀ i ≤ F.natDegree, 0 < F.coeff i := by
  have := Curves.closedPoint_dvr k x
  have : Module.Finite k (ResidueField (V.presheaf.stalk x.val)) :=
    Curves.finite_residueField k x
  have := (completed_spec ν k x.val (fun _ h ↦ hi h)).1
  have := Module.Finite.equiv (residueEquiv k (V.presheaf.stalk x.val)).toLinearEquiv
  obtain ⟨z, hz⟩ := IsDiscreteValuationRing.exists_irreducible (completedStalk x.val)
  let powers := completed_powers ν q k hi hp x
  let r := Normalization.Parameter.ofUniformizer hq powers z hz
  have hl : normalizationLocalLoss ν q k hi hq hp x = r.loss := Normalization.loss_eq hq powers r
  have he : smithFactor (localSmith k ν q hi hq hp x) = smithFactor r.polynomial := by
    apply atExp_injective
    funext t
    have ht := localSmith_loss k ν q hi hq hp x (t / q)
    rw [hl, ← r.factor_loss, mul_div_cancel₀ _ (by exact_mod_cast hq.ne' : (q : ℝ) ≠ 0)] at ht
    exact ht
  rw [he]
  have hd' : finrank k (V.residueField x.val) =
      finrank k (ResidueField (completedStalk x.val)) :=
    (residueEquiv k (V.presheaf.stalk x.val)).toLinearEquiv.finrank_eq
  have hc : finrank k (ResidueField (completedStalk x.val)) * localConductor k ν hi x =
      2 * completedDelta ν k x.val := by
    rw [← hd', H.conductor x hx, mul_left_comm,
      branchDelta_eq k ν q hi hq hp x (H.same x hx)]
  have hb : localConductor k ν hi x < 2 * q := by
    rw [H.conductor x hx]
    exact (lt_min_iff.mp (H.small x hx)).1
  have hu : 0 < r.polynomial.eval 1 := by
    rw [r.polynomial_one]
    exact mul_pos hq finrank_pos
  dsimp only
  intro i hi'
  rw [smithFactor_degree hu] at hi'
  rw [smithFactor_coeff]
  have := r.polynomial_coeff_pos hc hb i hi'
  positivity

include H in
theorem branchFactors_positive : ∀ F ∈ branchFactors k ν q hi hq hp,
    ∀ i ≤ F.natDegree, 0 < F.coeff i := by
  intro F hF
  obtain ⟨x, hx, _, rfl⟩ := (mem_copies _ _ _ F).mp hF
  exact localSmith_coeff_pos k ν q hi hq hp H x ((branch_mem_support k ν hi x).mp hx)

end Ramification.Curve
