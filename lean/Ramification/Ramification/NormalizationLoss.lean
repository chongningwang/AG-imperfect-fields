/-
Copyright (c) 2026 The Ramification contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Ramification contributors
-/
module

public import Ramification.Normalization
public import Ramification.Vanishing

/-! # Intrinsic normalization loss and its initial slope (Lemma 2.8) -/

@[expose] public section
noncomputable section

open Module IsLocalRing PowerSeries

namespace Ramification.Normalization

variable {k B : Type*} [Field k] [CommRing B] [IsDomain B] [IsDiscreteValuationRing B]
  [Algebra k B] {A : Subalgebra k B} {q : ℕ} [FiniteDimensional k (B ⧸ A.toSubmodule)]
  [FiniteDimensional k (ResidueField B)]

namespace Parameter

variable (p : Parameter A q)

/-- The polynomial recording the Smith exponents with multiplicity, including zeros. -/
def polynomial : Polynomial ℕ :=
  letI := p.algebra
  haveI := p.finite
  haveI := p.free_rank.1
  DVR.hilbertPolynomial p.lattice.toSubmodule

/-- Lemma 2.8. The entire multiset of Smith exponents is independent of the parameter. -/
theorem polynomial_eq (p' : Parameter A q) : p.polynomial = p'.polynomial := by
  ext n
  exact (p.multiplicity_eq n).trans (p'.multiplicity_eq n).symm

/-- The valuation on B assigns the power series variable the value q. -/
def loss : ℝ → ℝ :=
  letI := p.algebra
  haveI := p.finite
  haveI := p.free_rank.1
  DVR.scaledLoss p.lattice.toSubmodule.subtype q

theorem loss_apply (x : ℝ) :
    p.loss x = -Real.log (p.polynomial.eval₂ (Nat.castRingHom ℝ) (Real.exp (-(q * x))) /
      ((p.polynomial.eval 1 : ℕ) : ℝ)) := by
  let _ := p.algebra
  unfold loss DVR.scaledLoss DVR.loss DVR.weightedRank
  rw [Submodule.range_subtype]
  rfl

theorem loss_eq (p' : Parameter A q) : p.loss = p'.loss := by
  funext x
  rw [p.loss_apply, p'.loss_apply, p.polynomial_eq p']

/-- The derivative of the scaled loss is the normalization colength divided by
the residue degree. -/
theorem hasDerivAt_loss :
    HasDerivAt p.loss ((finrank k (B ⧸ A.toSubmodule) : ℝ) / finrank k (ResidueField B)) 0 := by
  let _ := p.algebra
  have := p.tower
  have := p.finite
  have := p.free_rank.1
  let U := p.lattice.toSubmodule
  have hd : 0 < finrank k (ResidueField B) := finrank_pos
  have hr : finrank k⟦X⟧ (LinearMap.range U.subtype) = q * finrank k (ResidueField B) := by
    rw [Submodule.range_subtype]
    exact p.free_rank.2.2.2
  have hp : 0 < finrank k⟦X⟧ (LinearMap.range U.subtype) := hr.symm ▸ Nat.mul_pos p.hq hd
  have hl := DVR.length_eq_rank_mul_deriv U.subtype hp
  rw [hr, Submodule.range_subtype, p.torsion, Submodule.topEquiv.length_eq,
    ← dimension k, Nat.cast_mul] at hl
  have h : HasDerivAt (DVR.loss U.subtype) (deriv (DVR.loss U.subtype) 0) ((q : ℝ) * 0) := by
    rw [mul_zero]
    exact (DVR.loss_analytic U.subtype hp 0).differentiableAt.hasDerivAt
  have hq : HasDerivAt (fun x : ℝ ↦ (q : ℝ) * x) (q : ℝ) 0 := by
    simpa using (hasDerivAt_id' (0 : ℝ)).const_mul (q : ℝ)
  refine (h.comp 0 hq).congr_deriv ?_
  apply (eq_div_iff (by exact_mod_cast hd.ne' : (finrank k (ResidueField B) : ℝ) ≠ 0)).mpr
  change _ = (finrank k (B ⧸ U) : ℝ)
  rw [hl]
  ring

/-- The weighted initial slope in Lemma 2.8. -/
theorem weighted_slope :
    (finrank k (ResidueField B) : ℝ) * deriv p.loss 0 = finrank k (B ⧸ A.toSubmodule) := by
  rw [p.hasDerivAt_loss.deriv, mul_div_cancel₀ _ (by exact_mod_cast
    (finrank_pos (R := k) (M := ResidueField B)).ne')]

/-- Vanishing at every parameter is equivalent to vanishing of the colength. -/
theorem loss_eq_zero_iff :
    p.loss = 0 ↔ finrank k (B ⧸ A.toSubmodule) = 0 := by
  constructor
  · intro h
    have hs := p.weighted_slope
    rw [h] at hs
    simpa using hs.symm
  · intro h
    let _ := p.algebra
    have := p.finite
    have := p.free_rank.1
    let U := p.lattice.toSubmodule
    have : Subsingleton (B ⧸ LinearMap.range U.subtype) := by
      rw [Submodule.range_subtype]
      exact (finrank_zero_iff (R := k) (M := B ⧸ A.toSubmodule)).mp h
    have := Free.of_subsingleton k⟦X⟧ (B ⧸ LinearMap.range U.subtype)
    funext x
    exact DVR.loss_eq_zero_of_free_coker U.subtype ((q : ℝ) * x)

end Parameter

variable [IsAdicComplete (maximalIdeal B) B] (hq : 0 < q) (ha : ∀ b : B, b ^ q ∈ A)

/-- The normalization loss, with a uniformizer chosen internally. -/
def loss : ℝ → ℝ :=
  let h := IsDiscreteValuationRing.exists_irreducible B
  (Parameter.ofUniformizer hq ha h.choose h.choose_spec).loss

/-- Every choice of uniformizer and evaluation computes the intrinsic loss. -/
theorem loss_eq (p : Parameter A q) : loss hq ha = p.loss :=
  Parameter.loss_eq _ p

/-- Lemma 2.8, in the form needed to sum over the normalization. -/
theorem hasDerivAt_loss :
    HasDerivAt (loss hq ha) ((finrank k (B ⧸ A.toSubmodule) : ℝ) / finrank k (ResidueField B)) 0 :=
  Parameter.hasDerivAt_loss _

theorem weighted_slope :
    (finrank k (ResidueField B) : ℝ) * deriv (loss hq ha) 0 = finrank k (B ⧸ A.toSubmodule) :=
  Parameter.weighted_slope _

theorem loss_eq_zero_iff :
    loss hq ha = 0 ↔ finrank k (B ⧸ A.toSubmodule) = 0 :=
  Parameter.loss_eq_zero_iff _

end Ramification.Normalization
