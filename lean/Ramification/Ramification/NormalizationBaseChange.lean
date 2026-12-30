/-
Copyright (c) 2026 The Ramification contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Ramification contributors
-/
module

public import Ramification.NormalizationLoss
public import Ramification.BaseChange
public import Ramification.Tensor
public import TauCeti.RingTheory.RamificationInertia.DiscreteValuationRing

/-! # The normalization map over a splitting ring in Theorem A -/

@[expose] public section
noncomputable section

open Module IsLocalRing PowerSeries
open IsDiscreteValuationRing (addVal not_a_field)
open scoped TensorProduct

namespace Ramification.Normalization.Parameter

variable {k B : Type*} [Field k] [CommRing B] [IsDomain B] [IsDiscreteValuationRing B]
  [Algebra k B] {A : Subalgebra k B} {q : ℕ} (p : Parameter A q)
  (S : Type*) [CommRing S] [Algebra B S]

/-- Power series act on the splitting ring through the upper valuation ring. -/
abbrev extension : Algebra k⟦X⟧ S :=
  ((algebraMap B S).comp p.eval.toRingHom).toAlgebra

variable [FaithfulSMul B S] [FiniteDimensional k (B ⧸ A.toSubmodule)]

/-- The map N in Theorem A. -/
def baseChange :
    letI := p.algebra
    letI := p.extension S
    (S ⊗[k⟦X⟧] p.lattice.toSubmodule) →ₗ[S] (S ⊗[k⟦X⟧] B) :=
  letI := p.algebra
  letI := p.extension S
  p.lattice.toSubmodule.subtype.baseChange S

omit [FiniteDimensional k (B ⧸ A.toSubmodule)] in
private theorem injective :
    letI := p.extension S
    Function.Injective (algebraMap k⟦X⟧ S) := by
  let _ := p.algebra
  have := parameter_torsionFree k p.ht p.he
  exact (FaithfulSMul.algebraMap_injective B S).comp
    (isTorsionFree_iff_algebraMap_injective.mp this)

theorem baseChange_injective [IsDomain S] : Function.Injective (p.baseChange S) := by
  let _ := p.algebra
  let _ := p.extension S
  have : IsTorsionFree k⟦X⟧ S := isTorsionFree_iff_algebraMap_injective.mpr (p.injective S)
  exact Flat.lTensor_preserves_injective_linearMap (M := S) _ (Submodule.subtype_injective _)

variable [IsDomain S] [IsDiscreteValuationRing S] [IsLocalHom (algebraMap B S)]
  [FiniteDimensional k (ResidueField B)]

/-- The image of the series variable has order q times the relative index, so
normalizing by the index recovers the original normalization loss. -/
theorem loss_baseChange :
    letI := p.algebra
    letI := p.extension S
    haveI := p.finite
    haveI := p.free_rank.1
    DVR.scaledLoss (p.baseChange S) ((maximalIdeal S).ramificationIdx B : ℝ)⁻¹ = p.loss := by
  let _ := p.algebra
  let _ := p.extension S
  have := p.finite
  have := p.free_rank.1
  have he := Ideal.ramificationIdx_pos_of_isDedekindDomain' (maximalIdeal S) (not_a_field B)
  funext x
  refine DVR.scaledLoss_baseChange S p.lattice.toSubmodule.subtype (p.injective S)
    irreducible_X ?_ x
  change ((addVal S (algebraMap B S (p.eval X))).toNat : ℝ) * _ = _
  rw [p.he, TauCeti.IsDiscreteValuationRing.addVal_algebraMap, p.ht.addVal_pow,
    nsmul_eq_mul, ← Nat.cast_mul, ENat.toNat_natCast, Nat.cast_mul, mul_comm _ (q : ℝ),
    mul_assoc, mul_inv_cancel₀ (by exact_mod_cast he.ne'), mul_one]

variable {M N : Type*} [AddCommGroup M] [Module S M] [AddCommGroup N] [Module S N]
  [Free S N] [Module.Finite S N] (D : M →ₗ[S] N)

/-- The tensor loss splits into the normalized loss of the first factor and the
intrinsic normalization contribution. -/
theorem loss_tensor (hD : 0 < finrank S (LinearMap.range D)) :
    letI := p.algebra
    letI := p.extension S
    haveI := p.finite
    haveI := p.free_rank.1
    let c := ((maximalIdeal S).ramificationIdx B : ℝ)⁻¹
    DVR.scaledLoss (TensorProduct.map D (p.baseChange S)) c =
      DVR.scaledLoss D c + p.loss := by
  let _ := p.algebra
  let _ := p.extension S
  have := p.finite
  obtain ⟨_, _, _, hr⟩ := p.free_rank
  have hn : p.baseChange S ≠ 0 := by
    have hp : 0 < finrank S (LinearMap.range (p.baseChange S)) := by
      rw [LinearMap.finrank_range_of_inj (p.baseChange_injective S), finrank_baseChange, hr]
      exact Nat.mul_pos p.hq finrank_pos
    intro h
    rw [h, LinearMap.range_zero, finrank_bot] at hp
    exact (lt_irrefl _ hp)
  rw [← p.loss_baseChange S]
  funext x
  exact DVR.loss_tensor D (p.baseChange S) hD hn _

end Ramification.Normalization.Parameter
