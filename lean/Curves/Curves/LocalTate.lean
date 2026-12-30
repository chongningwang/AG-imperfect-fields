/-
Copyright (c) 2026 The Curves contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Ramification contributors
-/
module

public import Curves.ResidueCancellation

/-! # Local Tate divisibility for normalization after extending constants -/

@[expose] public section
noncomputable section

open Module IsLocalRing

universe u

namespace Curves.TateLocal

theorem lift_basis {K B M : Type*} [Field K] [AddCommGroup B] [Module K B]
    [AddCommGroup M] [Module K M] [FiniteDimensional K M]
    (π : B →ₗ[K] M) (hπ : Function.Surjective π) :
    ∃ v : Fin (finrank K M) → B, (∀ c : Fin (finrank K M) → K,
      π (∑ i, c i • v i) = 0 → c = 0) ∧
      ∀ z : B, ∃ c : Fin (finrank K M) → K, π (z - ∑ i, c i • v i) = 0 := by
  let b := finBasis K M
  choose v hv using fun i ↦ hπ (b i)
  refine ⟨v, fun c hc ↦ ?_, fun z ↦ ⟨b.equivFun (π z), ?_⟩⟩
  · simp only [map_sum, map_smul, hv] at hc
    exact funext (Fintype.linearIndependent_iff.mp b.linearIndependent c hc)
  · simp only [map_sub, map_sum, map_smul, hv, Basis.equivFun_apply, b.sum_repr, sub_self]

variable {k K D B : Type u} [Field k] [Field K] [Algebra k K]
  [CommRing D] [CommRing B] [Algebra k D] [Algebra D B] [Algebra K B] [Algebra k B]
  [IsScalarTower k D B] [IsScalarTower k K B] [IsDomain B] [FaithfulSMul D B]
  [IsDomain D] [IsDiscreteValuationRing D] [ValuationRing B] [IsLocalHom (algebraMap D B)]
  {p : ℕ} [Fact p.Prime] [CharP k p] [IsPurelyInseparable k K]
  (t : TensorEmbedding k K D B)
  {q : ℕ} (hq : 0 < q) (hpow : ∀ z : B, ∃ a, algebraMap D B a = z ^ q)
  (hd : ∃ a : D, a ≠ 0 ∧ ∀ z : B, a • z ∈ order D B (⊤ : IntermediateField k K))

include t hd hq hpow in
theorem finite_comparison {M : Type u} [AddCommGroup M] [Module K M] [FiniteDimensional K M]
    (π : B →ₗ[K] M) (hπ : Function.Surjective π)
    (hk : ∀ z, z ∈ order D B (⊤ : IntermediateField k K) ↔ π z = 0) :
    ∃ (E : IntermediateField k K) (_ : FiniteDimensional k E) (m : ℕ),
      m * finrank k (ResidueField D) = finrank K M * finrank k E ∧ p - 1 ∣ 2 * m := by
  obtain ⟨v, hi, hs⟩ := lift_basis π hπ
  obtain ⟨s, hv⟩ := finite_family_saturation v hd
  let E := IntermediateField.adjoin k (s : Set K)
  have hf : FiniteDimensional k E := IntermediateField.finiteDimensional_adjoin
    (fun _ _ ↦ Algebra.IsIntegral.isIntegral _)
  refine ⟨E, hf, _, ?_, finite_order_divisibility t hq hpow hd s⟩
  have he := descended_length t E hv (fun c h ↦ hi c ((hk _).mp h))
    (fun z ↦ by obtain ⟨c, hc⟩ := hs z; exact ⟨c, (hk _).mpr hc⟩)
    (order_denominator t E hq hpow hd)
  rwa [Fintype.card_fin] at he

variable (A : Type u) [CommRing A] [IsLocalRing A] [Algebra D A] [Algebra A B]
  [Algebra k A] [Algebra K A] [IsScalarTower k K A]
  [IsScalarTower k D A] [IsLocalHom (algebraMap D A)] [IsScalarTower K A B]
  [FiniteDimensional k (ResidueField D)] [FiniteDimensional K (ResidueField A)]
  [FiniteDimensional K (B ⧸ (1 : Submodule A B))]

include t hd hq hpow in
theorem local_tate {e : ℕ} (hp : ∀ z : A, ∃ a, algebraMap D A a = z ^ p ^ e)
    (hk : ∀ z, z ∈ order D B (⊤ : IntermediateField k K) ↔ z ∈ (1 : Submodule A B)) :
    p - 1 ∣ 2 * (length A (B ⧸ (1 : Submodule A B))).toNat := by
  let π := (1 : Submodule A B).mkQ.restrictScalars K
  obtain ⟨E, hf, m, he, hm⟩ := finite_comparison t hq hpow hd (p := p) π
    (Submodule.mkQ_surjective (1 : Submodule A B))
    (fun z ↦ (hk z).trans (Submodule.Quotient.mk_eq_zero (1 : Submodule A B)).symm)
  rw [TauCeti.finrank_eq_length_mul_finrank_residueField K A] at he
  exact residue_cancel k K D A hp E he hm

end Curves.TateLocal
