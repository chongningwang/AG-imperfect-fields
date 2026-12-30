/-
Copyright (c) 2026 The Curves contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Ramification contributors
-/
module

public import Curves.LocalTate
public import Curves.CompletedQuotient

/-! # Local Tate divisibility for a tensor product embedded in a DVR -/

@[expose] public section
noncomputable section

open Module IsLocalRing
open scoped TensorProduct

universe u

namespace Curves.TateLocal

variable (D A B : Type u) [CommRing D] [CommRing A] [CommRing B]
  [Algebra D A] [Algebra A B] [Algebra D B] [IsScalarTower D A B]

theorem denominator_of_colength [IsDomain D] [IsDiscreteValuationRing D]
    [IsLocalRing A] [IsNoetherianRing A] [IsLocalHom (algebraMap D A)]
    [Module.Finite A (B ⧸ (1 : Submodule A B))] [IsArtinian A (B ⧸ (1 : Submodule A B))] :
    ∃ a : D, a ≠ 0 ∧ ∀ z : B, a • z ∈ (1 : Submodule A B) := by
  let S : Submodule A B := 1
  obtain ⟨n, hn⟩ := Modification.maximalIdeal_pow_kills A (B ⧸ S)
  obtain ⟨a, ha⟩ := IsDiscreteValuationRing.exists_irreducible D
  refine ⟨a ^ n, pow_ne_zero n ha.ne_zero, fun z ↦ ?_⟩
  have hm : algebraMap D A a ∈ maximalIdeal A := by
    rw [mem_maximalIdeal, mem_nonunits_iff, isUnit_map_iff]
    exact ha.not_isUnit
  have he := Submodule.smul_mem_smul (Ideal.pow_mem_pow hm n)
    (show S.mkQ z ∈ (⊤ : Submodule A (B ⧸ S)) from trivial)
  rw [hn, Submodule.mem_bot, ← map_smul, ← map_pow, algebraMap_smul] at he
  exact (Submodule.Quotient.mk_eq_zero S).mp he

theorem composite_powers {q : ℕ}
    (h : ∀ z : A, ∃ d, algebraMap D A d = z ^ q)
    (h' : ∀ z : B, ∃ a, algebraMap A B a = z ^ q) (z : B) :
    ∃ d, algebraMap D B d = z ^ (q * q) := by
  obtain ⟨a, ha⟩ := h' z
  obtain ⟨d, hd⟩ := h a
  exact ⟨d, by rw [IsScalarTower.algebraMap_apply D A B, hd, map_pow, ha, pow_mul]⟩

variable {D A B} {k K : Type u} [Field k] [Field K] [Algebra k K] [Algebra k D]
  [Algebra K A] [Algebra K B] [IsScalarTower K A B]
  (w : K ⊗[k] D ≃ₐ[K] A) (hw : ∀ d, w (1 ⊗ₜ[k] d) = algebraMap D A d)

include hw in
theorem tensor_pure (x : K) (d : D) :
    w (x ⊗ₜ[k] d) = (algebraMap D A d) * algebraMap K A x := by
  rw [← hw, mul_comm, ← Algebra.smul_def, ← map_smul, TensorProduct.smul_tmul', smul_eq_mul,
    mul_one]

include hw in
theorem tensor_range (z : B) :
    z ∈ order D B (⊤ : IntermediateField k K) ↔ z ∈ (1 : Submodule A B) := by
  rw [Submodule.mem_one]
  constructor
  · intro hz
    change z ∈ (order D B (⊤ : IntermediateField k K)).toSubmodule at hz
    rw [order_span] at hz
    induction hz using Submodule.span_induction with
    | mem b hb =>
      obtain ⟨x, _, rfl⟩ := hb
      exact ⟨_, (IsScalarTower.algebraMap_apply K A B x).symm⟩
    | zero => exact ⟨0, map_zero _⟩
    | add _ _ _ _ h₁ h₂ =>
      obtain ⟨a, rfl⟩ := h₁
      obtain ⟨b, rfl⟩ := h₂
      exact ⟨a + b, map_add _ _ _⟩
    | smul d _ _ h =>
      obtain ⟨a, rfl⟩ := h
      exact ⟨algebraMap D A d * a, by
        rw [map_mul, Algebra.smul_def, IsScalarTower.algebraMap_apply D A B]⟩
  · rintro ⟨a, rfl⟩
    obtain ⟨u, rfl⟩ := w.surjective a
    induction u using TensorProduct.inductionOn with
    | add _ _ hu hv => rw [map_add, map_add]; exact Subalgebra.add_mem _ hu hv
    | tmul x d =>
      rw [tensor_pure w hw, map_mul, ← IsScalarTower.algebraMap_apply D A B,
        ← IsScalarTower.algebraMap_apply K A B]
      exact Subalgebra.mul_mem _ (Subalgebra.algebraMap_mem _ _) (order_constant D B (by trivial))

variable [Algebra k A] [IsScalarTower k K A] [Algebra k B] [IsScalarTower k K B] [FaithfulSMul A B]

include hw in
def tensorEmbedding : TensorEmbedding k K D B where
  map := ((Algebra.linearMap A B).restrictScalars K).restrictScalars k |>.comp
    (w.toLinearMap.restrictScalars k)
  inj := (FaithfulSMul.algebraMap_injective A B).comp w.injective
  pure x d := by
    change algebraMap A B (w _) = _
    rw [tensor_pure w hw, map_mul, Algebra.smul_def, IsScalarTower.algebraMap_apply D A B,
      IsScalarTower.algebraMap_apply K A B]

variable [IsDomain D] [IsDiscreteValuationRing D] [IsDomain B] [ValuationRing B]
  [IsLocalRing A] [IsNoetherianRing A] [IsLocalHom (algebraMap D A)]
  [IsLocalHom (algebraMap D B)] [FaithfulSMul D B] [IsScalarTower k D B] [IsScalarTower k D A]
  [FiniteDimensional k (ResidueField D)] [FiniteDimensional K (ResidueField A)]
  [FiniteDimensional K (B ⧸ (1 : Submodule A B))]
  {p e : ℕ} [Fact p.Prime] [CharP k p] [IsPurelyInseparable k K]

include hw in
theorem tensor_tate
    (ha : ∀ z : A, ∃ d, algebraMap D A d = z ^ p ^ e)
    (hb : ∀ z : B, ∃ a, algebraMap A B a = z ^ p ^ e) :
    p - 1 ∣ 2 * (length A (B ⧸ (1 : Submodule A B))).toNat := by
  let M := B ⧸ (1 : Submodule A B)
  have : Module.Finite A M := Module.Finite.of_restrictScalars_finite K _ _
  have : IsArtinian A M := isArtinian_of_tower K inferInstance
  obtain ⟨a, hn, hd⟩ := denominator_of_colength D A B
  have hq := pow_pos (Fact.out : p.Prime).pos e
  exact local_tate (tensorEmbedding (B := B) w hw) (mul_pos hq hq) (composite_powers D A B ha hb)
    ⟨a, hn, fun z ↦ (tensor_range w hw (a • z)).mpr (hd z)⟩ A ha (tensor_range w hw)

end Curves.TateLocal
