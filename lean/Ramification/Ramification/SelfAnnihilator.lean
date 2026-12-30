/-
Copyright (c) 2026 The Ramification contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Ramification contributors
-/
module

public import Ramification.GorensteinColength
public import Mathlib.LinearAlgebra.Dual.Lemmas

/-! # The self-annihilating ideal of the earlier proof of Lemma 2.9 -/

@[expose] public section
noncomputable section

open Module IsLocalRing
open IsDiscreteValuationRing (exists_irreducible associated_pow_irreducible)

namespace Ramification.Normalization

variable {k B : Type*} [Field k] [CommRing B] [IsDomain B] [IsDiscreteValuationRing B]
  [Algebra k B] (A : Subalgebra k B) [FiniteDimensional k (B ⧸ A.toSubmodule)]

namespace ConductorQuotient

variable {A} {t : B} (ht : Irreducible t)

include ht in
theorem mul_mem (x : B) : t ^ conductorOrder A * x ∈ A :=
  (conductorOrder_le_pow A ht _).mp le_rfl x

def u (A : Subalgebra k B) [FiniteDimensional k (B ⧸ A.toSubmodule)] (ht : Irreducible t) : A :=
  ⟨t ^ conductorOrder A, by simpa using mul_mem (A := A) ht 1⟩

abbrev C (A : Subalgebra k B) [FiniteDimensional k (B ⧸ A.toSubmodule)] (ht : Irreducible t) :=
  A ⧸ Ideal.span {u A ht}

def scaled (A : Subalgebra k B) [FiniteDimensional k (B ⧸ A.toSubmodule)] (ht : Irreducible t) :
    B →ₗ[k] A :=
  (LinearMap.mulLeft k (t ^ conductorOrder A)).codRestrict A.toSubmodule (mul_mem ht)

def toIdeal (A : Subalgebra k B) [FiniteDimensional k (B ⧸ A.toSubmodule)] (ht : Irreducible t) :
    B →ₗ[k] C A ht :=
  (Ideal.Quotient.mkₐ k _).toLinearMap.comp (scaled A ht)

theorem toIdeal_zero (x : B) : toIdeal A ht x = 0 ↔ x ∈ A := by
  change Ideal.Quotient.mk _ (scaled A ht x) = 0 ↔ _
  rw [Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_span_singleton]
  constructor
  · rintro ⟨a, ha⟩
    have he : x = a.val := mul_left_cancel₀ (pow_ne_zero _ ht.ne_zero)
      (congrArg Subtype.val ha)
    exact he.symm ▸ a.property
  · exact fun hx ↦ ⟨⟨x, hx⟩, Subtype.ext rfl⟩

def equiv (A : Subalgebra k B) [FiniteDimensional k (B ⧸ A.toSubmodule)] (ht : Irreducible t) :
    (B ⧸ A.toSubmodule) ≃ₗ[k] LinearMap.range (toIdeal A ht) :=
  (Submodule.quotEquivOfEq _ _ (show A.toSubmodule = LinearMap.ker (toIdeal A ht)
    from by ext x; exact (toIdeal_zero ht x).symm)).trans (toIdeal A ht).quotKerEquivRange

theorem mul_toIdeal (x : A) (y : B) :
    Ideal.Quotient.mk (Ideal.span {u A ht}) x * toIdeal A ht y = toIdeal A ht (x.val * y) := by
  change Ideal.Quotient.mk _ x * Ideal.Quotient.mk _ (scaled A ht y) =
    Ideal.Quotient.mk _ (scaled A ht (x.val * y))
  rw [← map_mul]
  congr 1
  exact Subtype.ext (mul_left_comm _ _ _)

theorem mem_range (x : A) :
    Ideal.Quotient.mk (Ideal.span {u A ht}) x ∈ LinearMap.range (toIdeal A ht) ↔
      x.val ∈ maximalIdeal B ^ conductorOrder A := by
  rw [ht.maximalIdeal_eq, Ideal.span_singleton_pow, Ideal.mem_span_singleton]
  constructor
  · rintro ⟨b, hb⟩
    change Ideal.Quotient.mk _ (scaled A ht b) = Ideal.Quotient.mk _ x at hb
    rw [Ideal.Quotient.eq, Ideal.mem_span_singleton] at hb
    obtain ⟨a, ha⟩ := hb
    refine ⟨b - a.val, ?_⟩
    have he : t ^ conductorOrder A * b - x.val = t ^ conductorOrder A * a.val :=
      congrArg Subtype.val ha
    rw [mul_sub, ← he, sub_sub_cancel]
  · rintro ⟨b, hb⟩
    exact ⟨b, congrArg (Ideal.Quotient.mk _) (Subtype.ext hb.symm : scaled A ht b = x)⟩

theorem self_annihilating (z : C A ht) :
    (∀ y ∈ LinearMap.range (toIdeal A ht), z * y = 0) ↔
      z ∈ LinearMap.range (toIdeal A ht) := by
  obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective z
  rw [mem_range, conductor_iff]
  constructor
  · exact fun h y ↦ (toIdeal_zero ht _).mp ((mul_toIdeal ht x y).symm.trans (h _ ⟨y, rfl⟩))
  · rintro h _ ⟨y, rfl⟩
    rw [mul_toIdeal, toIdeal_zero]
    exact h y

end ConductorQuotient

end Ramification.Normalization
