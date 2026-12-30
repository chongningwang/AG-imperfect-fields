/-
Copyright (c) 2026 The Ramification contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Ramification contributors
-/
module

public import Ramification.SelfAnnihilator
public import Mathlib.LinearAlgebra.Dual.Lemmas

/-! # Duality for the self-annihilating ideal in the conductor quotient -/

@[expose] public section
noncomputable section

open Module IsLocalRing
open IsDiscreteValuationRing (exists_irreducible associated_pow_irreducible)

namespace Ramification.Normalization

variable {k B : Type*} [Field k] [CommRing B] [IsDomain B] [IsDiscreteValuationRing B]
  [Algebra k B] (A : Subalgebra k B) [FiniteDimensional k (B ⧸ A.toSubmodule)]

namespace ConductorQuotient

variable {A} {t : B} (ht : Irreducible t)

def idealPart (A : Subalgebra k B) [FiniteDimensional k (B ⧸ A.toSubmodule)]
    (ht : Irreducible t) : Ideal (C A ht) :=
  { LinearMap.range (toIdeal A ht) with
    smul_mem' := by
      rintro z _ ⟨b, rfl⟩
      obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective z
      exact ⟨x.val * b, (mul_toIdeal ht x b).symm⟩ }

abbrev I (A : Subalgebra k B) [FiniteDimensional k (B ⧸ A.toSubmodule)]
    (ht : Irreducible t) := LinearMap.range (toIdeal A ht)

theorem ideal_dim : finrank k (I A ht) = finrank k (B ⧸ A.toSubmodule) :=
  (equiv A ht).finrank_eq.symm

def orderMap (A : Subalgebra k B) [FiniteDimensional k (B ⧸ A.toSubmodule)]
    (ht : Irreducible t) : A →ₗ[k] C A ht ⧸ I A ht :=
  (I A ht).mkQ.comp (Ideal.Quotient.mkₐ k _).toLinearMap

theorem orderMap_surjective : Function.Surjective (orderMap A ht) :=
  (I A ht).mkQ_surjective.comp Ideal.Quotient.mk_surjective

def orderEquiv (A : Subalgebra k B) [FiniteDimensional k (B ⧸ A.toSubmodule)]
    (ht : Irreducible t) :
    (C A ht ⧸ I A ht) ≃ₗ[k]
      A.toSubmodule.map ((maximalIdeal B ^ conductorOrder A).restrictScalars k).mkQ := by
  let U := (maximalIdeal B ^ conductorOrder A).restrictScalars k
  let g := U.mkQ.comp A.toSubmodule.subtype
  have hk : LinearMap.ker (orderMap A ht) = LinearMap.ker g := by
    ext x
    change (I A ht).mkQ (Ideal.Quotient.mk _ x) = 0 ↔ U.mkQ x.val = 0
    rw [Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero,
      Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
    exact mem_range ht x
  have hr : LinearMap.range g = A.toSubmodule.map U.mkQ := by
    rw [show g = _ from rfl, LinearMap.range_comp, Submodule.range_subtype]
  exact ((orderMap A ht).quotKerEquivOfSurjective (orderMap_surjective ht)).symm.trans
    ((Submodule.quotEquivOfEq _ _ hk).trans (g.quotKerEquivRange.trans (LinearEquiv.ofEq _ _ hr)))

variable [FiniteDimensional k (ResidueField B)]

theorem finite_C : FiniteDimensional k (C A ht) := by
  have : FiniteDimensional k (I A ht) := Module.Finite.equiv (equiv A ht)
  have : FiniteDimensional k (B ⧸ (maximalIdeal B ^ conductorOrder A).restrictScalars k) :=
    finite_thickening (k := k) (B := B) _
  have : FiniteDimensional k (C A ht ⧸ I A ht) := Module.Finite.equiv (orderEquiv A ht).symm
  exact Module.Finite.of_submodule_quotient (I A ht)

theorem dim_C : finrank k (C A ht) = finrank k (ResidueField B) * conductorOrder A := by
  have := finite_C (A := A) ht
  let U := (maximalIdeal B ^ conductorOrder A).restrictScalars k
  have : FiniteDimensional k (B ⧸ U) := finite_thickening (k := k) (B := B) _
  rw [← (I A ht).finrank_quotient_add_finrank, (orderEquiv A ht).finrank_eq, ideal_dim,
    add_comm, ← conductor_dimension]
  have he := (A.toSubmodule.map U.mkQ).finrank_quotient_add_finrank
  rw [(Submodule.quotientQuotientEquivQuotient U A.toSubmodule
    (fun _ ↦ conductor_mem A)).finrank_eq] at he
  exact he

theorem perfect_duality {R : Type*} [CommRing R] [Algebra k R] (J : Submodule k R)
    (hmul : ∀ y ∈ J, ∀ z, y * z ∈ J) (hann : ∀ x, (∀ y ∈ J, x * y = 0) ↔ x ∈ J)
    (e : R ≃ₗ[k] Dual k R) (he : ∀ x y, e x y = e 1 (x * y)) :
    Nonempty ((R ⧸ J) ≃ₗ[k] Dual k J) := by
  let r := J.dualRestrict.comp e.toLinearMap
  have hr : Function.Surjective r := by
    exact (Subspace.dualRestrict_surjective (W := J)).comp e.surjective
  have hk : LinearMap.ker r = J := by
    ext x
    rw [LinearMap.mem_ker]
    change r x = 0 ↔ x ∈ J
    rw [← hann]
    constructor
    · intro hx y hy
      apply e.injective
      apply LinearMap.ext
      intro z
      have hm : y * z ∈ J := hmul y hy z
      rw [he, mul_assoc, ← he, map_zero, LinearMap.zero_apply]
      exact LinearMap.congr_fun hx ⟨_, hm⟩
    · intro hx
      apply LinearMap.ext
      intro y
      change e x y.val = 0
      rw [he, hx y.val y.property, map_zero]
  exact ⟨(Submodule.quotEquivOfEq _ _ hk.symm).trans (r.quotKerEquivOfSurjective hr)⟩

end ConductorQuotient

end Ramification.Normalization
