/-
Copyright (c) 2026 The Ramification contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Ramification contributors
-/
module

public import Ramification.SelfDuality
public import Curves.PerfectProduct
public import Mathlib.LinearAlgebra.Dual.Lemmas

/-! # The earlier manuscript's self-annihilator proof of the length formula -/

@[expose] public section
noncomputable section

open Module IsLocalRing
open IsDiscreteValuationRing (exists_irreducible associated_pow_irreducible)

namespace Ramification.Normalization

variable {k B : Type*} [Field k] [CommRing B] [IsDomain B] [IsDiscreteValuationRing B]
  [Algebra k B] (A : Subalgebra k B) [FiniteDimensional k (B ⧸ A.toSubmodule)]

namespace ConductorQuotient

variable {A} {t : B} (ht : Irreducible t)

abbrev PerfectProduct (k R : Type*) [Field k] [CommRing R] [Algebra k R] : Prop :=
  Curves.PerfectProduct k R

theorem perfect_of_functional {R : Type*} [CommRing R] [Algebra k R] [FiniteDimensional k R]
    (l : Dual k R) (hl : ∀ x, (∀ y, l (x * y) = 0) → x = 0) : PerfectProduct k R :=
  Curves.PerfectProduct.of_functional l hl

variable [FiniteDimensional k (ResidueField B)]

theorem colength_of_perfect (h : PerfectProduct k (C A ht)) :
    finrank k (ResidueField B) * conductorOrder A = 2 * finrank k (B ⧸ A.toSubmodule) := by
  obtain ⟨e, he⟩ := h
  have := finite_C (A := A) ht
  have hm : ∀ y ∈ I A ht, ∀ z, y * z ∈ I A ht :=
    fun _ hy z ↦ Ideal.mul_mem_right z (idealPart A ht) hy
  obtain ⟨d⟩ := perfect_duality (I A ht) hm (self_annihilating ht) e he
  rw [← dim_C (A := A) ht, ← (I A ht).finrank_quotient_add_finrank, d.finrank_eq,
    Subspace.dual_finrank_eq, ideal_dim, two_mul]

theorem perfect_of_parameter_form {f : Dual k B} (hf : ParameterForm A (t ^ conductorOrder A) f) :
    PerfectProduct k (C A ht) := by
  have := finite_C (A := A) ht
  let U := (Ideal.span {u A ht}).restrictScalars k
  have hle : U ≤ LinearMap.ker (f.comp A.toSubmodule.subtype) := by
    intro x hx
    obtain ⟨a, rfl⟩ := Ideal.mem_span_singleton.mp (show x ∈ Ideal.span {u A ht} from hx)
    exact hf.1 _ a.property
  let l : Dual k (C A ht) := U.liftQ _ hle
  apply perfect_of_functional l
  intro x hx
  obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective x
  have h0 (b : A) : f (a.val * b.val) = 0 := hx (Ideal.Quotient.mk _ b)
  obtain ⟨b, hb, he⟩ := hf.2 a.val a.property fun y hy ↦ h0 ⟨y, hy⟩
  exact Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_span_singleton.mpr
    ⟨⟨b, hb⟩, Subtype.ext he⟩)

private theorem perfect_of_zero {R : Type*} [CommRing R] [Algebra k R] [FiniteDimensional k R]
      (h : finrank k R = 0) : PerfectProduct k R := by
    have : Subsingleton R := finrank_zero_iff.mp h
    exact perfect_of_functional 0 fun _ _ ↦ Subsingleton.elim _ _

theorem perfect_iff_colength : PerfectProduct k (C A ht) ↔
    finrank k (ResidueField B) * conductorOrder A = 2 * finrank k (B ⧸ A.toSubmodule) := by
  refine ⟨colength_of_perfect ht, fun he ↦ ?_⟩
  by_cases h : conductorOrder A = 0
  · have := finite_C (A := A) ht
    exact perfect_of_zero (R := C A ht) (by rw [dim_C, h, mul_zero])
  obtain ⟨f, hf⟩ := exists_parameter_form A he _ (pow_ne_zero (conductorOrder A) ht.ne_zero)
    (fun hu ↦ ht.not_isUnit (isUnit_of_dvd_unit (dvd_pow_self _ h) hu))
  exact perfect_of_parameter_form ht hf

theorem gorenstein_iff_perfect {q : ℕ} (p : Parameter A q) :
    (letI := p.algebra; DVR.IsGorenstein p.lattice) ↔ PerfectProduct k (C A ht) :=
  p.gorenstein_iff_colength.trans (perfect_iff_colength ht).symm

end ConductorQuotient

end Ramification.Normalization
