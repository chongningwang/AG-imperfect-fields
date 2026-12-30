/-
Copyright (c) 2026 The Curves contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Ramification contributors
-/
module

public import Curves.TateMatrix
public import TauCeti.RingTheory.Length.Determinant
public import Mathlib.LinearAlgebra.Matrix.Nonsingular
public import Mathlib.LinearAlgebra.Dimension.OrzechProperty

/-! # Local Tate divisibility for degree-p monogenic orders over a DVR -/

@[expose] public section
noncomputable section

open Module Surfaces.Red.Canonical

namespace Curves.TateLocal

variable {A B : Type*} [CommRing A] [CommRing B] [Algebra A B]
  {p : ℕ} [Fact p.Prime]

theorem span_powers_eq {y : B} (hy : ∃ a, algebraMap A B a = y ^ p) :
    Submodule.span A (Set.range fun i : Fin p ↦ y ^ i.val) =
      (Algebra.adjoin A {y}).toSubmodule := by
  refine le_antisymm (Submodule.span_le.mpr (Set.range_subset_iff.mpr fun i ↦
    Subalgebra.pow_mem _ (Algebra.subset_adjoin (Set.mem_singleton _)) _)) ?_
  intro z hz
  let v : Unit → B := fun _ ↦ y
  have h : z ∈ Algebra.adjoin A (Set.range v) := by simpa [v] using hz
  refine Submodule.span_mono ?_ (span_powers v (Fact.out : p.Prime).one_lt (fun _ ↦ hy) h)
  rintro _ ⟨i, rfl⟩
  exact ⟨i (), by simp [mon, v]⟩

variable (b : Basis (Fin p) A B)

omit [Fact p.Prime] in
theorem powers_col (y : B) :
    (powersMatrix b y).col = b.equivFun ∘ fun i : Fin p ↦ y ^ i.val := rfl

omit [Fact p.Prime] in
theorem powers_det_ne [IsDomain A] {y : B}
    (hy : LinearIndependent A (fun i : Fin p ↦ y ^ i.val)) :
    (powersMatrix b y).det ≠ 0 := by
  apply Matrix.nonsingular_iff_det_ne_zero.mp
  apply Matrix.Nonsingular.of_linearIndependent_col
  rw [powers_col]
  exact hy.map' _ b.equivFun.ker

variable [IsDomain A] [IsDiscreteValuationRing A]

theorem powers_length {y : B} (hy : ∃ a, algebraMap A B a = y ^ p)
    (hi : LinearIndependent A (fun i : Fin p ↦ y ^ i.val)) :
    length A (B ⧸ (Algebra.adjoin A {y}).toSubmodule) = Ring.ord A (powersMatrix b y).det := by
  rw [← Matrix.length_quotient_range_mulVecLin_eq_ord_det _ (powers_det_ne b hi)]
  refine (Submodule.Quotient.equiv _ _ b.equivFun ?_).length_eq
  rw [← span_powers_eq hy, Submodule.map_span, Matrix.range_mulVecLin, powers_col,
    Set.range_comp]
  rfl

theorem powers_divisibility [CharP B p] {x y : B} (hx : ∀ i, b i = x ^ i.val)
    (hp : ∃ a, algebraMap A B a = x ^ p) (hy : ∃ a, algebraMap A B a = y ^ p)
    (hi : LinearIndependent A (fun i : Fin p ↦ y ^ i.val)) :
    p - 1 ∣ 2 * (length A (B ⧸ (Algebra.adjoin A {y}).toSubmodule)).toNat := by
  obtain ⟨d, hd⟩ := det_powers b hx hp y
  have h := congrArg (Ring.ord A) hd
  simp only [Ring.ord_eq_addVal, IsDiscreteValuationRing.addVal_pow, nsmul_eq_mul] at h
  rw [powers_length b hy hi, Ring.ord_eq_addVal]
  refine ⟨(IsDiscreteValuationRing.addVal A d).toNat, ?_⟩
  simpa only [ENat.toNat_mul, ENat.toNat_natCast] using congrArg ENat.toNat h

end Curves.TateLocal
