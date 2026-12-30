/-
Copyright (c) 2026 The Ramification contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Ramification contributors
-/
module

public import Ramification.FourChart

/-! # The marked and unmarked finite charts -/

@[expose] public section
noncomputable section

open TauCeti TauCeti.Place IntermediateField

universe u

namespace Ramification.Four

variable {k : Type u} [Field k]

open Curves IsLocalRing

variable {B : Type u} [CommRing B] [Algebra k B] {t : B} {T : Finset k} {b : k}

theorem other_unit [IsLocalRing B] (hn : ¬ IsUnit (t - algebraMap k B b)) {c : k} (hc : c ≠ b) :
    IsUnit (t - algebraMap k B c) := by
  by_contra h
  have hm := (maximalIdeal B).sub_mem (show t - algebraMap k B b ∈ maximalIdeal B from hn)
    (show t - algebraMap k B c ∈ maximalIdeal B from h)
  rw [sub_sub_sub_cancel_left, ← map_sub] at hm
  exact hm ((isUnit_iff_ne_zero.mpr (sub_ne_zero.mpr hc)).map _)

variable {A : Subalgebra k B} (ha : DivisionClosed A) (hs : ∀ b : B, b ^ 2 ∈ A)

include ha hs in
theorem recover_t (hu : ∀ b ∈ T, IsUnit (t - algebraMap k B b))
    (hy : t * evalProduct T t ^ 2 ∈ A) : t ∈ A :=
  ha ((product_unit hu).pow 2) (hs _) (by rwa [mul_comm])

include ha hs in
theorem recover_cube [IsLocalRing B] (hb : b ∈ T) (hn : ¬ IsUnit (t - algebraMap k B b))
    (hy : t * evalProduct T t ^ 2 ∈ A) : (t - algebraMap k B b) ^ 3 ∈ A := by
  classical
  have hu := product_unit (t := t) (T := T.erase b)
    (fun c hc ↦ other_unit hn (Finset.mem_erase.mp hc).1)
  have he : evalProduct T t = (t - algebraMap k B b) * evalProduct (T.erase b) t :=
    (Finset.mul_prod_erase _ _ hb).symm
  have hm := A.sub_mem hy (A.mul_mem (A.algebraMap_mem b) (hs (evalProduct T t)))
  rw [← sub_mul, he, mul_pow, ← mul_assoc, ← pow_succ', mul_comm] at hm
  exact ha (hu.pow 2) (hs _) hm

theorem split_root [IsLocalRing B] [CharP B 2] {u : B} {I : Ideal B} {c : k}
    (h : u ^ 2 - u - algebraMap k B (c ^ 2 - c) ∈ I) : u ∈ constantMod k I := by
  let v := u - algebraMap k B c
  have hv : v * (1 - v) ∈ I := by
    have he : v * (1 - v) = -(u ^ 2 - u - algebraMap k B (c ^ 2 - c)) := by
      unfold v
      rw [map_sub, map_pow, mul_sub, mul_one, ← sq, sub_pow_char]
      ring
    exact he.symm ▸ I.neg_mem h
  have cancel {x y : B} (hx : IsUnit x) (hm : x * y ∈ I) : y ∈ I := by
    obtain ⟨w, hw⟩ := (hx.dvd : x ∣ 1)
    simpa only [← mul_assoc, mul_comm w x, ← hw, one_mul] using I.mul_mem_left w hm
  apply (mem_constantMod k I).mpr
  rcases isUnit_or_isUnit_one_sub_self v with h₁ | h₁
  · refine ⟨c + 1, ?_⟩
    have hm := cancel h₁ hv
    rw [map_add, map_one, show u - (algebraMap k B c + 1) = -(1 - v) by unfold v; ring]
    exact I.neg_mem hm
  · rw [mul_comm] at hv
    exact ⟨c, cancel h₁ hv⟩

theorem product_at (hb : b ∈ T) (t : B) :
    t * evalProduct T t ^ 2 ∈ Ideal.span {t - algebraMap k B b} ^ 2 := by
  apply Ideal.mul_mem_left
  exact Ideal.pow_mem_pow (Ideal.mem_span_singleton.mpr
    (Finset.dvd_prod_of_mem (fun c ↦ t - algebraMap k B c) hb)) _

end Ramification.Four
