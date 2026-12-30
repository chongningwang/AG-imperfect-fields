/-
Copyright (c) 2026 The Surfaces contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Surfaces contributors
-/
module

public import Surfaces.Eff.StrictTransform
public import TauCeti.RingTheory.RegularLocalRing.AssociatedGraded

/-! # Specializing a chart fraction by its homogeneous numerator -/

public section

open IsLocalRing Ideal.AssociatedGraded

namespace Surfaces.Eff

namespace DoublePoint

open QuadraticTransform

variable {R B : Type*} [CommRing R] [IsLocalRing R] [IsDomain R] [CommRing B]

local notation "𝔪" => maximalIdeal R

/-- A map on the tangent cone sending the initial denominator to one
evaluates chart fractions by taking the corresponding graded piece. -/
theorem specialize_chart {x : R} (hx : x ∈ 𝔪) (nz : x ≠ 0)
    (d : (𝔪).AssociatedGraded →+* B)
    (one : d (mk 𝔪 1 ⟨x, by simpa using hx⟩) = 1) :
    let i := algebraMap R (Chart x)
    ∃ p : Chart x →+* B, ∀ (n : ℕ) (a : ↥(𝔪 ^ n)) (z : Chart x),
      i x ^ n * z = i a → p z = d (mk 𝔪 n a) := by
  intro i
  have inj : Function.Injective i := by
    intro a b e
    apply IsLocalization.injective (Localization.Away x)
      (powers_le_nonZeroDivisors_of_noZeroDivisors nz)
    exact congrArg Subtype.val e
  have xp (n : ℕ) : d (mk 𝔪 n ⟨x ^ n, Ideal.pow_mem_pow hx n⟩) = 1 := by
    induction n with
    | zero => simp
    | succ n ih =>
      have h := congrArg₂ (· * ·) ih one
      rw [← map_mul, mk_mul_mk, one_mul] at h
      simpa only [pow_succ] using h
  have rep (z : Chart x) : ∃ n : ℕ, ∃ a : ↥(𝔪 ^ n), i x ^ n * z = i a := by
    obtain ⟨n, a, ha, e⟩ := (Ideal.mem_affineBlowup_iff hx).mp z.property
    exact ⟨n, ⟨a, ha⟩, Subtype.ext e⟩
  choose k b hb using rep
  let v (z : Chart x) := d (mk 𝔪 (k z) (b z))
  have eval (n : ℕ) (a : ↥(𝔪 ^ n)) (z : Chart x) (e : i x ^ n * z = i a) :
      v z = d (mk 𝔪 n a) := by
    have prod : x ^ n * (b z : R) = (a : R) * x ^ k z := by
      apply inj
      rw [map_mul, map_mul, map_pow, map_pow, ← hb, ← e]
      ring
    have eq : (⟨x ^ n * (b z : R), Ideal.mul_mem_pow_add (Ideal.pow_mem_pow hx n)
        (b z).property⟩ : ↥(𝔪 ^ (n + k z))) =
        ⟨(a : R) * x ^ k z, Ideal.mul_mem_pow_add a.property (Ideal.pow_mem_pow hx _)⟩ :=
      Subtype.ext prod
    have h := congrArg (fun a ↦ d (mk 𝔪 (n + k z) a)) eq
    rw [← mk_mul_mk (I := 𝔪) (m := n) ⟨x ^ n, Ideal.pow_mem_pow hx n⟩ (b z),
      ← mk_mul_mk (n := k z) a ⟨x ^ k z, Ideal.pow_mem_pow hx _⟩,
      map_mul, map_mul, xp, xp, one_mul, mul_one] at h
    exact h
  have base (a : R) : v (i a) = d (algebraMap R (𝔪).AssociatedGraded a) := by
    rw [eval 0 ⟨a, (𝔪).mem_pow_zero a⟩ _ (by simp), mk_zero]
  have add (z w : Chart x) : v (z + w) = v z + v w := by
    let a : ↥(𝔪 ^ (k z + k w)) :=
      ⟨(b z : R) * x ^ k w, Ideal.mul_mem_pow_add (b z).property (Ideal.pow_mem_pow hx _)⟩
    let c : ↥(𝔪 ^ (k z + k w)) :=
      ⟨x ^ k z * (b w : R), Ideal.mul_mem_pow_add (Ideal.pow_mem_pow hx _) (b w).property⟩
    have h : i x ^ (k z + k w) * (z + w) = i ↑(a + c) := by
      simp only [a, c, Submodule.coe_add, map_add, map_mul, map_pow, ← hb, pow_add]
      ring
    rw [eval _ (a + c) _ h, map_add, map_add]
    unfold a c
    rw [← mk_mul_mk (n := k w) (b z) ⟨x ^ k w, Ideal.pow_mem_pow hx _⟩,
      ← mk_mul_mk (m := k z) ⟨x ^ k z, Ideal.pow_mem_pow hx _⟩ (b w),
      map_mul, map_mul, xp, xp, one_mul, mul_one]
  have mul (z w : Chart x) : v (z * w) = v z * v w := by
    unfold v
    rw [← map_mul, mk_mul_mk]
    apply eval
    simp only [map_mul, ← hb, pow_add]
    ring
  refine ⟨{ toFun := v, map_add' := add, map_mul' := mul,
            map_zero' := ?_, map_one' := ?_ }, eval⟩
  · simpa using base 1
  · simpa using base 0

end DoublePoint
end Surfaces.Eff
