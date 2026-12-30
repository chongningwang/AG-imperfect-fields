/-
Copyright (c) 2026 The Surfaces contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Surfaces contributors
-/
module

public import Surfaces.Eff.FixedChart
import TauCeti.RingTheory.RegularLocalRing.AssociatedGraded

/-! # Strict transforms of quadratic hypersurfaces on point blowup charts -/

public section

open IsLocalRing

namespace Surfaces.Eff

namespace DoublePoint

open QuadraticTransform

variable {S A : Type*} [CommRing S] [CommRing A]

/-- Division by an equation of order two lowers the required order by two. -/
theorem cancel_order_two [IsRegularLocalRing S] {f b : S}
    (sq : f ∈ maximalIdeal S ^ 2) (quad : f ∉ maximalIdeal S ^ 3)
    (n : ℕ) (h : f * b ∈ maximalIdeal S ^ (2 + n)) : b ∈ maximalIdeal S ^ n := by
  induction n with
  | zero => simp
  | succ n ih =>
    have prev := ih (Ideal.pow_le_pow_right (Nat.le_succ (2 + n)) h)
    by_contra bad
    exact TauCeti.IsRegularLocalRing.mul_notMem_maximalIdeal_pow_succ sq quad prev bad h

section

variable [IsLocalRing S] {x : S}

private theorem numerator (hx : x ∈ maximalIdeal S) (z : Chart x) :
    ∃ n : ℕ, ∃ a ∈ maximalIdeal S ^ n,
      algebraMap S (Chart x) x ^ n * z = algebraMap S (Chart x) a := by
  obtain ⟨n, a, ha, e⟩ := (Ideal.mem_affineBlowup_iff hx).mp z.property
  exact ⟨n, a, ha, Subtype.ext e⟩

private theorem fraction (hx : x ∈ maximalIdeal S) {n : ℕ} {a : S}
    (ha : a ∈ maximalIdeal S ^ n) :
    ∃ z : Chart x, algebraMap S (Chart x) a = algebraMap S (Chart x) x ^ n * z := by
  let i := algebraMap S (Chart x)
  have mem := Ideal.mem_map_of_mem i ha
  have eq : (maximalIdeal S).map i = Ideal.span {i x} :=
    Ideal.map_algebraMap_affineBlowup (S := Localization.Away x) hx
  rw [Ideal.map_pow, eq, Ideal.span_singleton_pow, Ideal.mem_span_singleton] at mem
  exact mem

private theorem cancel_chart (x : S) (n : ℕ) :
    IsLeftRegular (algebraMap S (Chart x) x ^ n) := by
  have h : IsRegular (algebraMap S (Chart x) x) := Ideal.isRegular_algebraMap_affineBlowup
  exact (h.pow n).left

variable [IsLocalRing A]

/-- A local quotient induces a surjection on corresponding blowup charts. -/
theorem chart_surjection (g : S →+* A) (surj : Function.Surjective g)
    (hx : x ∈ maximalIdeal S) :
    ∃ p : Chart x →+* Chart (g x), Function.Surjective p ∧
      ∀ a, p (algebraMap S (Chart x) a) = algebraMap A (Chart (g x)) (g a) := by
  let i := algebraMap S (Chart x)
  let j := algebraMap A (Chart (g x))
  let _ := (j.comp g).toAlgebra
  have mx := map_maximalIdeal_of_surjective g surj
  have mem : g x ∈ maximalIdeal A := mx ▸ Ideal.mem_map_of_mem g hx
  have le : (maximalIdeal S).map (algebraMap S (Chart (g x))) ≤
      Ideal.span {algebraMap S (Chart (g x)) x} := by
    change (maximalIdeal S).map (j.comp g) ≤ Ideal.span {j (g x)}
    rw [← Ideal.map_map, mx]
    exact (Ideal.map_algebraMap_affineBlowup (S := Localization.Away (g x)) mem).le
  have reg : IsLeftRegular (j (g x)) :=
    (show IsRegular (j (g x)) from Ideal.isRegular_algebraMap_affineBlowup).left
  let p := Ideal.affineBlowupLift (maximalIdeal S) x (Localization.Away x) le reg
  have comm (a : S) : p (i a) = j (g a) := p.commutes a
  refine ⟨p.toRingHom, ?_, comm⟩
  intro z
  obtain ⟨n, a, ha, e⟩ := numerator mem z
  rw [← mx, ← Ideal.map_pow, Ideal.mem_map_iff_of_surjective g surj] at ha
  obtain ⟨b, hb, rfl⟩ := ha
  obtain ⟨w, hw⟩ := fraction hx hb
  refine ⟨w, ?_⟩
  change p w = z
  apply cancel_chart (g x) n
  change j (g x) ^ n * p w = j (g x) ^ n * z
  rw [e, ← comm, ← comm, hw, map_mul, map_pow]

end

variable [IsRegularLocalRing S] [IsLocalRing A] [IsDomain A] {x f : S}

/-- The divided equation stays nonzero on the exceptional fibre.
The denominator has order one, so multiplying by its nth power raises
the order of the original equation by exactly n. -/
theorem transform_not_divisible (hx : x ∈ maximalIdeal S) (param : x ∉ maximalIdeal S ^ 2)
    (sq : f ∈ maximalIdeal S ^ 2) (quad : f ∉ maximalIdeal S ^ 3)
    {t : Chart x} (eq : algebraMap S (Chart x) f = algebraMap S (Chart x) x ^ 2 * t) :
    t ∉ Ideal.span {algebraMap S (Chart x) x} := by
  let i := algebraMap S (Chart x)
  have nz : x ≠ 0 := fun e ↦ param (e.symm ▸ zero_mem _)
  have inj : Function.Injective i := by
    intro a b h
    apply IsLocalization.injective (Localization.Away x)
      (powers_le_nonZeroDivisors_of_noZeroDivisors nz)
    exact congrArg Subtype.val h
  have order (n : ℕ) : x ^ n ∉ maximalIdeal S ^ (n + 1) := by
    induction n with
    | zero =>
      rw [pow_zero, zero_add, pow_one]
      exact (Ideal.ne_top_iff_one _).mp (Ideal.IsPrime.ne_top inferInstance)
    | succ n ih =>
      rw [pow_succ x]
      exact TauCeti.IsRegularLocalRing.mul_notMem_maximalIdeal_pow_succ
        (Ideal.pow_mem_pow hx n) ih (show x ∈ maximalIdeal S ^ 1 by simpa using hx) param
  intro mem
  obtain ⟨w, hw⟩ := Ideal.mem_span_singleton.mp mem
  obtain ⟨n, a, ha, he⟩ := numerator hx w
  have rel : x ^ n * f = x ^ 3 * a := by
    apply inj
    rw [map_mul, map_mul, map_pow, map_pow, eq, hw, ← he]
    ring
  apply TauCeti.IsRegularLocalRing.mul_notMem_maximalIdeal_pow_succ
    (Ideal.pow_mem_pow hx n) (order n) sq quad
  rw [rel, show n + 2 + 1 = 3 + n by omega, pow_add]
  exact Ideal.mul_mem_mul (Ideal.pow_mem_pow hx 3) ha

/-- The kernel on charts is generated by the strict transform. Clearing
two extra powers of the denominator avoids a low-degree case split. -/
theorem chart_kernel (g : S →+* A) (ker : RingHom.ker g = Ideal.span {f})
    (hx : x ∈ maximalIdeal S) (nz : g x ≠ 0)
    (sq : f ∈ maximalIdeal S ^ 2) (quad : f ∉ maximalIdeal S ^ 3)
    (p : Chart x →+* Chart (g x))
    (comm : ∀ a, p (algebraMap S (Chart x) a) = algebraMap A (Chart (g x)) (g a))
    {t : Chart x} (eq : algebraMap S (Chart x) f = algebraMap S (Chart x) x ^ 2 * t) :
    RingHom.ker p = Ideal.span {t} := by
  let i := algebraMap S (Chart x)
  let j := algebraMap A (Chart (g x))
  have inj : Function.Injective j := by
    intro a b e
    apply IsLocalization.injective (Localization.Away (g x))
      (powers_le_nonZeroDivisors_of_noZeroDivisors nz)
    exact congrArg Subtype.val e
  apply le_antisymm
  · intro z hz
    obtain ⟨n, a, ha, e⟩ := numerator hx z
    have zero : g a = 0 := by
      apply inj
      rw [map_zero, show j (g a) = _ from (comm a).symm, ← e, map_mul,
        RingHom.mem_ker.mp hz, mul_zero]
    have mem : x ^ 2 * a ∈ Ideal.span {f} := by
      rw [← ker, RingHom.mem_ker, map_mul, zero, mul_zero]
    obtain ⟨b, hb⟩ := Ideal.mem_span_singleton.mp mem
    have order := cancel_order_two sq quad (b := b) n (by
      rw [← hb, pow_add]
      exact Ideal.mul_mem_mul (Ideal.pow_mem_pow hx 2) ha)
    obtain ⟨w, hw⟩ := fraction hx order
    refine Ideal.mem_span_singleton.mpr ⟨w, ?_⟩
    apply cancel_chart x (2 + n)
    change i x ^ (2 + n) * z = i x ^ (2 + n) * (t * w)
    calc
      _ = i (x ^ 2 * a) := by rw [pow_add, mul_assoc, e, map_mul, map_pow]
      _ = i (f * b) := congrArg i hb
      _ = _ := by rw [map_mul, eq, hw, pow_add]; ring
  · rw [Ideal.span_singleton_le_iff_mem, RingHom.mem_ker]
    have zero : g f = 0 := RingHom.mem_ker.mp (ker.symm ▸ Ideal.mem_span_singleton_self f)
    apply cancel_chart (g x) 2
    dsimp only
    rw [mul_zero, ← comm, ← map_pow, ← map_mul, ← eq, comm, zero, map_zero]

/-- The surface chart is the ambient chart modulo the divided equation,
compatibly with the original local quotient. -/
theorem chart_quotient (g : S →+* A) (surj : Function.Surjective g)
    (ker : RingHom.ker g = Ideal.span {f}) (hx : x ∈ maximalIdeal S) (nz : g x ≠ 0)
    (sq : f ∈ maximalIdeal S ^ 2) (quad : f ∉ maximalIdeal S ^ 3) :
    let i := algebraMap S (Chart x)
    ∃ t : Chart x, i f = i x ^ 2 * t ∧
      ∃ e : (Chart x ⧸ Ideal.span {t}) ≃+* Chart (g x),
        ∀ a, e (Ideal.Quotient.mk _ (i a)) = algebraMap A (Chart (g x)) (g a) := by
  intro i
  obtain ⟨p, onto, comm⟩ := chart_surjection g surj hx
  obtain ⟨t, eq⟩ := chart_equation hx sq
  have h := chart_kernel g ker hx nz sq quad p comm eq
  refine ⟨t, eq, ?_⟩
  rw [← h]
  exact ⟨RingHom.quotientKerEquivOfSurjective onto, comm⟩

end DoublePoint
end Surfaces.Eff
