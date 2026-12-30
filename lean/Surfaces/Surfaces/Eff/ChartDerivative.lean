/-
Copyright (c) 2026 The Surfaces contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Surfaces contributors
-/
module

public import Surfaces.Eff.QuadraticTransform
public import TauCeti.RingTheory.Derivation.Localization

/-! # Absolute derivatives on the charts of a point blowup -/

public section

open IsLocalRing TauCeti.Localization

namespace Surfaces.Eff

namespace DoublePoint

abbrev Absolute (A : Type*) [CommRing A] := Derivation ℤ A A

variable {R : Type*} [CommRing R]

/-- The inverse image of the absolute Jacobian ideal in the ambient ring. -/
@[expose] def jacobian (f : R) : Ideal R :=
  Ideal.span (insert f (Set.range fun D : Derivation ℤ R R ↦ D f))

theorem equation_mem (f : R) : f ∈ jacobian f :=
  Ideal.subset_span (Set.mem_insert _ _)

theorem derivative_mem (f : R) (D : Derivation ℤ R R) : D f ∈ jacobian f :=
  Ideal.subset_span (Set.mem_insert_of_mem _ (Set.mem_range_self D))

theorem jacobian_le {I : Ideal R} {f : R} (h : f ∈ I ^ 2) : jacobian f ≤ I := by
  apply Ideal.span_le.mpr
  rintro _ (rfl | ⟨D, rfl⟩)
  · exact Ideal.pow_le_self (by decide : 2 ≠ 0) h
  · exact D.apply_mem_of_mem_sq h

private def ofAdd (e : R →+ R) (h : ∀ a b, e (a * b) = a * e b + b * e a) :
    Derivation ℤ R R :=
  Derivation.mk' e.toIntLinearMap h

/-- Scaling by the denominator makes the extended derivation preserve the chart. -/
theorem chart_derivation (I : Ideal R) (x : R) (D : Derivation ℤ R R) :
    let C := I.affineBlowup x (Localization.Away x)
    ∃ E : Absolute C, ∀ a, E (algebraMap R C a) =
      algebraMap R C x * algebraMap R C (D a) := by
  intro C
  let L := Localization.Away x
  let g := algebraMap R L
  let d : Derivation ℤ L L :=
    ((Algebra.linearMap R L).compDer D).extendOfIsLocalization (Submonoid.powers x)
  have ext (a : R) : d (g a) = g (D a) :=
    Derivation.extendOfIsLocalization_algebraMap _ _ _
  have stable (a : L) (ha : a ∈ C) : g x * d a ∈ C := by
    unfold C at ha
    rw [Ideal.affineBlowup_def] at ha
    induction ha using Algebra.adjoin_induction with
    | mem a ha =>
      obtain ⟨i, hi, rfl⟩ := ha
      have eq : g x * (divBy i x : L) = g i := algebraMap_mul_divBy i x
      have h := congrArg d eq
      rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul, ext, ext] at h
      rw [eq_sub_of_add_eq h]
      exact C.sub_mem (C.algebraMap_mem _) (C.mul_mem
        (Ideal.divBy_mem_affineBlowup hi) (C.algebraMap_mem _))
    | algebraMap a =>
      rw [ext]
      exact C.mul_mem (C.algebraMap_mem _) (C.algebraMap_mem _)
    | add a b _ _ ha hb =>
      rw [map_add, mul_add]
      exact C.add_mem ha hb
    | mul a b ha hb da db =>
      rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul, mul_add, mul_left_comm (g x) a,
        mul_left_comm (g x) b]
      rw [← Ideal.affineBlowup_def] at ha hb
      exact C.add_mem (C.mul_mem ha db) (C.mul_mem hb da)
  refine ⟨ofAdd (R := C) {
      toFun := fun a ↦ ⟨g x * d a.val, stable _ a.property⟩
      map_zero' := by ext; simp
      map_add' := by intros; ext; simp [mul_add] } ?_, ?_⟩
  · intro a b
    apply Subtype.ext
    change g x * d (a.val * b.val) = a.val * (g x * d b.val) + b.val * (g x * d a.val)
    rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul, mul_add, mul_left_comm (g x) a.val,
      mul_left_comm (g x) b.val]
  · intro a
    apply Subtype.ext
    exact congrArg (g x * ·) (ext a)


variable {S : Type*} [CommRing S]

/-- Every absolute derivation extends after multiplication by the chart denominator. -/
@[expose] def Scales (g : R →+* S) (x : R) : Prop :=
  ∀ D : Absolute R, ∃ E : Absolute S, ∀ a, E (g a) = g x * g (D a)

theorem Scales.localize {g : R →+* S} {x : R} (h : Scales g x)
    (M : Submonoid S) (T : Type*) [CommRing T] [Algebra S T] [IsLocalization M T] :
    Scales ((algebraMap S T).comp g) x := by
  intro D
  obtain ⟨E, ext⟩ := h D
  let d : Absolute T := ((Algebra.linearMap S T).compDer E).extendOfIsLocalization M
  refine ⟨d, fun a ↦ ?_⟩
  have e : d (algebraMap S T (g a)) = algebraMap S T (E (g a)) :=
    Derivation.extendOfIsLocalization_algebraMap _ _ _
  rw [ext, map_mul] at e
  exact e

theorem scales_chart [IsLocalRing R] (x : R) (p : PrimeSpectrum (QuadraticTransform.Chart x)) :
    let C := QuadraticTransform.Chart x
    Scales (S := Localization.AtPrime p.asIdeal)
      ((algebraMap C (Localization.AtPrime p.asIdeal)).comp (algebraMap R C)) x := by
  intro C
  have h : Scales (S := C) (algebraMap R C) x := chart_derivation (maximalIdeal R) x
  exact h.localize p.asIdeal.primeCompl (Localization.AtPrime p.asIdeal)

/-- The total transform of the ambient Jacobian ideal has an exceptional factor. -/
theorem Scales.jacobian_map_le [IsDomain S] {g : R →+* S} {x f : R} {f' : S}
    (h : Scales g x) (nz : g x ≠ 0) (eq : g f = g x ^ 2 * f') :
    (jacobian f).map g ≤ Ideal.span {g x} * jacobian f' := by
  apply Ideal.map_le_iff_le_comap.mpr
  apply Ideal.span_le.mpr
  rintro _ (rfl | ⟨D, rfl⟩)
  · apply Ideal.mem_comap.mpr
    rw [eq, pow_two, mul_assoc]
    exact Ideal.mem_span_singleton_mul.mpr
      ⟨_, (jacobian f').mul_mem_left _ (equation_mem f'), rfl⟩
  obtain ⟨E, ext⟩ := h D
  have deriv := ext f
  rw [eq, pow_two, Derivation.leibniz, Derivation.leibniz, ext x] at deriv
  simp only [smul_eq_mul] at deriv
  apply Ideal.mem_comap.mpr
  refine Ideal.mem_span_singleton_mul.mpr
    ⟨E f' + (2 * g (D x)) * f', (jacobian f').add_mem (derivative_mem f' E)
      ((jacobian f').mul_mem_left _ (equation_mem f')), ?_⟩
  apply mul_left_cancel₀ nz
  rw [← deriv]
  ring

/-- The power bound drops without passing to quotient rings. -/
theorem Scales.drop [IsDomain S] {g : R →+* S} {x f : R} {f' : S}
    (h : Scales g x) (nz : g x ≠ 0) (eq : g f = g x ^ 2 * f') {n : ℕ}
    (pow : x ^ (n + 1) ∈ jacobian f) : g x ^ n ∈ jacobian f' := by
  have m := h.jacobian_map_le nz eq (Ideal.mem_map_of_mem g pow)
  rw [map_pow, pow_succ', Ideal.mem_span_singleton_mul] at m
  obtain ⟨z, hz, e⟩ := m
  exact mul_left_cancel₀ nz e ▸ hz

universe u

/-- A finite sequence of transforms with fixed denominator and singular endpoint.
The exponent bound uses only the indicated chart identities. -/
inductive Tail : {A : Type u} → [CommRing A] → A → A → ℕ → Prop
  | stop {A : Type u} [CommRing A] [IsLocalRing A] (x f : A)
      (bad : f ∈ maximalIdeal A ^ 2) : Tail x f 0
  | step {A B : Type u} [CommRing A] [CommRing B] [IsDomain B]
      {x f : A} {f' : B} {n : ℕ} (g : A →+* B) (scale : Scales g x)
      (nz : g x ≠ 0) (eq : g f = g x ^ 2 * f') (next : Tail (g x) f' n) :
      Tail x f (n + 1)

/-- At length n, the nth power of the denominator is still outside the Jacobian. -/
theorem Tail.notMem {x f : R} {n : ℕ} (t : Tail x f n) : x ^ n ∉ jacobian f := by
  induction t with
  | stop x f bad =>
    intro m
    rw [pow_zero] at m
    exact (mem_maximalIdeal _).mp (jacobian_le bad m) isUnit_one
  | step g scale nz eq _ ih => exact fun m ↦ ih (scale.drop nz eq m)

theorem Tail.length_lt {x f : R} {n N : ℕ} (t : Tail x f n)
    (bound : x ^ N ∈ jacobian f) : n < N := by
  by_contra! le
  exact t.notMem ((jacobian f).mem_of_dvd (pow_dvd_pow x le) bound)

/-- A power of the denominator in the Jacobian rules out arbitrarily long tails. -/
theorem no_persistent_tail {x f : R} (h : x ∈ (jacobian f).radical) :
    ¬ ∀ n, Tail x f n := by
  obtain ⟨n, hn⟩ := h
  exact fun tower ↦ (tower n).notMem hn

end DoublePoint

end Surfaces.Eff
