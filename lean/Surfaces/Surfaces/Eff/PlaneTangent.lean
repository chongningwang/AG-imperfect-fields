/-
Copyright (c) 2026 The Surfaces contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Surfaces contributors
-/
module

public import Surfaces.Eff.BranchDoubleLine
import Mathlib.Algebra.MvPolynomial.PDeriv
import TauCeti.RingTheory.Derivation.Ideal

/-! # Tangent tests for a cubic on the exceptional line -/

public section

open IsLocalRing

namespace Surfaces.Eff
namespace DoublePoint

open QuadraticTransform

universe u

open MvPolynomial

variable {R : Type u} [CommRing R] [IsRegularLocalRing R] {x y z : R}

private theorem test {C : Type u} [CommRing C] {F : Type u} [Field F]
    (p : C →+* MvPolynomial (Fin 2) F) (sur : Function.Surjective p)
    (P : Ideal C) [P.IsPrime] (ker : RingHom.ker p ≤ P)
    (j : Fin 2) {a b w : C} (ha : p a = 0) (hb : b ∈ P)
    (db : pderiv j (p b) = 0) {r : C} (dr : pderiv j (p w) = p r)
    (T : Type u) [CommRing T] [Algebra C T] [IsLocalization.AtPrime T P]
    [IsLocalRing T] (hw : algebraMap C T w ∈
      Ideal.span {algebraMap C T a, algebraMap C T b} ⊔ maximalIdeal T ^ 2) :
    algebraMap C T r ∈ maximalIdeal T := by
  let I := Ideal.span {a,b} ⊔ P ^ 2
  have mem : algebraMap C T w ∈ I.map (algebraMap C T) := by
    simpa only [I, Ideal.map_sup, Ideal.map_span, Set.image_pair, Ideal.map_pow,
      IsLocalization.AtPrime.map_eq_maximalIdeal P T] using hw
  obtain ⟨s, hs, he⟩ := (IsLocalization.algebraMap_mem_map_algebraMap_iff
    P.primeCompl T I w).mp mem
  obtain ⟨l, hl, m, hm, eq⟩ := Submodule.mem_sup.mp he
  obtain ⟨d, e, rfl⟩ := Ideal.mem_span_pair.mp hl
  let J := P.map p
  have back : J.comap p = P :=
    (Ideal.comap_map_of_surjective' p sur _).trans (sup_eq_left.mpr ker)
  have pull {c : C} (h : p c ∈ J) : c ∈ P := back ▸ (show c ∈ J.comap p from h)
  have bm : p b ∈ J := Ideal.mem_map_of_mem _ hb
  have mm : p m ∈ J ^ 2 := by rw [← Ideal.map_pow]; exact Ideal.mem_map_of_mem _ hm
  have h : p (s * w) = p e * p b + p m := by rw [← eq]; simp [ha]
  have pm : p w ∈ J := by
    have sw : s * w ∈ P := pull (by
      rw [h]; exact add_mem (J.mul_mem_left _ bm) (Ideal.pow_le_self (by decide : 2 ≠ 0) mm))
    exact Ideal.mem_map_of_mem _ ((Ideal.IsPrime.mem_or_mem inferInstance sw).resolve_left hs)
  apply (IsLocalization.AtPrime.to_map_mem_maximal_iff T P r).mpr
  refine (Ideal.IsPrime.mem_or_mem (I := P) inferInstance (x := s) (y := r) ?_).resolve_left hs
  apply pull
  rw [map_mul]
  rw [map_mul] at h
  have dh := congrArg (pderiv j) h
  simp only [map_add, Derivation.leibniz, smul_eq_mul, db, dr, mul_zero, zero_add] at dh
  rw [eq_sub_of_add_eq dh]
  exact sub_mem (add_mem (J.mul_mem_right _ bm) ((pderiv j).apply_mem_of_mem_sq mm))
    (J.mul_mem_right _ pm)

set_option synthInstance.maxHeartbeats 120000 in
-- The chart localization has several competing algebra and scalar instances.
set_option maxHeartbeats 1200000 in
theorem tangent_tests (dim : ringKrullDim R = 3)
    (gen : Ideal.span {x,y,z} = maximalIdeal R)
    (P : PrimeSpectrum (Chart x)) (hit : algebraMap R (Chart x) x ∈ P.asIdeal)
    {u v : Chart x} (hu : algebraMap R (Chart x) x * u = algebraMap R (Chart x) y)
    (hv : algebraMap R (Chart x) x * v = algebraMap R (Chart x) z)
    (vm : v ∈ P.asIdeal) :
    let T := Localization.AtPrime P.asIdeal
    let l := algebraMap (Chart x) T
    let g := l.comp (algebraMap R (Chart x))
    l v ∉ Ideal.span {g x} ⊔ maximalIdeal T ^ 2 ∧
      ∀ a b c d : R, g a + g b * l u + g c * l u ^ 2 + g d * l u ^ 3 ∈
        Ideal.span {g x,l v} ⊔ maximalIdeal T ^ 2 →
        g b + 2 * g c * l u + 3 * g d * l u ^ 2 ∈ maximalIdeal T := by
  intro T L g
  have hx : x ∈ maximalIdeal R := gen ▸ Ideal.subset_span (by simp)
  have nz : x ≠ 0 := fun r ↦ chart_parameter hx P hit (r.symm ▸ zero_mem _)
  obtain ⟨l, pc, pu, pv, _⟩ := exceptional_plane dim gen nz
  let i := algebraMap R (Chart x)
  let J := Ideal.span {i x}
  let p := l.toRingHom.comp (Ideal.Quotient.mk J)
  have sur : Function.Surjective p := l.surjective.comp Ideal.Quotient.mk_surjective
  have ker : RingHom.ker p ≤ P.asIdeal := by
    intro r hr
    have hz : r ∈ J := Ideal.Quotient.eq_zero_iff_mem.mp
      (l.injective ((RingHom.mem_ker.mp hr).trans (map_zero l).symm))
    exact (Ideal.span_singleton_le_iff_mem _).mpr hit hz
  have hc (r : R) : p (i r) = C (residue R r) := pc r
  have h₁ : p u = X 0 := pu u hu
  have h₂ : p v = X 1 := pv v hv
  have zero : p (i x) = 0 := by
    rw [hc, show residue R x = 0 from (residue_eq_zero_iff x).mpr hx, map_zero]
  constructor
  · intro bad
    have h := test p sur P.asIdeal ker 1 zero hit (by rw [zero, map_zero])
      (w := v) (r := 1) (by simp [h₂, pderiv_X]) T (by simpa [i, g, L] using bad)
    rw [map_one] at h
    exact (maximalIdeal.isMaximal T).ne_top ((Ideal.eq_top_iff_one _).mpr h)
  · intro a b c d h
    have r := test p sur P.asIdeal ker 0 zero vm (by simp [h₂, pderiv_X])
      (w := i a + i b * u + i c * u ^ 2 + i d * u ^ 3)
      (r := i b + 2 * i c * u + 3 * i d * u ^ 2) (by
        simp [hc, h₁, pow_succ, pderiv_X, map_ofNat]
        ring) T (by simpa only [map_add, map_mul, map_pow, i, g, L, RingHom.comp_apply] using h)
    simpa only [map_add, map_mul, map_pow, map_ofNat, i, g, L, RingHom.comp_apply] using r

end DoublePoint
end Surfaces.Eff
