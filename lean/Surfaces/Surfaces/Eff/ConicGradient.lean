/-
Copyright (c) 2026 The Surfaces contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Surfaces contributors
-/
module

public import Surfaces.Eff.ChosenChart
import Mathlib.Algebra.MvPolynomial.PDeriv
import TauCeti.RingTheory.Derivation.Ideal

/-! # Singular successors and the gradient of the exceptional conic -/

public section

open IsLocalRing MvPolynomial

namespace Surfaces.Eff

namespace DoublePoint

open QuadraticTransform

universe u

variable {R : Type u} [CommRing R] [IsRegularLocalRing R] {x y z f : R}

/-- A singular successor gives a closed point of the exceptional plane
where the dehomogenized conic and both its partial derivatives vanish. -/
theorem OnChart.singular_conic {B : StalkClass.{u}} (h : OnChart x f B)
    (dim : ringKrullDim R = 3) (gen : Ideal.span {x,y,z} = maximalIdeal R)
    (sq : f ∈ maximalIdeal R ^ 2) :
    let q := dehomogenize dim gen (Ideal.AssociatedGraded.mk (maximalIdeal R) 2 ⟨f, sq⟩)
    ∃ I : Ideal (Plane R), I.IsMaximal ∧ q ∈ I ^ 2 ∧ q ∈ I ∧
      ∀ j, pderiv j q ∈ I := by
  intro q
  obtain ⟨P, mx, mem, t, ht, eq, _⟩ := h
  have hx : x ∈ maximalIdeal R := gen ▸ Ideal.subset_span (by simp)
  have nz : x ≠ 0 := fun e ↦ chart_parameter hx P mem (e.symm ▸ zero_mem _)
  obtain ⟨e, _, _, _, form⟩ := exceptional_plane dim gen nz
  let J := Ideal.span {algebraMap R (Chart x) x}
  let p := e.toRingHom.comp (Ideal.Quotient.mk J)
  have sur : Function.Surjective p := e.surjective.comp Ideal.Quotient.mk_surjective
  have ker : RingHom.ker p ≤ P.asIdeal := by
    intro a ha
    have hz : a ∈ J := Ideal.Quotient.eq_zero_iff_mem.mp
      (e.injective ((RingHom.mem_ker.mp ha).trans (map_zero e).symm))
    exact (Ideal.span_singleton_le_iff_mem _).mpr mem hz
  have hq : q ∈ P.asIdeal.map p ^ 2 := by
    rw [← Ideal.map_pow, ← show p t = q from form 2 ⟨f, sq⟩ t eq]
    exact Ideal.mem_map_of_mem _ ht
  exact ⟨_, Ideal.IsMaximal.map_of_surjective_of_ker_le sur ker, hq,
    Ideal.pow_le_self (by decide : 2 ≠ 0) hq, fun j ↦ (pderiv j).apply_mem_of_mem_sq hq⟩

/-- The six coefficients are arbitrary lifts. This form keeps the binary
restriction at x = 0 separate from the three terms involving x. -/
@[expose] def quad (x y z a b c d e h : R) :=
  a * y ^ 2 + b * y * z + c * z ^ 2 + x * (d * x + e * y + h * z)

/-- The gradient at the direction (1,u,v) vanishes in the residue field
of the actual chart point. The first equation follows from Euler's identity. -/
theorem chart_gradient (dim : ringKrullDim R = 3)
    (gen : Ideal.span {x,y,z} = maximalIdeal R)
    (P : PrimeSpectrum (Chart x)) (hit : algebraMap R (Chart x) x ∈ P.asIdeal)
    {u v : Chart x} (hu : algebraMap R (Chart x) x * u = algebraMap R (Chart x) y)
    (hv : algebraMap R (Chart x) x * v = algebraMap R (Chart x) z)
    {a b c d e h : R}
    (sing : quad 1 u v (algebraMap R (Chart x) a) (algebraMap R (Chart x) b)
      (algebraMap R (Chart x) c) (algebraMap R (Chart x) d)
      (algebraMap R (Chart x) e) (algebraMap R (Chart x) h) ∈ P.asIdeal ^ 2) :
    let i := algebraMap R (Chart x)
    2 * i d + i e * u + i h * v ∈ P.asIdeal ∧
      2 * i a * u + i b * v + i e ∈ P.asIdeal ∧
      i b * u + 2 * i c * v + i h ∈ P.asIdeal := by
  intro i
  have hx : x ∈ maximalIdeal R := gen ▸ Ideal.subset_span (by simp)
  have nz : x ≠ 0 := fun r ↦ chart_parameter hx P hit (r.symm ▸ zero_mem _)
  obtain ⟨l, pc, pu, pv, _⟩ := exceptional_plane dim gen nz
  let J := Ideal.span {i x}
  let p := l.toRingHom.comp (Ideal.Quotient.mk J)
  have sur : Function.Surjective p := l.surjective.comp Ideal.Quotient.mk_surjective
  have ker : RingHom.ker p ≤ P.asIdeal := by
    intro r hr
    have hz : r ∈ J := Ideal.Quotient.eq_zero_iff_mem.mp
      (l.injective ((RingHom.mem_ker.mp hr).trans (map_zero l).symm))
    exact (Ideal.span_singleton_le_iff_mem _).mpr hit hz
  let t := quad 1 u v (i a) (i b) (i c) (i d) (i e) (i h)
  have grad (j : Fin 2) (w : Chart x) (eq : pderiv j (p t) = p w) : w ∈ P.asIdeal := by
    have hm : p t ∈ P.asIdeal.map p ^ 2 := by
      rw [← Ideal.map_pow]
      exact Ideal.mem_map_of_mem _ sing
    have m := (pderiv j).apply_mem_of_mem_sq hm
    rw [eq] at m
    exact (show (P.asIdeal.map p).comap p = P.asIdeal from
      (Ideal.comap_map_of_surjective' p sur _).trans (sup_eq_left.mpr ker)) ▸
        (show w ∈ (P.asIdeal.map p).comap p from m)
  have hc (r : R) : p (i r) = C (residue R r) := pc r
  have h₁ : p u = X 0 := pu u hu
  have h₂ : p v = X 1 := pv v hv
  have gy : 2 * i a * u + i b * v + i e ∈ P.asIdeal := by
    apply grad 0
    simp [t, quad, hc, h₁, h₂, pow_two, pderiv_X, map_ofNat]
    ring
  have gz : i b * u + 2 * i c * v + i h ∈ P.asIdeal := by
    apply grad 1
    simp [t, quad, hc, h₁, h₂, pow_two, pderiv_X, map_ofNat]
    ring
  refine ⟨?_, gy, gz⟩
  have hm : t ∈ P.asIdeal := Ideal.pow_le_self (by decide : 2 ≠ 0) sing
  convert P.asIdeal.sub_mem (P.asIdeal.sub_mem (P.asIdeal.mul_mem_left 2 hm)
    (P.asIdeal.mul_mem_left u gy)) (P.asIdeal.mul_mem_left v gz) using 1
  unfold t quad
  ring

/-- Divide an equation with lifted coefficients by the chart denominator squared. -/
theorem divide_quad {u v t : Chart x}
    (hu : algebraMap R (Chart x) x * u = algebraMap R (Chart x) y)
    (hv : algebraMap R (Chart x) x * v = algebraMap R (Chart x) z)
    {a b c d e h : R}
    (eq : algebraMap R (Chart x) (quad x y z a b c d e h) =
      algebraMap R (Chart x) x ^ 2 * t) :
    let i := algebraMap R (Chart x)
    t = quad 1 u v (i a) (i b) (i c) (i d) (i e) (i h) := by
  intro i
  have reg : IsRegular (i x) := Ideal.isRegular_algebraMap_affineBlowup
  apply (reg.pow 2).left
  change i x ^ 2 * t = i x ^ 2 * _
  rw [← eq]
  simp only [i, quad, map_add, map_mul, map_pow, ← hu, ← hv]
  ring

end DoublePoint
end Surfaces.Eff
