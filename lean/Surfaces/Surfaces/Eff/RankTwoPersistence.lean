/-
Copyright (c) 2026 The Surfaces contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Surfaces contributors
-/
module

public import Surfaces.Eff.RadicalPoint

/-! # Persistence of the rank-two case along a branch -/

public section

open IsLocalRing

namespace Surfaces.Eff

universe u

open QuadraticTransform DoublePoint

variable {k : Type u} [Field k] [Infinite k] {A B : StalkClass.{u}}
    {R : Type u} [CommRing R] [IsRegularLocalRing R] {x y z f a b c d : R}

/-- Only the radical direction can give a singular child. In particular
the remaining diagonal coefficient must vanish in the residue field. -/
theorem DoublePointStep.forced_chart (step : DoublePointStep k B A)
    (dim : ringKrullDim R = 3) (parent : A = Quot.mk _ (.of (Hypersurface f)))
    (gen : Ideal.span {x,y,z} = maximalIdeal R)
    (det : IsUnit (det₂ a b c)) (eq : f = quad x y z a b c d 0 0) :
    OnChart x f B ∧ d ∈ maximalIdeal R := by
  have side : ¬ OnChart z f B := by
    have flip : Ideal.span {x,z,y} = maximalIdeal R := by
      rw [← gen]
      congr 1
      ext
      simp
      tauto
    have det' : IsUnit (det₂ c b a) := by
      rwa [show det₂ c b a = det₂ a b c by unfold det₂; ring]
    exact exclude_side dim flip det' (d := d) (by rw [eq]; unfold quad; ring)
  have chart := (step.charts dim parent gen).resolve_right
    (not_or.mpr ⟨exclude_side dim gen det eq, side⟩)
  refine ⟨chart, ?_⟩
  obtain ⟨P, _, hit, t, ht, et, _⟩ := chart
  obtain ⟨u, v, hu, hv, _⟩ := chart_ratios gen
  exact (radical_point dim gen det eq P hit hu hv ht et).2.2

private theorem transverse_map {C T : Type u} [CommRing C] [CommRing T] [IsLocalRing T]
    (l : C →+* T) {r u v a b c d t : C}
    (gen : Ideal.span {l r, l u, l v} = maximalIdeal T)
    (param : l r ∉ maximalIdeal T ^ 2) (det : IsUnit (det₂ a b c))
    (sq : l t ∈ maximalIdeal T ^ 2) (dv : d ∈ Ideal.span {r})
    (et : t = quad 1 u v a b c d 0 0) : Transverse (l r) (l t) := by
  obtain ⟨w, hw⟩ := Ideal.mem_span_singleton.mp dv
  apply transverse_of_remainder gen param (map_det₂ l det) sq (r := l w)
  rw [et, hw]
  simp only [quad, zero_mul, add_zero, mul_one, one_mul, map_add, map_mul, map_pow]

private theorem lift_transverse {C : Type u} [CommRing C] (P : PrimeSpectrum C)
    {r u v t a b c d : C} (origin : Ideal.span {r,u,v} = P.asIdeal)
    (ht : t ∈ P.asIdeal ^ 2) (det : IsUnit (det₂ a b c))
    (dv : d ∈ Ideal.span {r}) (dt : t = quad 1 u v a b c d 0 0) :
    let T := Localization.AtPrime P.asIdeal
    let l := algebraMap C T
    l r ∉ maximalIdeal T ^ 2 → Transverse (l r) (l t) := by
  intro T l param'
  have gen' : Ideal.span {l r, l u, l v} = maximalIdeal T := by
    have he := congrArg (Ideal.map l) origin
    rw [Ideal.map_span, Set.image_insert_eq, Set.image_pair] at he
    exact he.trans (IsLocalization.AtPrime.map_eq_maximalIdeal P.asIdeal T)
  have sq : l t ∈ maximalIdeal T ^ 2 := by
    rw [← IsLocalization.AtPrime.map_eq_maximalIdeal P.asIdeal T, ← Ideal.map_pow]
    exact Ideal.mem_map_of_mem l ht
  exact transverse_map l gen' param' det sq dv dt

/-- The same nondegenerate binary restriction survives division. The
image of the old denominator works again in the new presentation. -/
theorem DoublePointStep.persist (step : DoublePointStep k B A)
    (dim : ringKrullDim R = 3) (parent : A = Quot.mk _ (.of (Hypersurface f)))
    (tr : Transverse x f) :
    ∃ P : PrimeSpectrum (Chart x),
      let T := Localization.AtPrime P.asIdeal
      let i := (algebraMap (Chart x) T).comp (algebraMap R (Chart x))
      IsRegularLocalRing T ∧ ringKrullDim T = 3 ∧ x ≠ 0 ∧
        ∃ t : T, i f = i x ^ 2 * t ∧ B = Quot.mk _ (.of (Hypersurface t)) ∧
          Transverse (i x) t := by
  obtain ⟨y, z, a, b, c, d, gen, det, eq⟩ := tr
  obtain ⟨chart, md⟩ := step.forced_chart dim parent gen det eq
  obtain ⟨P, mx, hit, t, ht, et, child⟩ := chart
  have hx : x ∈ maximalIdeal R := gen ▸ Ideal.subset_span (by simp)
  have param := chart_parameter hx P hit
  obtain ⟨reg, three, _, param'⟩ := DoublePoint.regular_chart dim hx param P mx hit
  obtain ⟨u, v, hu, hv, mono⟩ := chart_ratios gen
  obtain ⟨mu, mv, _⟩ := radical_point dim gen det eq P hit hu hv ht et
  let T := Localization.AtPrime P.asIdeal
  let j := algebraMap R (Chart x)
  let l := algebraMap (Chart x) T
  have dv : j d ∈ Ideal.span {j x} := by
    rw [← show (maximalIdeal R).map j = Ideal.span {j x} from
      Ideal.map_algebraMap_affineBlowup (S := Localization.Away x) hx]
    exact Ideal.mem_map_of_mem _ md
  refine ⟨P, reg, three, fun h ↦ param (h.symm ▸ zero_mem _), l t, ?_, child, ?_⟩
  · change l (j f) = l (j x) ^ 2 * l t
    rw [← map_pow, ← map_mul]
    exact congrArg l et
  rw [eq] at et
  have dt : t = quad 1 u v (j a) (j b) (j c) (j d) 0 0 := by
    simpa only [map_zero] using divide_quad hu hv et
  exact lift_transverse P (chart_origin hx P hit mono mu mv) ht (map_det₂ j det) dv dt param'

namespace DoublePoint

/-- A branch starting with a nondegenerate binary restriction gives
fixed-denominator tails of every finite length. -/
theorem Transverse.tails (n : ℕ) (s : ℕ → StalkClass.{u})
    (steps : ∀ j, DoublePointStep k (s (j + 1)) (s j))
    (dim : ringKrullDim R = 3) (parent : s 0 = Quot.mk _ (.of (Hypersurface f)))
    (tr : Transverse x f) : Tail x f n := by
  induction n generalizing R s with
  | zero => exact .stop _ _ ((steps 0).parent_order dim parent).1
  | succ n ih =>
    obtain ⟨P, reg, three, nz, t, eq, child, tr'⟩ := (steps 0).persist dim parent tr
    exact Tail.chart nz P eq (ih (fun j ↦ s (j + 1)) (fun j ↦ steps (j + 1)) three child tr')

/-- K4. A starting equation with the K3 bound has no nondegenerate
binary restriction on an infinite branch. -/
theorem no_transverse (s : ℕ → StalkClass.{u})
    (steps : ∀ j, DoublePointStep k (s (j + 1)) (s j))
    (dim : ringKrullDim R = 3) (parent : s 0 = Quot.mk _ (.of (Hypersurface f)))
    (bound : ∃ N : ℕ, ∀ r ∈ maximalIdeal R, ∀ n, Tail r f n → n < N) :
    ¬ Transverse x f := by
  intro tr
  obtain ⟨N, h⟩ := bound
  have tail := tr.tails N s steps dim parent
  obtain ⟨y, z, _, _, _, _, gen, _⟩ := tr
  exact (lt_irrefl N) (h x (gen ▸ Ideal.subset_span (by simp)) N tail)

end DoublePoint
end Surfaces.Eff
