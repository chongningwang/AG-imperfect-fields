/-
Copyright (c) 2026 The Curves contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Ramification contributors
-/
module

public import Curves.HeightOne.Dual
public import TauCeti.AlgebraicGeometry.WeilDivisor.Scheme.EulerCharacteristic

/-! # Divisibility of the relative canonical class for maps of height one -/

@[expose] public section
noncomputable section

open AlgebraicGeometry TauCeti.AlgebraicGeometry
open Surfaces.Red Surfaces.Red.Canonical SchemeWeilDivisor WeilDivisor

universe u

namespace Curves.HeightOne

variable {E L ι : Type*} [Field E] [Field L] [Algebra E L] [Fintype ι] {p : ℕ}

omit [Fintype ι] in
theorem generates_field {x : ι → L} (gen : Algebra.adjoin E (Set.range x) = ⊤) :
    Generates E ⊤ x := by
  unfold Generates
  rw [Subring.coe_top, Set.univ_inter, ← Algebra.adjoin_eq_ring_closure, gen]
  rfl

theorem rational_comparison [ExpChar L p] (ht : Frobenius.HeightOne p (algebraMap E L))
    {x : ι → L} (gen : Algebra.adjoin E (Set.range x) = ⊤) (y : ι → L) :
    ∃ a : L, top E p y = (a ^ (p - 1)) • top E p x := by
  obtain ⟨a, _, h⟩ := comparison ht (generates_field gen) gen y (fun _ ↦ trivial)
  exact ⟨a, h⟩

section

variable {Y : Scheme.{u}} [IsIntegral Y] [IsNoetherian Y] [Algebra E Y.functionField]
  [ExpChar Y.functionField p] {D : SchemeWeilDivisor Y}

theorem relative_multiple (hp : 1 < p)
    (ht : Frobenius.HeightOne p (algebraMap E Y.functionField))
    (bases : LocalBases E Y ι) (rel : Relative E D)
    (x : ι → Y.functionField) (gen : Algebra.adjoin E (Set.range x) = ⊤)
    (nz : top E p x ≠ 0) :
    ∃ (C : SchemeWeilDivisor Y) (u : Additive Y.functionFieldˣ),
      D + (p - 1) • C = (orders Y).principalDivisor u := by
  classical
  obtain ⟨w, hw, ann, test⟩ := rel
  obtain ⟨a, rfl⟩ := scalar hp ht gen nz ann
  have ha : a ≠ 0 := fun e ↦ hw (by rw [e, zero_smul])
  let u := -Additive.ofMul (Units.mk0 _ ha)
  let P := (orders Y).principalDivisor u
  let C := (P - D).mapRange (fun n ↦ n / (↑(p - 1) : ℤ)) (by simp)
  refine ⟨C, u, ?_⟩
  ext t
  obtain ⟨b, loc, rat⟩ := bases t
  obtain ⟨d, e⟩ := rational_comparison ht rat x
  have nd : d ≠ 0 := fun h ↦ nz (by rw [e, h, zero_pow (by omega), zero_smul])
  have nb : top E p b ≠ 0 := fun h ↦ nz (by rw [e, h, smul_zero])
  obtain ⟨g, ng, val, eq⟩ := test t
  have z := local_order hp ht loc nb
    (mul_ne_zero (mul_ne_zero ng ha) (pow_ne_zero (p - 1) nd))
    (by intro r; rw [mul_smul, mul_smul, ← e]; exact eq r)
  rw [Scheme.ord_mul (mul_ne_zero ng ha) (pow_ne_zero _ nd), Scheme.ord_mul ng ha,
    Scheme.ord_pow, val] at z
  have pv : P t = -Y.ord a (t : Y) := by
    change coeff P t = _
    rw [show P = _ from rfl, OrderSystem.coeff_principalDivisor, OrderSystem.ofScheme_ord,
      show u = _ from rfl, map_neg, orderAt_apply]
    rfl
  have hv : P t - D t = (↑(p - 1) : ℤ) * Y.ord d (t : Y) := by omega
  change D t + (↑(p - 1) : ℤ) * ((P t - D t) / (↑(p - 1) : ℤ)) = P t
  rw [hv, Int.mul_ediv_cancel_left _ (by omega)]
  omega

theorem dual_multiple {F : Type u} [Field F] [Algebra F Y.functionField]
    [FiniteDimensional F Y.functionField] [ExpChar F p] {n : ℕ}
    (hp : 1 < p) (ht : Frobenius.HeightOne p (algebraMap F Y.functionField))
    (dim : Module.finrank F Y.functionField = p ^ n)
    (bases : LocalBases F Y (Fin n)) (dual : FiniteDuality F D) :
    ∃ (C : SchemeWeilDivisor Y) (u : Additive Y.functionFieldˣ),
      D + (p - 1) • C = (orders Y).principalDivisor u := by
  have rel := relative_of_duality hp ht bases (fun _ h ↦ top_ne hp ht dim h) dual
  obtain ⟨x, _, hx⟩ := generators hp ht dim.le
    (Set.univ_nonempty : (Set.univ : Set Y.functionField).Nonempty)
    (by simp)
  have gen : Algebra.adjoin F (Set.range x) = ⊤ := by
    rw [← IntermediateField.adjoin_toSubalgebra_of_isAlgebraic
      (fun z _ ↦ Algebra.IsAlgebraic.isAlgebraic z), hx]
    rfl
  exact relative_multiple hp ht bases rel x gen (top_ne hp ht dim gen)

end

theorem degree_dvd (k : Type u) [Field k] {Y : Scheme.{u}} [Y.Over (Spec (.of k))] [Y.IsCurveOver k]
    [IsNoetherian Y] [IsNormalScheme Y] {D : SchemeWeilDivisor Y}
    (h : ∃ (C : SchemeWeilDivisor Y) (u : Additive Y.functionFieldˣ),
      D + (p - 1) • C = (orders Y).principalDivisor u) :
    (↑(p - 1) : ℤ) ∣ relativeDegree (Y ↘ Spec (.of k)) D := by
  have (t : CodimensionOnePoint Y) : IsDiscreteValuationRing (Y.presheaf.stalk (t : Y)) :=
    IsNormalScheme.isDiscreteValuationRing_stalk _ t.property
  obtain ⟨C, u, eq⟩ := h
  have hv := relativeDegree_principalDivisor k (Scheme.IsCurveOver.coheight_le_one (k := k)) u
  rw [← eq, map_add, map_nsmul, nsmul_eq_mul] at hv
  exact ⟨-relativeDegree (Y ↘ Spec (.of k)) C, by rw [mul_neg]; omega⟩

end Curves.HeightOne
