/-
Copyright (c) 2026 The Ramification contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Ramification contributors
-/
module

public import Ramification.SharpIntegral
public import Curves.PrimeConstants

/-! # Exact constants and geometric integrality for the first curve -/

@[expose] public section
noncomputable section

open IntermediateField TauCeti
open scoped TensorProduct

universe u

namespace Ramification.Sharp

variable {k : Type u} [Field k] {p e : ℕ} [Fact p.Prime] [CharP k p]

variable {E : Type u} [Field E] [Algebra k E]

variable {x y : E} {a : k}

omit [CharP k p] in
theorem radical_outside (he : 0 < e) (ht : Transcendental k x)
    (hy : y ^ p = algebraMap k E a + x ^ (p ^ e + 1)) : y ∉ adjoin k {x} := by
  intro h
  let i := RatFunc.algEquivOfTranscendental x ht
  have hn : ¬ p ∣ p ^ e + 1 := fun hd ↦ (Fact.out : p.Prime).not_dvd_one
    ((Nat.dvd_add_right (dvd_pow_self p he.ne')).mp hd)
  apply Curves.Infinity.not_power (degree_radicand a _) hn (i.symm ⟨y, h⟩)
  apply i.injective
  rw [map_pow, i.apply_symm_apply, map_add, map_pow, i.commutes]
  apply Subtype.ext
  change y ^ p = algebraMap k E a + (i RatFunc.X : E) ^ (p ^ e + 1)
  rw [show (i RatFunc.X : E) = x from RatFunc.algEquivOfTranscendental_X x ht, hy]

theorem first_constants (he : 0 < e) (ht : Transcendental k x)
    (hy : y ^ p = algebraMap k E a + x ^ (p ^ e + 1)) (hg : adjoin k {x, y} = ⊤) :
    IsIntegrallyClosedIn k E := by
  obtain ⟨_, _, hx, hgen⟩ := Curves.rational_presentation ht hg
  have h : y ^ p = algebraMap (RatFunc k) E
      (algebraMap k (RatFunc k) a + RatFunc.X ^ (p ^ e + 1)) := by
    rw [map_add, map_pow, hx, ← IsScalarTower.algebraMap_apply, hy]
  have hd := (first_radical he hgen h).2
  refine Curves.prime_constants (by rw [hd]; exact Fact.out) hx (y := y) ?_
  apply radical_outside (p := p) (a := algebraMap k (algebraicClosure k E) a) he ht.algebraicClosure
  rw [← IsScalarTower.algebraMap_apply, hy]

omit [Fact p.Prime] in
theorem first_separating (he : 0 < e) (ht : Transcendental k x)
    (hy : y ^ p = algebraMap k E a + x ^ (p ^ e + 1)) (hg : adjoin k {x, y} = ⊤) :
    Algebra.IsSeparable (adjoin k {y}) E := by
  let L := adjoin k {y}
  let v : L := ⟨y, subset_adjoin _ _ (Set.mem_singleton _)⟩
  let b := v ^ p - algebraMap k L a
  have hb : algebraMap L E b = x ^ (p ^ e + 1) := by
    unfold b
    rw [map_sub, map_pow, ← IsScalarTower.algebraMap_apply]
    exact sub_eq_of_eq_add' hy
  have h0 : b ≠ 0 := fun h ↦ pow_ne_zero _ ht.ne_zero (hb.symm.trans (by rw [h, map_zero]))
  have hn : ((p ^ e + 1 : ℕ) : L) ≠ 0 := by
    have : CharP L p := charP_of_injective_algebraMap (algebraMap k L).injective p
    rw [Nat.cast_add, Nat.cast_one, Nat.cast_pow, CharP.cast_eq_zero L p,
      zero_pow he.ne', zero_add]
    exact one_ne_zero
  have hs : IsSeparable L x := (Polynomial.separable_X_pow_sub_C b hn h0).of_dvd
    (minpoly.dvd L x (by simp [hb]))
  apply (separableClosure.eq_top_iff _ _).mp
  apply top_unique
  have hg' : adjoin L {x} = ⊤ := by
    apply (restrictScalars_eq_top_iff (K := k)).mp
    rw [adjoin_simple_adjoin_simple, Set.pair_comm, hg]
  rw [← hg']
  exact adjoin_simple_le_iff.mpr (mem_separableClosure_iff.mpr hs)

variable [Algebra (RatFunc k) E] [IsScalarTower k (RatFunc k) E]

theorem first_domain (he : 0 < e) (h : First a p e E)
    (A : Type*) [CommRing A] [IsDomain A] [Algebra k A] : IsDomain (E ⊗[k] A) := by
  obtain ⟨x, y, ht, hy, hg, _⟩ := first_generators h
  have := first_separating he ht hy hg
  exact isDomain_tensorProduct_of_separating (x := y) (first_constants he ht hy hg) A

open AlgebraicGeometry

theorem Source.first_geometric (s : Source k p e) (he : 0 < e) (h : First a p e s.E) :
    GeometricallyIntegral (s.curve ↘ Spec (.of k)) :=
  s.geometric fun L _ _ ↦ first_domain he h L

end Ramification.Sharp
