/-
Copyright (c) 2026 The Ramification contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Ramification contributors
-/
module

public import Curves.PoleAtInfinity
public import Curves.RadicalDegree
public import Curves.RationalGenerators

/-! # Coordinates on the rational intermediate curve in Proposition 4.7 -/

@[expose] public section
noncomputable section

open IntermediateField

namespace Ramification.Sharp

variable {k K : Type*} [Field k] [Field K] [Algebra k K] [Algebra (RatFunc k) K]
  [IsScalarTower k (RatFunc k) K] {z : K} {p q : ℕ}

theorem coordinate_transcendental (hz : z ^ p - z = algebraMap (RatFunc k) K RatFunc.X) :
    Transcendental k z := by
  intro h
  have ha := (h.pow p).sub h
  rw [hz] at ha
  exact (transcendental_algebraMap_iff (algebraMap (RatFunc k) K).injective).mpr
    RatFunc.transcendental_X ha

theorem coordinate_generates (hz : z ^ p - z = algebraMap (RatFunc k) K RatFunc.X)
    (hg : adjoin (RatFunc k) {z} = ⊤) : adjoin k {z} = ⊤ := by
  let L := adjoin k {z}
  have h : z ∈ L := subset_adjoin k _ (Set.mem_singleton _)
  refine Curves.rational_generators ?_ (Set.singleton_subset_iff.mpr h) hg
  rw [← hz]
  exact L.sub_mem (pow_mem h p) h

omit [Algebra (RatFunc k) K] [IsScalarTower k (RatFunc k) K] in
theorem coordinate_equiv (ht : Transcendental k z) (hg : adjoin k {z} = ⊤) :
    ∃ i : RatFunc k ≃ₐ[k] K, i RatFunc.X = z := by
  refine ⟨(RatFunc.algEquivOfTranscendental z ht).trans
    ((IntermediateField.equivOfEq hg).trans IntermediateField.topEquiv), ?_⟩
  exact RatFunc.algEquivOfTranscendental_X z ht

theorem degree_radicand (a : k) (q : ℕ) :
    RatFunc.intDegree (algebraMap k (RatFunc k) a + RatFunc.X ^ (q + 1)) = ↑(q + 1) := by
  have h : RatFunc.intDegree (algebraMap k (RatFunc k) a) = 0 := by
    rw [RatFunc.algebraMap_eq_C, ← RatFunc.algebraMap_C, RatFunc.intDegree_polynomial,
      Polynomial.natDegree_C, Nat.cast_zero]
  rw [add_comm, Curves.Infinity.dominant_add, Curves.Infinity.degree_pow, RatFunc.intDegree_X,
    mul_one]
  · rw [Curves.Infinity.degree_pow, RatFunc.intDegree_X, h]; positivity
  · rw [Curves.Infinity.degree_pow, RatFunc.intDegree_X]; positivity

theorem radicand_not_power [Fact p.Prime] (hz : z ^ p - z = algebraMap (RatFunc k) K RatFunc.X)
    (hg : adjoin (RatFunc k) {z} = ⊤) (hq : p ∣ q) (a : k) (w : K) :
    w ^ p ≠ algebraMap k K a + z ^ (q + 1) := by
  obtain ⟨i, hi⟩ := coordinate_equiv (coordinate_transcendental hz) (coordinate_generates hz hg)
  have hn : ¬ p ∣ q + 1 := fun h ↦ (Fact.out : p.Prime).not_dvd_one
    ((Nat.dvd_add_right hq).mp h)
  intro he
  apply Curves.Infinity.not_power (degree_radicand a q) hn (i.symm w)
  apply i.injective
  rw [map_pow, i.apply_symm_apply, map_add, map_pow, hi, i.commutes, he]

end Ramification.Sharp
