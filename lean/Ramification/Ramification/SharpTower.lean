/-
Copyright (c) 2026 The Ramification contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Ramification contributors
-/
module

public import Ramification.SharpCoordinates
public import Curves.RadicalTower

/-! # Constructing the two field towers in Proposition 4.7 -/

@[expose] public section
noncomputable section

open IntermediateField Module Polynomial

universe u

namespace Ramification.Sharp

variable {k : Type u} [Field k] {p e : ℕ} [Fact p.Prime] [CharP k p]

theorem artin_field {r : RatFunc k} (hr : r.intDegree = 1) (p : ℕ) [Fact p.Prime] [CharP k p] :
    ∃ (K : Type u) (_ : Field K) (_ : Algebra k K) (_ : Algebra (RatFunc k) K)
      (_ : IsScalarTower k (RatFunc k) K) (_ : FiniteDimensional (RatFunc k) K)
      (_ : IsGalois (RatFunc k) K) (z : K), z ^ p - z = algebraMap (RatFunc k) K r ∧
        adjoin (RatFunc k) {z} = ⊤ ∧ finrank (RatFunc k) K = p := by
  let f := X ^ p - X - C r
  have h : r.intDegree = ↑(1 : ℕ) := by simpa using hr
  have hp := (Fact.out : p.Prime)
  let _ : Fact (Irreducible f) := ⟨Curves.Infinity.irreducible h hp.not_dvd_one⟩
  let K := AdjoinRoot f
  let z : K := AdjoinRoot.root f
  have hz : z ^ p - z = algebraMap (RatFunc k) K r := by
    have ha : aeval z (X ^ p - X - C r) = 0 :=
      (AdjoinRoot.aeval_eq f).trans AdjoinRoot.mk_self
    rwa [map_sub, map_sub, map_pow, aeval_X, aeval_C, sub_eq_zero] at ha
  have hg : adjoin (RatFunc k) {z} = ⊤ := adjoin_root_eq_top f
  have hd := TauCeti.ArtinSchreier.finrank_eq hz hg
    (Curves.Infinity.not_artin_schreier hp.one_lt h hp.not_dvd_one)
  have := Module.finite_of_finrank_pos (hd.symm ▸ hp.pos : 0 < finrank (RatFunc k) K)
  exact ⟨K, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
    TauCeti.ArtinSchreier.isGalois hz hg, z, hz, hg, hd⟩

theorem two_pole_degree (k : Type u) [Field k] (q : ℕ) :
    RatFunc.intDegree ((RatFunc.X : RatFunc k) + (RatFunc.X ^ (q - 1))⁻¹) = 1 := by
  rw [Curves.Infinity.dominant_add, RatFunc.intDegree_X]
  · rw [RatFunc.intDegree_inv, Curves.Infinity.degree_pow, RatFunc.intDegree_X, mul_one]
    omega
  · rw [RatFunc.intDegree_X]; exact one_pos

variable {K : Type u} [Field K] [Algebra k K] [Algebra (RatFunc k) K]
  [IsScalarTower k (RatFunc k) K] [FiniteDimensional (RatFunc k) K]
  [Algebra.IsSeparable (RatFunc k) K]

omit [Algebra k K] [IsScalarTower k (RatFunc k) K] [FiniteDimensional (RatFunc k) K] in
theorem parameter_not_power (p : ℕ) [Fact p.Prime] [CharP k p] (x : K) :
    x ^ p ≠ algebraMap (RatFunc k) K RatFunc.X :=
  Curves.Radical.persists (Curves.Infinity.not_power
    (show (RatFunc.X : RatFunc k).intDegree = ↑(1 : ℕ) by simp) (Fact.out : p.Prime).not_dvd_one) x

theorem radical_field {a : K} (ha : ∀ w, w ^ p ≠ a) (e : ℕ) :
    ∃ (E : Type u) (_ : Field E) (_ : Algebra k E) (_ : Algebra (RatFunc k) E)
      (_ : Algebra K E) (_ : IsScalarTower k (RatFunc k) E)
      (_ : IsScalarTower (RatFunc k) K E) (_ : IsScalarTower k K E)
      (_ : FiniteDimensional (RatFunc k) E) (y : E),
      y ^ p ^ e = algebraMap K E a ∧ adjoin K {y} = ⊤ ∧
        Field.finSepDegree (RatFunc k) E = finrank (RatFunc k) K ∧
        Field.finInsepDegree (RatFunc k) E = p ^ e := by
  have : CharP K p := charP_of_injective_algebraMap (algebraMap k K).injective p
  let f := X ^ p ^ e - C a
  let _ : Fact (Irreducible f) := ⟨Curves.Radical.irreducible ha e⟩
  let E := AdjoinRoot f
  obtain ⟨y, hy, hg⟩ := Curves.Radical.root_data ha e
  have : FiniteDimensional K E := Module.finite_of_finrank_pos
    ((Curves.Radical.degree ha hy hg).symm ▸ pow_pos (Fact.out : p.Prime).pos e)
  exact ⟨E, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
    inferInstance, inferInstance, Module.Finite.trans K E, y, hy, hg,
    Curves.Radical.degrees ha hy hg (RatFunc k)⟩

omit [Algebra k K] [IsScalarTower k (RatFunc k) K] [FiniteDimensional (RatFunc k) K]
  [Algebra.IsSeparable (RatFunc k) K] in
theorem tower_generators {E : Type u} [Field E] [Algebra K E] [Algebra (RatFunc k) E]
    [IsScalarTower (RatFunc k) K E] {z : K} {y : E} (hz : adjoin (RatFunc k) {z} = ⊤)
    (hy : adjoin K {y} = ⊤) : adjoin (RatFunc k) {algebraMap K E z, y} = ⊤ := by
  let L := adjoin (RatFunc k) {algebraMap K E z, y}
  have hl : adjoin (RatFunc k) {z} ≤ L.comap (IsScalarTower.toAlgHom _ K E) :=
    adjoin_simple_le_iff.mpr (show algebraMap K E z ∈ L from subset_adjoin _ _ (by simp))
  rw [hz] at hl
  apply top_unique
  intro x hx
  clear hx
  have hm : x ∈ adjoin K {y} := by rw [hy]; trivial
  change x ∈ L
  induction hm using IntermediateField.adjoin_induction with
  | mem a ha => rw [Set.mem_singleton_iff.mp ha]; exact subset_adjoin _ _ (by simp)
  | algebraMap a => exact hl (show a ∈ ⊤ from trivial)
  | add _ _ _ _ ha hb => exact L.add_mem ha hb
  | inv _ _ ha => exact L.inv_mem ha
  | mul _ _ _ _ ha hb => exact L.mul_mem ha hb

end Ramification.Sharp
