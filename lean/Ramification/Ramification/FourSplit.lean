/-
Copyright (c) 2026 The Ramification contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Ramification contributors
-/
module

public import Ramification.FourFinite

/-! # Rational splitting and uniformizers at the unramified marks -/

@[expose] public section
noncomputable section

open TauCeti TauCeti.Place IntermediateField

universe u

namespace Ramification.Four

variable {k : Type u} [Field k]

open Curves IsLocalRing Polynomial

def value (S : Finset k) (b : k) := b + ∑ c ∈ S, (b - c)⁻¹

theorem value_extend {K : Type u} [Field K] [Algebra k K] (S : Finset k) (b : k) :
    value (extend K S) (algebraMap k K b) = algebraMap k K (value S b) := by
  simp only [value, extend, Finset.sum_map, Function.Embedding.coeFn_mk, map_add,
    map_sum, map_inv₀, map_sub]

theorem split_value [IsAlgClosed k] {K : Type u} [Field K] [Algebra k K]
    (S : Finset k) (b : k) : ∃ c : K, c ^ 2 - c = value (extend K S) (algebraMap k K b) := by
  obtain ⟨c, hc⟩ := IsAlgClosed.exists_root (X ^ 2 - (X + C (value S b))) (by
    rw [degree_sub_eq_left_of_degree_lt (by rw [degree_X_add_C, degree_X_pow]; norm_num),
      degree_X_pow]; norm_num)
  rw [IsRoot.def, eval_sub, eval_pow, eval_add, eval_X, eval_C] at hc
  exact ⟨algebraMap k K c, by
    rw [← map_pow, ← map_sub, value_extend]; congr 1; linear_combination hc⟩

variable {B F : Type u} [CommRing B] [Algebra k B] [Field F] [Algebra k F]
  [Algebra (RatFunc k) F] [IsScalarTower k (RatFunc k) F]
  [Algebra B F] [IsScalarTower k B F] [IsDomain B] [IsDiscreteValuationRing B] [IsFractionRing B F]
  {S : Finset k} {b : k} {t : B} (ht : algebraMap B F t = algebraMap (RatFunc k) F RatFunc.X)
  (hb : b ∉ S) (hn : ¬ IsUnit (t - algebraMap k B b))

include ht hb hn in
theorem value_mod {r : B} (hr : algebraMap B F r = algebraMap (RatFunc k) F (rhs S)) :
    r - algebraMap k B (value S b) ∈ Ideal.span {t - algebraMap k B b} := by
  let I := Ideal.span {t - algebraMap k B b}
  let j := Ideal.Quotient.mk I
  have hj : j t = j (algebraMap k B b) := Ideal.Quotient.eq.mpr (Ideal.subset_span rfl)
  have H (c : k) (hc : c ∈ S) : ∃ u : B,
      algebraMap B F u = algebraMap (RatFunc k) F (term c) ∧
      j u = j (algebraMap k B (b - c)⁻¹) := by
    have he : c ≠ b := fun h ↦ hb (h ▸ hc)
    have hu := other_unit hn he
    obtain ⟨u, h⟩ := (hu.dvd : _ ∣ (1 : B))
    refine ⟨u, ?_, (hu.map j).mul_left_cancel ?_⟩
    · have hm := congrArg (algebraMap B F) h
      rw [map_one, map_mul, map_sub, ht, ← IsScalarTower.algebraMap_apply] at hm
      rw [term, map_inv₀, map_sub, ← RatFunc.algebraMap_eq_C, ← IsScalarTower.algebraMap_apply]
      exact eq_inv_of_mul_eq_one_right hm.symm
    · rw [← map_mul, ← h, map_sub, hj, ← map_sub, ← map_sub, ← map_mul, ← map_mul,
        mul_inv_cancel₀ (sub_ne_zero.mpr he.symm), map_one, map_one, map_one]
  choose! u hu using H
  have he : r = t + ∑ c ∈ S, u c := by
    apply IsFractionRing.injective B F
    rw [hr, rhs, map_add, map_add, ht, map_sum, map_sum]
    exact congrArg (_ + ·) (Finset.sum_congr rfl fun c hc ↦ (hu c hc).1.symm)
  apply Ideal.Quotient.eq.mp
  change j r = j _
  rw [he, value, map_add, map_add, map_add, hj, map_sum, map_sum, map_sum]
  exact congrArg (_ + ·) (Finset.sum_congr rfl fun c hc ↦ (hu c hc).2)

variable [CharP B 2] [CharP F 2] {z : F}
  (hz : z ^ 2 - z = algebraMap (RatFunc k) F (rhs S)) (hg : adjoin (RatFunc k) {z} = ⊤)
  (hs : ∃ c : k, c ^ 2 - c = value S b)

include ht hb hn hz hg hs

theorem split_chart (x : B) : x ∈ constantMod k (Ideal.span {t - algebraMap k B b}) := by
  let I := Ideal.span {t - algebraMap k B b}
  have hm : t ∈ constantMod k I := (mem_constantMod k I).mpr ⟨b, Ideal.subset_span rfl⟩
  have hc := contains_rational (constantMod_division k I) RatFunc.transcendental_X
    RatFunc.adjoin_X hm ht
  obtain ⟨u, hu⟩ := regular_artin ht hz (fun _ ha ↦ other_unit hn (fun h ↦ hb (h ▸ ha)))
  obtain ⟨c, he⟩ := hs
  have hv : u ∈ constantMod k I := split_root (c := c) (by
    rw [he]
    exact value_mod ht hb hn (by rw [map_sub, map_pow, hu, hz]))
  exact contains_artin (constantMod_division k I) hc hv hu hz hg x

theorem split_parameter :
    Irreducible (t - algebraMap k B b) ∧ Module.finrank k (ResidueField B) = 1 := by
  have hi : Ideal.span {t - algebraMap k B b} ≤ maximalIdeal B :=
    Ideal.span_le.mpr (Set.singleton_subset_iff.mpr hn)
  have h := split_chart ht hb hn hz hg hs
  exact ⟨(IsDiscreteValuationRing.irreducible_iff_uniformizer _).mpr (constantMod_maximal k _ hi h),
    constantMod_degree k _ hi h⟩

end Ramification.Four
