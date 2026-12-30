/-
Copyright (c) 2026 The Ramification contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Ramification contributors
-/
module

public import Ramification.SharpGenerators
public import Curves.RationalPresentation

/-! # Changing the rational base in the two examples -/

@[expose] public section
noncomputable section

open IntermediateField Module

universe u

namespace Ramification.Sharp

variable {k E : Type u} [Field k] [Field E] [Algebra k E] [Algebra (RatFunc k) E]
  [IsScalarTower k (RatFunc k) E] {p e : ℕ}


theorem first_presentation {a : k} (h : First a p e E) :
    ∃ (_ : Algebra (RatFunc k) E) (_ : IsScalarTower k (RatFunc k) E) (y : E),
      adjoin (RatFunc k) {y} = ⊤ ∧ y ^ p = algebraMap (RatFunc k) E
        (algebraMap k (RatFunc k) a + RatFunc.X ^ (p ^ e + 1)) := by
  obtain ⟨x, y, ht, hy, hg, _⟩ := first_generators h
  obtain ⟨_, _, hx, hgen⟩ := Curves.rational_presentation ht hg
  refine ⟨inferInstance, inferInstance, y, hgen, ?_⟩
  rw [map_add, map_pow, hx, ← IsScalarTower.algebraMap_apply, hy]

theorem second_presentation (h : Second k p e E) :
    ∃ (_ : Algebra (RatFunc k) E) (_ : IsScalarTower k (RatFunc k) E) (w : E),
      adjoin (RatFunc k) {w} = ⊤ ∧ w ^ p - w = algebraMap (RatFunc k) E
        (RatFunc.X + (RatFunc.X ^ (p ^ e - 1))⁻¹) := by
  obtain ⟨u, w, ht, hw, hg, _⟩ := second_generators h
  obtain ⟨_, _, hu, hgen⟩ := Curves.rational_presentation ht hg
  refine ⟨inferInstance, inferInstance, w, hgen, ?_⟩
  rw [map_add, map_inv₀, map_pow, hu, hw]

variable [Fact p.Prime] [CharP k p]

omit [IsScalarTower k (RatFunc k) E] [Algebra k E] in
theorem first_radical {a : k} {y : E} (he : 0 < e)
    (hg : adjoin (RatFunc k) {y} = ⊤) (hy : y ^ p = algebraMap (RatFunc k) E
      (algebraMap k (RatFunc k) a + RatFunc.X ^ (p ^ e + 1))) :
    IsPurelyInseparable (RatFunc k) E ∧ finrank (RatFunc k) E = p := by
  have hn : ¬ p ∣ p ^ e + 1 := fun hd ↦ (Fact.out : p.Prime).not_dvd_one
    ((Nat.dvd_add_right (dvd_pow_self p he.ne')).mp hd)
  conv_lhs at hy => rw [← pow_one p]
  exact ⟨Curves.Radical.pure_top hy hg,
    (Curves.Radical.degree (Curves.Infinity.not_power (degree_radicand a _) hn) hy hg).trans
      (pow_one p)⟩

omit [IsScalarTower k (RatFunc k) E] [Algebra k E] in
theorem second_galois {w : E} (hg : adjoin (RatFunc k) {w} = ⊤)
    (hw : w ^ p - w = algebraMap (RatFunc k) E
      (RatFunc.X + (RatFunc.X ^ (p ^ e - 1))⁻¹)) :
    IsGalois (RatFunc k) E ∧ finrank (RatFunc k) E = p := by
  have h : (RatFunc.X + (RatFunc.X ^ (p ^ e - 1))⁻¹ : RatFunc k).intDegree = ↑(1 : ℕ) := by
    simpa using two_pole_degree k (p ^ e)
  exact ⟨TauCeti.ArtinSchreier.isGalois hw hg, TauCeti.ArtinSchreier.finrank_eq hw hg
    (Curves.Infinity.not_artin_schreier (Fact.out : p.Prime).one_lt h
      (Fact.out : p.Prime).not_dvd_one)⟩

end Ramification.Sharp
