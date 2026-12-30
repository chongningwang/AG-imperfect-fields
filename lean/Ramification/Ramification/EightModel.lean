/-
Copyright (c) 2026 The Ramification contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Ramification contributors
-/
module

public import Ramification.EightDeltas
public import Ramification.FourIntegral

/-! # The regular projective model in Example 5.2 -/

@[expose] public section
noncomputable section

open CategoryTheory AlgebraicGeometry TauCeti TauCeti.AlgebraicGeometry Module IsLocalRing
open Curves Curves.Cover Curves.Modification Ramification.Curve

universe u

namespace Ramification.Five

variable {k : Type u} [Field k]

open IntermediateField
open scoped TensorProduct

theorem nonsquare (a b : k) (z : RatFunc k) : z ^ 2 ≠ rad a b :=
  Infinity.not_power (n := 9) (rad_degree a b) (by decide) z

theorem model [CharP k 2] (a b : k) :
    ∃ (E : Type u) (_ : Field E) (_ : Algebra k E) (_ : Algebra (RatFunc k) E)
      (_ : IsScalarTower k (RatFunc k) E) (_ : FiniteDimensional (RatFunc k) E) (y : E),
      y ^ 2 = algebraMap (RatFunc k) E (rad a b) ∧ adjoin (RatFunc k) {y} = ⊤ := by
  obtain ⟨E, _, _, _, A, _, _, h, _, y, hy, hg, _, _⟩ :=
    Sharp.radical_field (k := k) (K := RatFunc k) (nonsquare a b) 1
  exact ⟨E, inferInstance, inferInstance, A, h,
    Module.finite_of_finrank_pos (show 0 < finrank (RatFunc k) E by
      rw [Radical.degree (e := 1) (nonsquare a b) hy hg]; decide),
    y, by simpa using hy, hg⟩

variable [CharP k 2] {a b : k} {E : Type u} [Field E] [Algebra k E] [Algebra (RatFunc k) E]
  [IsScalarTower k (RatFunc k) E] [FiniteDimensional (RatFunc k) E]
  {y : E} (hy : y ^ 2 = algebraMap (RatFunc k) E (rad a b))
  (hg : IntermediateField.adjoin (RatFunc k) {y} = ⊤)

include hy hg

omit [Algebra k E] [IsScalarTower k (RatFunc k) E] [FiniteDimensional (RatFunc k) E] in
theorem degree :
    finrank (RatFunc k) E = 2 :=
  Radical.degree (e := 1) (nonsquare a b) (by simpa using hy) hg

theorem geometric : GeometricallyIntegral (lineModel k E ↘ Spec (.of k)) := by
  let K := AlgebraicClosure k
  obtain ⟨F, _, _, _, _, _, _, hc⟩ := common_field (k := k) E K
  obtain ⟨_, _, hx⟩ := common_coordinate (k := k) (E := E) (K := K) (F := F)
  have hg' : adjoin (RatFunc K) {algebraMap E F y} = ⊤ := by
    simpa using Four.generators_extend hx hc (z := y) (y := y) (by simpa using hg)
  have hy' : algebraMap E F y ^ 2 = algebraMap (RatFunc K) F
      (rad (algebraMap k K a) (algebraMap k K b)) := by
    rw [← map_pow, hy]
    simp only [rad, Q, map_add, map_mul, map_pow, map_sub, map_one, hx,
      common_constant (E := E) (K := K) (F := F)]
  have hd := (degree hy' hg').trans (degree hy hg).symm
  apply Curves.geometrically_integral
  intro L _ _
  have := degree_geometric hc hx hd L
  let i := Algebra.TensorProduct.congr (lineEquiv k E) (AlgEquiv.refl : L ≃ₐ[k] L)
  exact Function.Injective.isDomain i i.injective


end Ramification.Five
