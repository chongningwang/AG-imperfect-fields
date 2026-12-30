/-
Copyright (c) 2026 The Ramification contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Ramification contributors
-/
module

public import Ramification.FourLength
import TauCeti.FieldTheory.FunctionField.Place.Extension.ArtinSchreier.Basic

/-! # Orders over the marked places and infinity -/

@[expose] public section
noncomputable section

open TauCeti TauCeti.Place IntermediateField

universe u

namespace Ramification.Four

variable {k : Type u} [Field k]

open Module

variable {F : Type u} [Field F] [Algebra k F] [Algebra (RatFunc k) F]
  [IsScalarTower k (RatFunc k) F] [FiniteDimensional (RatFunc k) F]
  {S : Finset k} {z : F} (hz : z ^ 2 - z = algebraMap (RatFunc k) F (rhs S))
  (hg : adjoin (RatFunc k) {z} = ⊤)

variable (P : Place k F)

include hz hg in
theorem pole_orders (hp : P.restrict k (RatFunc k) ∈ poles S) :
    P.ord z = -1 ∧ P.ramificationIdx (RatFunc k) = 2 := by
  have h := poles_order hp
  have hn : (P.restrict k (RatFunc k)).ord (rhs S) < 0 := by rw [h]; decide
  have hc : Int.gcd (↑(2 : ℕ)) ((P.restrict k (RatFunc k)).ord (rhs S)) = 1 := by
    rw [h]; decide
  exact ⟨(ord_eq_of_pow_sub_self_eq_of_gcd_ord_eq_one k _ (by decide) hg hz hn hc).trans h,
    ramificationIdx_eq_of_pow_sub_self_eq_of_gcd_ord_eq_one k _ (by decide) hg hz hn hc⟩

theorem at_point {b : k} (hb : P.restrict k (RatFunc k) = point b) :
    P.ord (algebraMap (RatFunc k) F (RatFunc.X - RatFunc.C b)) =
      P.ramificationIdx (RatFunc k) := by
  rw [ord_algebraMap_restrict k, hb, point, ord_adicOfIrreducible_X_sub_C_self, mul_one]

theorem product_inverse (T : Finset k) :
    (product T)⁻¹ ∈ (infty k).integers := by
  rw [mem_integers_iff_ord_nonneg, ord_inv, ord_infty, product_degree, neg_neg]
  positivity

def correction (a : k) (S T : Finset k) : RatFunc k :=
  RatFunc.C a * (product T)⁻¹ ^ 2 + ∑ b ∈ S, term b

theorem correction_regular (a : k) (S T : Finset k) :
    correction a S T ∈ (infty k).integers := by
  apply Subring.add_mem
  · apply Subring.mul_mem
    · change RatFunc.C a ∈ (infty k).integers
      rw [mem_integers_iff_ord_nonneg, ← RatFunc.algebraMap_eq_C, ord_algebraMap]
    exact pow_mem (product_inverse T) _
  exact Subring.sum_mem _ fun b _ ↦ term_regular (point_ne b).symm

include hz hg in
theorem infinity_parameter (hi : P.restrict k (RatFunc k) = infty k) (a : k) (T : Finset k) :
    P.ord (z + algebraMap (RatFunc k) F (correction a S T))⁻¹ = 1 := by
  classical
  have hm : P.restrict k (RatFunc k) ∈ poles S := hi.symm ▸ Finset.mem_insert_self _ _
  rw [ord_inv, add_regular P (pole_orders hz hg P hm).1
    ((mem_integers_restrict_iff k _ P _).mp (by rw [hi]; exact correction_regular a S T))]
  decide

end Ramification.Four
