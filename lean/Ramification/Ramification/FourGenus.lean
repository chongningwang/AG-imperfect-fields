/-
Copyright (c) 2026 The Ramification contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Ramification contributors
-/
module

public import Ramification.FourLocus

/-! # Genus of the intermediate double cover -/

@[expose] public section
noncomputable section

open TauCeti TauCeti.Place IntermediateField

universe u

namespace Ramification.Four

variable {k : Type u} [Field k]

open Classical in
def poles (S : Finset k) := insert (infty k) (S.image point)

theorem poles_card (S : Finset k) : (poles S).card = S.card + 1 := by
  classical
  rw [poles, Finset.card_insert_of_notMem, Finset.card_image_of_injective _
    (show Function.Injective (point (k := k)) from adicOfIrreducible_X_sub_C_injective)]
  simp [Finset.mem_image, point_ne]

theorem poles_degree {S : Finset k} {P : Place k (RatFunc k)} (h : P ∈ poles S) :
    P.degree = 1 := by
  classical
  rw [poles, Finset.mem_insert, Finset.mem_image] at h
  rcases h with rfl | ⟨b, _, rfl⟩
  · exact degree_infty k
  · exact degree_adicOfIrreducible_X_sub_C b

theorem poles_order {S : Finset k} {P : Place k (RatFunc k)} (h : P ∈ poles S) :
    P.ord (rhs S) = -1 := by
  classical
  rw [poles, Finset.mem_insert, Finset.mem_image] at h
  rcases h with rfl | ⟨b, hb, rfl⟩
  · exact rhs_infty S
  · exact rhs_point hb

variable [CharP k 2] {K : Type u} [Field K] [Algebra k K] [Algebra (RatFunc k) K]
  [IsScalarTower k (RatFunc k) K] {S : Finset k} {z : K}
  (hg : adjoin (RatFunc k) {z} = ⊤) (hz : z ^ 2 - z = algebraMap (RatFunc k) K (rhs S))

include hg hz

theorem constants : IsIntegrallyClosedIn k K := by
  classical
  apply isIntegrallyClosedIn_of_exists_reduced_artinSchreier_pole
    (IsFunctionField.ratFunc k) isIntegrallyClosedIn_ratFunc 2 hg hz (infty k)
  exact ⟨0, by simp [rhs_degree]⟩

theorem genus_eq : genus k K = S.card := by
  classical
  have h := two_mul_genus_eq_of_exists_reduced_artinSchreier_poles_ratFunc 2 hg hz
    (poles S) (fun _ ↦ 1) ⟨infty k, Finset.mem_insert_self _ _⟩
    (fun P hP ↦ ⟨0, by simp [poles_order hP]⟩) (fun _ _ ↦ by decide)
    (by
      intro P hP
      simp only [poles, Finset.mem_insert, Finset.mem_image, not_or, not_exists,
        not_and] at hP
      exact ⟨0, by simpa using rhs_regular hP.1 (fun b hb ↦ Ne.symm (hP.2 b hb))⟩)
  rw [Finset.sum_congr rfl (g := fun _ ↦ (2 : ℤ))
    (fun P hP ↦ by rw [poles_degree hP]; norm_num), Finset.sum_const, poles_card] at h
  simp only [nsmul_eq_mul, Nat.cast_add, Nat.cast_one, Nat.cast_ofNat] at h
  omega

end Ramification.Four
