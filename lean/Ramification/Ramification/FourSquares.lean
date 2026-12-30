/-
Copyright (c) 2026 The Ramification contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Ramification contributors
-/
module

public import Ramification.FourIntegral
public import Curves.PerfectPowers

/-! # The relative square field and the geometric genus -/

@[expose] public section
noncomputable section

open TauCeti TauCeti.Place IntermediateField

universe u

namespace Ramification.Four

variable {k : Type u} [Field k]

open Curves

variable [CharP k 2] {E : Type u} [Field E] [Algebra k E] [Algebra (RatFunc k) E]
  [IsScalarTower k (RatFunc k) E] {a : k} {S T : Finset k} {z y : E}

omit [CharP k 2] [IsScalarTower k (RatFunc k) E] in
theorem product_square (T : Finset k) :
    algebraMap (RatFunc k) E (product T) ^ 2 ∈ relativePowers k E 2 :=
  subset_adjoin _ _ (Set.mem_range_self _)

omit [CharP k 2] in
theorem coordinate_square (hy : y ^ 2 = algebraMap (RatFunc k) E (radicand a T)) :
    algebraMap (RatFunc k) E RatFunc.X ∈ relativePowers k E 2 := by
  let L := relativePowers k E 2
  have hm : y ^ 2 ∈ L := subset_adjoin _ _ (Set.mem_range_self _)
  rw [hy, radicand, map_add, map_mul, map_pow, ← RatFunc.algebraMap_eq_C,
    ← IsScalarTower.algebraMap_apply] at hm
  have h := L.div_mem (L.sub_mem hm (L.algebraMap_mem a)) (product_square T (E := E))
  rwa [add_sub_cancel_left, mul_div_cancel_right₀ _
    (pow_ne_zero _ ((map_ne_zero_iff _ (algebraMap (RatFunc k) E).injective).mpr
      (product_ne T)))] at h

theorem relative_squares (hz : z ^ 2 - z = algebraMap (RatFunc k) E (rhs S))
    (hy : y ^ 2 = algebraMap (RatFunc k) E (radicand a T))
    (hg : adjoin (RatFunc k) {z, y} = ⊤) :
    relativePowers k E 2 = (adjoin (RatFunc k) {z}).restrictScalars k := by
  have : CharP E 2 := charP_of_injective_algebraMap (algebraMap k E).injective 2
  let L := adjoin (RatFunc k) {z}
  apply le_antisymm
  · apply adjoin_le_iff.mpr
    rintro _ ⟨x, rfl⟩
    change x ^ 2 ∈ L
    have hx : x ∈ adjoin (RatFunc k) {z, y} := by rw [hg]; trivial
    induction hx using IntermediateField.adjoin_induction with
    | mem a ha =>
      rcases ha with rfl | ha
      · exact pow_mem (mem_adjoin_simple_self _ _) _
      · rw [Set.mem_singleton_iff.mp ha, hy]
        exact L.algebraMap_mem _
    | algebraMap c => exact pow_mem (L.algebraMap_mem _) _
    | add _ _ _ _ h₁ h₂ => rw [add_pow_char]; exact L.add_mem h₁ h₂
    | mul _ _ _ _ h₁ h₂ => rw [mul_pow]; exact L.mul_mem h₁ h₂
    | inv _ _ h => rw [inv_pow]; exact L.inv_mem h
  · let M := relativePowers k E 2
    have ht := coordinate_square hy
    have h : z ∈ M := by
      have h₂ : z ^ 2 ∈ M := subset_adjoin _ _ (Set.mem_range_self _)
      simpa only [← hz, sub_sub_cancel] using M.sub_mem h₂ (rational_mem ht (rhs S))
    let N : IntermediateField (RatFunc k) E :=
      { M.toSubfield with algebraMap_mem' := rational_mem ht }
    exact fun _ hx ↦ (show L ≤ N from adjoin_simple_le_iff.mpr h) hx

theorem square_genus (h : Equations a S T E) :
    genus k (relativePowers k E 2) = S.card := by
  obtain ⟨z, y, hz, hy, hg⟩ := h
  rw [relative_squares hz hy hg]
  obtain ⟨w, hw, hw'⟩ := artin_subfield hz
  let _ : Algebra k (adjoin (RatFunc k) {z}) :=
    inferInstanceAs (Algebra k ((adjoin (RatFunc k) {z}).restrictScalars k))
  have : IsScalarTower k (RatFunc k) (adjoin (RatFunc k) {z}) :=
    .of_algebraMap_eq fun c ↦ Subtype.ext (IsScalarTower.algebraMap_apply k (RatFunc k) E c)
  exact @genus_eq k _ _ (adjoin (RatFunc k) {z}) _ _ _ this S w hw' hw

end Ramification.Four
