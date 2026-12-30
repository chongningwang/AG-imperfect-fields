/-
Copyright (c) 2026 The Ramification contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Ramification contributors
-/
module

public import Ramification.EightModel
public import Ramification.FourStable

/-! # Geometric deltas on the normalized quadratic twist -/

@[expose] public section
noncomputable section

open CategoryTheory AlgebraicGeometry TauCeti TauCeti.AlgebraicGeometry Module IsLocalRing
open Curves Curves.Cover Curves.Modification Ramification.Curve

universe u

namespace Ramification.Five

variable {k : Type u} [Field k]

attribute [local instance] line_regular lineModel_regular Curves.ConstantExtension.over
open Curves.ConstantExtension IntermediateField
variable [CharP k 2] {a b : k} {E : Type u} [Field E] [Algebra k E] [Algebra (RatFunc k) E]
  [IsScalarTower k (RatFunc k) E] [FiniteDimensional (RatFunc k) E]
  {y : E} (hy : y ^ 2 = algebraMap (RatFunc k) E (rad a b))
  (hg : IntermediateField.adjoin (RatFunc k) {y} = ⊤)

include hy hg
theorem quadratic :
    let _ := (lineCover k E).functionFieldMap.hom.toAlgebra
    finrank (projectiveLine k).functionField (lineModel k E).functionField = 2 ∧
    Field.finSepDegree (projectiveLine k).functionField (lineModel k E).functionField = 1 := by
  intro _
  obtain ⟨hd, hs, _⟩ := line_degrees k E
  exact ⟨hd.trans (degree hy hg), hs.trans ((isPurelyInseparable_iff_finSepDegree_eq_one _ _).mp
    (Radical.pure_top (p := 2) (e := 1) (by simpa using hy) hg))⟩

theorem geometric_table (ha : ∀ d : k, d ^ 2 + a ≠ 0) (hb : b ≠ 0) (hb' : b ≠ 1) :
    let _ := geometric hy hg
    geometricDeltas k (lineModel k E) = {1, 1, 2} := by
  intro _
  let V := projectiveLine k
  let X := lineModel k E
  let π := lineCover k E
  let _ := π.functionFieldMap.hom.toAlgebra
  obtain ⟨hd, hs⟩ := quadratic hy hg
  have := Module.finite_of_finrank_pos (show 0 < finrank V.functionField X.functionField by
    exact hd.symm ▸ (by decide : 0 < 2))
  have hp := (isPurelyInseparable_iff_finSepDegree_eq_one _ _).mpr hs
  let i := projectiveLine.functionFieldEquiv k
  let _ := i.symm.toAlgHom.toRingHom.toAlgebra
  have : IsScalarTower k (RatFunc k) V.functionField :=
    .of_algebraMap_eq fun c ↦ (i.symm.commutes c).symm
  have hr : finrank (RatFunc k) V.functionField = 1 :=
    Algebra.finrank_eq_one_iff_bijective_algebraMap.mpr i.symm.bijective
  have := Module.finite_of_finrank_pos (hr.symm ▸ Nat.one_pos :
    0 < finrank (RatFunc k) V.functionField)
  have := charP_of_injective_algebraMap (algebraMap k X.functionField).injective 2
  let z := (lineEquiv k E).symm y
  have hz : z ^ 2 = algebraMap V.functionField X.functionField
      (algebraMap (RatFunc k) V.functionField (rad a b)) := by
    apply (lineEquiv k E).injective
    change lineEquiv k E ((lineEquiv k E).symm y ^ 2) =
      lineEquiv k E (π.functionFieldMap.hom (i.symm (rad a b)))
    rw [map_pow, AlgEquiv.apply_symm_apply, hy, line_pullback, AlgEquiv.apply_symm_apply]
  have hgen : adjoin V.functionField {z} = ⊤ := by
    have := isSimpleOrder_of_finrank_prime V.functionField X.functionField (by rw [hd]; decide)
    rcases eq_bot_or_eq_top (adjoin V.functionField {z}) with h | h
    · have hm := mem_adjoin_simple_self V.functionField z
      rw [h, mem_bot] at hm
      obtain ⟨t, ht⟩ := hm
      obtain ⟨r, rfl⟩ := (Algebra.finrank_eq_one_iff_bijective_algebraMap.mp hr).2 t
      exfalso
      apply nonsquare a b r
      apply (algebraMap (RatFunc k) V.functionField).injective
      apply (algebraMap V.functionField X.functionField).injective
      rw [map_pow, map_pow, ht, hz]
    · exact h
  let _ : Algebra k k := (iterateFrobenius k 2 1).toAlgebra
  have := Curves.ConstantExtension.integral k k X
  have := ConstantExtension.curve k k X
  obtain ⟨ν, hn, hf, hm, fac⟩ := twist_modification k π 2 1 hp hd
  have hK := PowerSpan.constants_powers k 2 1
  have hi := (Curves.HasPowers.of_baseChange _ ν (square k k X) hK).1
  obtain ⟨he, hsep⟩ := deltas ν hi hr hz hgen
    (fun w ↦ twist_power_image k 2 1 hK π ν _ fac w.val) ha hb hb'
  exact (branchDeltas_twist k (X := X) (p := 2) (e := 1) (by decide) ν hi hsep).symm.trans he


end Ramification.Five
