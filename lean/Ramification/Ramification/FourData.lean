/-
Copyright (c) 2026 The Ramification contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Ramification contributors
-/
module

public import Ramification.FourFiber

/-! # Transporting the defining equations to the separable factor -/

@[expose] public section
noncomputable section

open TauCeti TauCeti.Place IntermediateField

universe u

namespace Ramification.Four

variable {k : Type u} [Field k]


open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry Curves.Cover Module
open Sharp Curves Ramification.Curve

attribute [local instance] line_regular lineModel_regular

variable [CharP k 2] {a : k} {S T : Finset k}
  (s : Source k 2 1) (h : Equations a S T s.E) (d : SeparableFactor k s.cover)

open Curves.Modification

theorem radical_generator {F E : Type u} [Field F] [Field E] [Algebra (RatFunc k) F]
    [Algebra.IsSeparable (RatFunc k) F] [Algebra F E] (hd : finrank F E = 2)
    {y : E} (hy : y ^ 2 = algebraMap F E (algebraMap (RatFunc k) F (radicand a T))) :
    adjoin F {y} = ⊤ := by
  have := isSimpleOrder_of_finrank_prime F E (by rw [hd]; decide)
  rcases eq_bot_or_eq_top (adjoin F {y}) with h | h
  · have hm := mem_adjoin_simple_self F y
    rw [h, mem_bot] at hm
    obtain ⟨b, rfl⟩ := hm
    exact (Radical.persists (K := F) (nonsquare a T) b
      ((algebraMap F E).injective (by rw [map_pow, hy]))).elim
  · exact h

include h in
open Classical in
theorem data (hm : Marks a S T) {W : Scheme.{u}} [W.Over (Spec (.of k))] [W.IsCurveOver k] :
    let _ := s.cover.functionFieldMap.hom.toAlgebra
    let _ := d.overK
    let _ := d.curve
    let _ := d.regular
    let _ := d.hDominant
    let _ := d.hFinite
    let _ := d.hOver
    let _ := d.πDominant
    let _ := d.π.functionFieldMap.hom.toAlgebra
    ∀ (ν : d.Z ⟶ W) [IsFinite ν] [IsModification ν] [ν.IsOver (Spec (.of k))]
      (hi : Function.Injective ν) (hw : StalkPowers ν 2),
      (∀ w : closedPoints d.Z, PowerImage d.Z.functionField s.curve.functionField 2
        (stalkAlg k ν w.val).range) →
      (∀ w : closedPoints d.Z, completedDelta ν k w.val ≠ 0 →
        Algebra.IsSeparable k (d.Z.residueField w.val)) ∧
      normalizationLoss ν 2 k hi (by decide) hw =
        (fun t ↦ ((S.card : ℝ) + 2 * T.card) * unitLoss t) ∧
      branchDeltas k ν hi = Multiset.replicate (S.card + 2 * T.card) 1 ∧
      fiberLoss ν hi hw d.h d.separable = profile (S ∪ T) := by
  intro _ _ _ _ _ _ _ _ _ ν _ _ _ hi hw him
  let i := projectiveLine.functionFieldEquiv k
  let g := (d.h.functionFieldAlgHom k).comp i.symm.toAlgHom
  let _ := g.toRingHom.toAlgebra
  have : IsScalarTower k (RatFunc k) d.Z.functionField :=
    .of_algebraMap_eq fun c ↦ (g.commutes c).symm
  have hc (r : RatFunc k) : algebraMap (RatFunc k) d.Z.functionField r =
      d.h.functionFieldMap.hom (lineFunction r) := d.h.functionFieldAlgHom_apply k _
  let _ := d.h.functionFieldMap.hom.toAlgebra
  have hd : finrank (RatFunc k) d.Z.functionField = 2 :=
    (Algebra.finrank_eq_of_equiv_equiv i.symm.toRingEquiv (RingEquiv.refl d.Z.functionField)
      (RingHom.ext fun r ↦ (hc r).symm)).trans (d.degree.trans s.degrees.1)
  have := FiniteDimensional.of_finrank_pos (show 0 < finrank (RatFunc k) d.Z.functionField by omega)
  obtain ⟨z, hz, _⟩ := presentation s h d
  rw [← hc] at hz
  have hg := artin_generator hd hz (Infinity.not_artin_schreier (by decide)
    (n := 1) (by rw [rhs_degree]; simp) (by decide))
  have := ArtinSchreier.isGalois hz hg
  obtain ⟨_, y, _, hy, _⟩ := id h
  let x := (lineEquiv k s.E).symm y
  have hx : x ^ 2 = algebraMap d.Z.functionField s.curve.functionField
      (algebraMap (RatFunc k) d.Z.functionField (radicand a T)) := by
    rw [hc]
    change x ^ 2 = d.π.functionFieldMap.hom _
    rw [d.upper, d.lower]
    apply (lineEquiv k s.E).injective
    change _ = lineEquiv k s.E ((lineCover k s.E).functionFieldMap.hom (lineFunction _))
    rw [map_pow, line_pullback, lineFunction, AlgEquiv.apply_symm_apply]
    simpa [x] using hy
  have := charP_of_injective_algebraMap (algebraMap k s.curve.functionField).injective 2
  have ht := table ν hi hw hm hz hg hd hx
    (radical_generator (d.insepDegree.trans s.degrees.2.1) hx) him
  refine ⟨?_, funext (normal_sum ht hd hm.disjoint), deltas ht hd hm.disjoint, ?_⟩
  · intro w hn
    have hr := (supported ht w ((Set.Finite.mem_toFinset _).mpr hn)).1
    constructor
    intro b
    obtain ⟨a, rfl⟩ := (Algebra.finrank_eq_one_iff_bijective_algebraMap.mp hr).2 b
    exact isSeparable_algebraMap a
  · obtain ⟨j, hj, hj'⟩ := separable_support s h d
    exact fiber_eq d.h d.separable ht hd hc j hj hj'

end Ramification.Four
