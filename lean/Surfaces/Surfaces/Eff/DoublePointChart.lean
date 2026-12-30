/-
Copyright (c) 2026 The Surfaces contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Surfaces contributors
-/
module

public import Surfaces.Eff.LocalDescent
public import Surfaces.Eff.BlowupCompare

/-! # The three local charts of a double point -/

public section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry IsLocalRing Surfaces.Red

namespace Surfaces.Eff

universe u

open QuadraticTransform

variable {Y : Scheme.{u}} {k : Type u} [Field k]

theorem three_generators {R : Type u} [CommRing R] [IsLocalRing R] [IsNoetherianRing R]
    (three : Module.finrank (ResidueField R) (CotangentSpace R) = 3) :
    ∃ s : Fin 3 → R, Ideal.span (Set.range s) = maximalIdeal R := by
  obtain ⟨S, card, gen⟩ := Submodule.FG.exists_span_finset_card_eq_spanFinrank
    (maximalIdeal R).fg_of_isNoetherianRing
  let e := Fintype.equivFinOfCardEq (α := S) (n := 3) (by
    rw [Fintype.card_coe, card, spanFinrank_maximalIdeal_eq_finrank_cotangentSpace, three])
  refine ⟨fun i ↦ (e.symm i).val, ?_⟩
  rw [show Set.range (fun i ↦ (e.symm i).val) = (S : Set R) from
    (Set.range_comp (f := e.symm) (g := Subtype.val)).trans (by simp)]
  exact gen

theorem double_point_chart (y : Y) (cl : IsClosed {y}) (s : Fin 3 → Y.presheaf.stalk y)
    (hs : Ideal.span (Set.range s) = maximalIdeal (Y.presheaf.stalk y)) :
    let g := (Y.fromSpecResidueField y).ker.blowupToBase
    ∀ w, g w = y → ∃ (i : Fin 3) (c : LocalChart g y (s i)), w ∈ Set.range c.j := by
  intro g w hw
  have sq := local_square (Y.fromSpecResidueField y).ker y
  rw [PointBlowup.center_stalk y cl] at sq
  obtain ⟨a, ha⟩ := sq
  have := stalk_flat Y y
  have : Flat a := MorphismProperty.of_isPullback ha.flip inferInstance
  have : IsPreimmersion a := MorphismProperty.of_isPullback ha.flip inferInstance
  let j := fun b ↦ affineBlowupι (Localization.Away (s b))
    (hs ▸ Ideal.subset_span ⟨b, rfl⟩ : s b ∈ maximalIdeal (Y.presheaf.stalk y))
  let c (b : Fin 3) : LocalChart g y (s b) :=
    { j := j b ≫ a
      over := by
        unfold g
        rw [Category.assoc, ha.w, ← Category.assoc, toSpecCoeff_reesAlgebra,
          affineBlowupι_toSpecZero] }
  have m : w ∈ Set.range a := by
    rw [Scheme.Pullback.range_fst_of_isPullback ha, Set.mem_preimage]
    change g w ∈ _
    rw [hw]
    exact ⟨_, Scheme.fromSpecStalk_closedPoint⟩
  obtain ⟨v, rfl⟩ := m
  have mem : v ∈ ⨆ i, (j i).opensRange := by
    rw [show (⨆ i, (j i).opensRange) = ⊤ from iSup_opensRange_affineBlowupι hs]
    trivial
  obtain ⟨i, p, rfl⟩ := TopologicalSpace.Opens.mem_iSup.mp mem
  exact ⟨i, c i, p, rfl⟩

/-- The child is a localization at a maximal ideal of the chart obtained
by dividing the maximal ideal by one of its three generators. -/
theorem DoublePointStep.chart [Infinite k] {A B : StalkClass.{u}} (step : DoublePointStep k B A) :
    ∃ (R : CommRingCat.{u}) (_ : IsLocalRing R) (_ : IsNoetherianRing R) (_ : IsDomain R)
      (_ : IsIntegrallyClosed R), A = Quot.mk _ R ∧ ringKrullDim R = 2 ∧
      Module.finrank (ResidueField R) (CotangentSpace R) = 3 ∧
      ∃ (s : Fin 3 → R), Ideal.span (Set.range s) = maximalIdeal R ∧
        ∃ (i : Fin 3) (p : PrimeSpectrum (Chart (s i))), p.asIdeal.IsMaximal ∧
          PrimeSpectrum.comap (algebraMap R (Chart (s i))) p = closedPoint R ∧
          B = Quot.mk _ (.of (Localization.AtPrime p.asIdeal)) ∧
          (maximalIdeal (Localization.AtPrime p.asIdeal)).spanFinrank = 3 ∧
          ¬ IsRegularLocalRing (Localization.AtPrime p.asIdeal) := by
  cases step with
  | @over X base h L can x sing three z above bad =>
    have := h.integral
    have := h.normal
    have := h.proper
    have := isNoetherian_of_finiteType (X ↘ Spec (.of k))
    have cl := h.singular_closed x sing
    have dim := (ringKrullDim_stalk_eq_topologicalKrullDim_of_isClosed
      (X ↘ Spec (.of k)) cl).trans h.dim
    let R := X.presheaf.stalk x
    let g := (X.fromSpecResidueField x).ker.blowupToBase
    obtain ⟨s, hs⟩ := three_generators (R := R) three
    obtain ⟨i, c, (p : PrimeSpectrum (Chart (s i))), rfl⟩ :=
      double_point_chart x cl s hs z above
    have := (h.point x cl).2.proper
    have := isNoetherian_of_finiteType (g ≫ X ↘ Spec (.of k))
    have closed := (h.point x cl).2.singular_closed _ bad
    have cp : IsClosed {p} := by
      have eq : c.j ⁻¹' {c.j p} = {p} := by
        ext q
        exact c.j.isEmbedding.injective.eq_iff
      exact (congrArg IsClosed eq).mp (closed.preimage c.j.continuous)
    obtain ⟨e, _⟩ := c.compare p above ⊤
    refine ⟨R, inferInstance, inferInstance, inferInstance, inferInstance, rfl, dim, three,
      s, hs, i, p, p.isClosed_singleton_iff_isMaximal.mp cp, ?_, ?_, ?_,
      fun reg ↦ bad (IsRegularLocalRing.of_ringEquiv (R := Localization.AtPrime p.asIdeal) e.symm)⟩
    · apply (X.fromSpecStalk x).isEmbedding.injective
      change (Spec.map (CommRingCat.ofHom (algebraMap R (Chart (s i)))) ≫ X.fromSpecStalk x) p = _
      rw [← c.over, Scheme.fromSpecStalk_closedPoint]
      exact above
    · apply Quot.sound
      exact ⟨e.toCommRingCatIso⟩
    · rw [← map_ringEquiv_maximalIdeal (S := Localization.AtPrime p.asIdeal) e,
        Ideal.spanFinrank_map_eq_of_ringEquiv,
        spanFinrank_maximalIdeal_eq_finrank_cotangentSpace]
      exact h.tower_embedding_three L can (f := g) (by
        simpa only [Category.comp_id] using SingularPointTower.step .id x cl sing) _ bad

open TauCeti.Localization in
/-- On each chart only the two ratios with the chosen denominator are needed. -/
theorem double_chart_ratios {R : Type u} [CommRing R] [IsLocalRing R]
    (s : Fin 3 → R) (hs : Ideal.span (Set.range s) = maximalIdeal R) (i : Fin 3) :
    let A := Chart (s i)
    ∃ t : Fin 3 → A, t i = 1 ∧
      (∀ j, algebraMap R A (s i) * t j = algebraMap R A (s j)) ∧
      Algebra.adjoin R (t '' ({i}ᶜ : Set (Fin 3))) = ⊤ := by
  intro A
  have mem (j : Fin 3) : s j ∈ maximalIdeal R := hs ▸ Ideal.subset_span ⟨j, rfl⟩
  let t : Fin 3 → A := fun j ↦ ⟨divBy (s j) (s i), Ideal.divBy_mem_affineBlowup (mem j)⟩
  have one : t i = 1 := by ext; simp [t]
  refine ⟨t, one, fun j ↦ ?_, ?_⟩
  · ext
    simp [t]
  have full : Algebra.adjoin R (Set.range t) = ⊤ := by
    apply Subalgebra.map_injective (f := (Chart (s i)).val) Subtype.val_injective
    rw [AlgHom.map_adjoin, Algebra.map_top, Subalgebra.range_val]
    change Algebra.adjoin R _ = (maximalIdeal R).affineBlowup (s i) (Localization.Away (s i))
    rw [Ideal.affineBlowup_eq_adjoin_of_span_eq hs, ← Set.range_comp,
      ← Set.range_comp]
    rfl
  apply top_unique
  rw [← full]
  apply Algebra.adjoin_le_iff.mpr
  rintro _ ⟨j, rfl⟩
  by_cases eq : j = i
  · rw [eq, one]
    exact one_mem _
  exact Algebra.subset_adjoin ⟨j, eq, rfl⟩

end Surfaces.Eff
