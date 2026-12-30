/-
Copyright (c) 2026 The Surfaces contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Surfaces contributors
-/
module

public import Surfaces.Eff.RegularThreefoldChart
import all Surfaces.Eff.LocalStrictTransform

/-! # Following a singular point in a prescribed system of parameters -/

public section

open IsLocalRing CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry Surfaces.Red

namespace Surfaces.Eff

universe u

open QuadraticTransform

namespace DoublePoint

variable {S : Type u} [CommRing S] [IsLocalRing S]

/-- The singular child lies in this chart. The transformed equation is
recorded before localization, with order at least two at the point. -/
@[expose] def OnChart (x f : S) (B : StalkClass.{u}) : Prop :=
  let i := algebraMap S (Chart x)
  ∃ P : PrimeSpectrum (Chart x), P.asIdeal.IsMaximal ∧ i x ∈ P.asIdeal ∧
    ∃ t ∈ P.asIdeal ^ 2, i f = i x ^ 2 * t ∧
      B = Quot.mk _ (.of (Hypersurface (algebraMap (Chart x) (Localization.AtPrime P.asIdeal) t)))

end DoublePoint

open DoublePoint

variable {k : Type u} [Field k] [Infinite k] {A B : StalkClass.{u}}

private theorem lift_chart (step : DoublePointStep k B A)
    {S : Type u} [CommRing S] [IsRegularLocalRing S] {f x : S}
    (dim : ringKrullDim S = 3) (parent : A = Quot.mk _ (.of (Hypersurface f)))
    {R : Type u} [CommRing R] [IsLocalRing R] [IsDomain R]
    (g : S →+* R) (surj : Function.Surjective g) (ker : RingHom.ker g = Ideal.span {f})
    (hx : x ∈ maximalIdeal S)
    (P : PrimeSpectrum (Chart (g x))) (mx : P.asIdeal.IsMaximal)
    (hit : algebraMap R (Chart (g x)) (g x) ∈ P.asIdeal)
    (child : B = Quot.mk _ (.of (Localization.AtPrime P.asIdeal))) :
    OnChart x f B := by
  obtain ⟨sq, quad⟩ := step.parent_order dim parent
  have mem : g x ∈ maximalIdeal R := by
    rw [← map_maximalIdeal_of_surjective g surj]
    exact Ideal.mem_map_of_mem g hx
  have nz : g x ≠ 0 := fun h ↦ chart_parameter mem P hit (h.symm ▸ zero_mem _)
  obtain ⟨Q, maxQ, atQ, t, eq, d, _⟩ := local_chart_quotient g surj ker hx nz sq quad P mx hit
  have param := chart_parameter hx Q atQ
  obtain ⟨reg, three, _, _⟩ := DoublePoint.regular_chart dim hx param Q maxQ atQ
  let T := Localization.AtPrime Q.asIdeal
  let l := algebraMap (Chart x) T
  have cl : B = Quot.mk _ (.of (Hypersurface t)) :=
    child.trans (Quot.sound ⟨d.symm.toCommRingCatIso⟩)
  obtain ⟨s, hs⟩ := chart_equation hx sq
  have same : t = l s := by
    obtain ⟨dom, nonzero⟩ := chart_denominator (x := x) (fun h ↦ nz (by rw [h, map_zero])) Q
    apply mul_left_cancel₀ (pow_ne_zero 2 nonzero)
    rw [← eq]
    simp only [RingHom.comp_apply, hs, map_mul, map_pow, l, T]
  subst t
  refine ⟨Q, maxQ, atQ, s, ?_, hs, cl⟩
  rw [← IsLocalization.AtPrime.under_maximalIdeal_pow Q.asIdeal T 2]
  exact (step.child_order three cl).1

/-- A prescribed triple of generators covers the next singular centre. -/
theorem DoublePointStep.charts {S : Type u} [CommRing S] [IsRegularLocalRing S]
    {f x y z : S} (step : DoublePointStep k B A) (dim : ringKrullDim S = 3)
    (parent : A = Quot.mk _ (.of (Hypersurface f)))
    (gen : Ideal.span {x,y,z} = maximalIdeal S) :
    OnChart x f B ∨ OnChart y f B ∨ OnChart z f B := by
  have st := step
  cases step with
  | @over X base h L can a sing three b above bad =>
    have := h.integral
    have := h.proper
    let R := X.presheaf.stalk a
    obtain ⟨e⟩ := stalk_class_iso (R := .of (Hypersurface f)) (T := R) parent.symm
    let g : S →+* R := e.toRingHom.comp (Ideal.Quotient.mk (Ideal.span {f}))
    have surj : Function.Surjective g := e.surjective.comp Ideal.Quotient.mk_surjective
    have ker : RingHom.ker g = Ideal.span {f} := by
      ext r
      rw [RingHom.mem_ker]
      change e (Ideal.Quotient.mk _ r) = 0 ↔ _
      rw [← map_zero e, e.injective.eq_iff, Ideal.Quotient.eq_zero_iff_mem]
    let v : Fin 3 → S := ![x,y,z]
    have hv : Set.range v = {x,y,z} := by
      ext r
      simp [v, eq_comm]
      tauto
    let s := g ∘ v
    have hs : Ideal.span (Set.range s) = maximalIdeal R := by
      rw [Set.range_comp, hv, ← Ideal.map_span, gen, map_maximalIdeal_of_surjective _ surj]
    have cl := h.singular_closed a sing
    let π := (X.fromSpecResidueField a).ker.blowupToBase
    obtain ⟨j, c, (P : PrimeSpectrum (Chart (s j))), rfl⟩ :=
      double_point_chart a cl s hs b above
    have closed := (h.point a cl).2.singular_closed _ bad
    have cp : IsClosed {P} := by
      have eq : c.j ⁻¹' {c.j P} = {P} := by
        ext q
        exact c.j.isEmbedding.injective.eq_iff
      exact (congrArg IsClosed eq).mp (closed.preimage c.j.continuous)
    have over : PrimeSpectrum.comap (algebraMap R (Chart (s j))) P = closedPoint R := by
      apply (X.fromSpecStalk a).isEmbedding.injective
      change (Spec.map (CommRingCat.ofHom (algebraMap R (Chart (s j)))) ≫ X.fromSpecStalk a) P = _
      rw [← c.over, Scheme.fromSpecStalk_closedPoint]
      exact above
    have hit : algebraMap R (Chart (s j)) (s j) ∈ P.asIdeal := by
      change s j ∈ (PrimeSpectrum.comap (algebraMap R (Chart (s j))) P).asIdeal
      rw [over]
      change s j ∈ maximalIdeal R
      exact hs ▸ Ideal.subset_span ⟨j, rfl⟩
    obtain ⟨d, _⟩ := c.compare P above ⊤
    have hj : v j ∈ maximalIdeal S := by rw [← gen, ← hv]; exact Ideal.subset_span ⟨j,rfl⟩
    have r := lift_chart st dim parent g surj ker hj P
      (P.isClosed_singleton_iff_isMaximal.mp cp) hit (Quot.sound ⟨d.toCommRingCatIso⟩)
    rcases (show v j ∈ ({x,y,z} : Set S) by rw [← hv]; exact ⟨j,rfl⟩) with h | h | h
    · exact Or.inl (h ▸ r)
    · exact Or.inr (Or.inl (h ▸ r))
    · exact Or.inr (Or.inr ((Set.mem_singleton_iff.mp h) ▸ r))

end Surfaces.Eff
