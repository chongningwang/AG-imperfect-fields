/-
Copyright (c) 2026 The Surfaces contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Surfaces contributors
-/
module

public import Surfaces.Eff.StrictTransform
public import Surfaces.Eff.DoublePointEquation
import TauCeti.RingTheory.RegularLocalRing.Basic
import Mathlib.RingTheory.RingHom.Surjective
import Mathlib.RingTheory.Localization.Algebra

/-! # Local equations of the children in a branch of double points -/

public section

open IsLocalRing CategoryTheory

namespace Surfaces.Eff

universe u

open QuadraticTransform

namespace DoublePoint

variable {S A : Type u} [CommRing S] [CommRing A]

theorem local_quotient (p : S →+* A) (onto : Function.Surjective p)
    {t : S} (ker : RingHom.ker p = Ideal.span {t}) (P : PrimeSpectrum A) :
    let Q := P.asIdeal.comap p
    let l := algebraMap S (Localization.AtPrime Q)
    ∃ e : (Localization.AtPrime Q ⧸ Ideal.span {l t}) ≃+* Localization.AtPrime P.asIdeal,
      ∀ a, e (Ideal.Quotient.mk _ (l a)) =
        algebraMap A (Localization.AtPrime P.asIdeal) (p a) := by
  intro Q l
  let r := Localization.localRingHom Q P.asIdeal p rfl
  have surj : Function.Surjective r := RingHom.surjective_localRingHom_of_surjective p onto _
  have eq : RingHom.ker r = Ideal.span {l t} := by
    have h : Q.primeCompl.map p = P.asIdeal.primeCompl :=
      Submonoid.map_comap_eq_of_surjective onto P.asIdeal.primeCompl
    have k : RingHom.ker r = (RingHom.ker p).map l :=
      IsLocalization.ker_map (S := Localization.AtPrime Q) (Localization.AtPrime P.asIdeal) p h
    rw [k, ker, Ideal.map_span, Set.image_singleton]
  rw [← eq]
  exact ⟨RingHom.quotientKerEquivOfSurjective surj,
    fun a ↦ Localization.localRingHom_to_map Q P.asIdeal p rfl a⟩

/-- The local hypersurface defined by a single equation. -/
abbrev Hypersurface (t : S) := S ⧸ Ideal.span {t}

/-- At any point of the surface chart the ambient localization modulo the
transformed equation gives the surface local ring, with the base maps identified. -/
theorem local_chart_quotient [IsRegularLocalRing S] [IsLocalRing A] [IsDomain A]
    {x f : S} (g : S →+* A) (surj : Function.Surjective g)
    (ker : RingHom.ker g = Ideal.span {f}) (hx : x ∈ maximalIdeal S) (nz : g x ≠ 0)
    (sq : f ∈ maximalIdeal S ^ 2) (quad : f ∉ maximalIdeal S ^ 3)
    (P : PrimeSpectrum (Chart (g x))) (mx : P.asIdeal.IsMaximal)
    (above : algebraMap A (Chart (g x)) (g x) ∈ P.asIdeal) :
    ∃ Q : PrimeSpectrum (Chart x), Q.asIdeal.IsMaximal ∧
      algebraMap S (Chart x) x ∈ Q.asIdeal ∧
      let i := (algebraMap (Chart x) (Localization.AtPrime Q.asIdeal)).comp
        (algebraMap S (Chart x))
      ∃ t : Localization.AtPrime Q.asIdeal, i f = i x ^ 2 * t ∧
        ∃ e : Hypersurface t ≃+*
          Localization.AtPrime P.asIdeal, ∀ a, e (Ideal.Quotient.mk _ (i a)) =
            algebraMap (Chart (g x)) (Localization.AtPrime P.asIdeal)
              (algebraMap A (Chart (g x)) (g a)) := by
  obtain ⟨p, onto, comm⟩ := chart_surjection g surj hx
  obtain ⟨t, eq⟩ := chart_equation hx sq
  have k := chart_kernel g ker hx nz sq quad p comm eq
  let Q := PrimeSpectrum.comap p P
  have mem : algebraMap S (Chart x) x ∈ Q.asIdeal := by
    change p _ ∈ P.asIdeal
    rwa [comm]
  refine ⟨Q, Ideal.comap_isMaximal_of_surjective p onto, mem, ?_⟩
  intro i
  obtain ⟨e, he⟩ := local_quotient p onto k P
  refine ⟨algebraMap (Chart x) (Localization.AtPrime Q.asIdeal) t, ?_, e, fun a ↦ ?_⟩
  · simp only [i, RingHom.comp_apply, eq, map_mul, map_pow]
  · exact (he _).trans (congrArg _ (comm a))

/-- A chart meeting the closed fibre must have a denominator of order one. -/
theorem chart_parameter [IsLocalRing S] {x : S} (hx : x ∈ maximalIdeal S)
    (P : PrimeSpectrum (Chart x)) (above : algebraMap S (Chart x) x ∈ P.asIdeal) :
    x ∉ maximalIdeal S ^ 2 := by
  intro sq
  obtain ⟨w, hw⟩ := chart_equation hx sq
  let i := algebraMap S (Chart x)
  have reg : IsRegular (i x) := Ideal.isRegular_algebraMap_affineBlowup
  have eq : 1 = i x * w := by
    apply reg.left
    change i x * 1 = i x * (i x * w)
    rw [mul_one, ← mul_assoc, ← pow_two]
    exact hw
  exact P.isPrime.ne_top ((Ideal.eq_top_iff_one _).mpr (eq.symm ▸ P.asIdeal.mul_mem_right w above))

end DoublePoint

private theorem stalk_class_iso {R T : CommRingCat.{u}}
    (h : (Quot.mk _ R : StalkClass) = Quot.mk _ T) : Nonempty (R ≃+* T) := by
  let s : Setoid CommRingCat.{u} :=
    { r := fun A B ↦ Nonempty (A ≅ B)
      iseqv := ⟨fun A ↦ ⟨Iso.refl A⟩, fun ⟨e⟩ ↦ ⟨e.symm⟩,
        fun ⟨e⟩ ⟨d⟩ ↦ ⟨e ≪≫ d⟩⟩ }
  obtain ⟨e⟩ : Nonempty (R ≅ T) := Quotient.exact (s := s) h
  exact ⟨e.commRingCatIsoToRingEquiv⟩

open DoublePoint

open AlgebraicGeometry TauCeti.AlgebraicGeometry Surfaces.Red in
private theorem model_order {k : Type u} [Field k] [Infinite k]
    {X : Scheme.{u}} [X.Over (Spec (.of k))] (h : RationalModel (X ↘ Spec (.of k)))
    (L : InvertibleSheaf X) (can : IsCanonical k X L) (y : X)
    (sing : ¬ IsRegularLocalRing (X.presheaf.stalk y))
    {S : Type u} [CommRing S] [IsRegularLocalRing S] {f : S}
    (dim : ringKrullDim S = 3) (parent : stalkClass X y = Quot.mk _ (.of (Hypersurface f))) :
    f ∈ maximalIdeal S ^ 2 ∧ f ∉ maximalIdeal S ^ 3 := by
  obtain ⟨e⟩ := stalk_class_iso (R := .of (Hypersurface f)) (T := X.presheaf.stalk y)
    parent.symm
  refine ⟨?_, h.equation_not_cubic L can y sing dim e⟩
  have mem : f ∈ maximalIdeal S := by
    let g := e.toRingHom.comp (Ideal.Quotient.mk (Ideal.span {f}))
    apply le_maximalIdeal (RingHom.ker_ne_top g)
    rw [RingHom.mem_ker, RingHom.comp_apply, Ideal.Quotient.eq_zero_iff_mem.mpr
      (Ideal.mem_span_singleton_self f), map_zero]
  by_contra linear
  have := TauCeti.IsRegularLocalRing.quotient_span_singleton mem linear
  exact sing (IsRegularLocalRing.of_ringEquiv (R := S ⧸ Ideal.span {f}) e)

/-- In any regular threefold presentation of the parent the equation has
order exactly two. This also applies to a child when the branch continues. -/
theorem DoublePointStep.parent_order {k : Type u} [Field k] [Infinite k]
    {A B : StalkClass.{u}} (step : DoublePointStep k B A)
    {S : Type u} [CommRing S] [IsRegularLocalRing S] {f : S}
    (dim : ringKrullDim S = 3) (parent : A = Quot.mk _ (.of (Hypersurface f))) :
    f ∈ maximalIdeal S ^ 2 ∧ f ∉ maximalIdeal S ^ 3 := by
  cases step with
  | @over X base h L can y sing three z above bad =>
    exact model_order h L can y sing dim parent

open AlgebraicGeometry TauCeti.AlgebraicGeometry Surfaces.Red in
/-- The singular child has order two even at the end of a finite branch. -/
theorem DoublePointStep.child_order {k : Type u} [Field k] [Infinite k]
    {A B : StalkClass.{u}} (step : DoublePointStep k B A)
    {S : Type u} [CommRing S] [IsRegularLocalRing S] {f : S}
    (dim : ringKrullDim S = 3) (child : B = Quot.mk _ (.of (Hypersurface f))) :
    f ∈ maximalIdeal S ^ 2 ∧ f ∉ maximalIdeal S ^ 3 := by
  cases step with
  | @over X base h L can y sing three z above bad =>
    let J := (X.fromSpecResidueField y).ker
    let g := J.blowupToBase
    have t : SingularPointTower g := by
      simpa only [Category.comp_id] using
        SingularPointTower.step .id y (h.singular_closed y sing) sing
    let _ : J.blowup.Over (Spec (.of k)) := ⟨g ≫ X ↘ Spec (.of k)⟩
    exact model_order (h.tower t.closed).2 _ (h.crepant_tower L can t) z bad dim child

/-- Transport a step to any quadratic presentation of its parent. The child is
the localization of the strict transform at a closed point over the centre. -/
theorem DoublePointStep.strict_transform {k : Type u} [Field k] [Infinite k]
    {A B : StalkClass.{u}} (step : DoublePointStep k B A)
    {S : Type u} [CommRing S] [IsRegularLocalRing S] {f : S}
    (sq : f ∈ maximalIdeal S ^ 2) (quad : f ∉ maximalIdeal S ^ 3)
    (parent : A = Quot.mk _ (.of (Hypersurface f))) :
    ∃ x ∈ maximalIdeal S, x ∉ maximalIdeal S ^ 2 ∧
      ∃ Q : PrimeSpectrum (Chart x), Q.asIdeal.IsMaximal ∧
        algebraMap S (Chart x) x ∈ Q.asIdeal ∧
        let i := (algebraMap (Chart x) (Localization.AtPrime Q.asIdeal)).comp
          (algebraMap S (Chart x))
        ∃ t : Localization.AtPrime Q.asIdeal, i f = i x ^ 2 * t ∧
          B = Quot.mk _ (.of (Hypersurface t)) := by
  obtain ⟨R, _, _, _, _, hr, _, _, s, hs, j, P, mx, above, child, _, _⟩ := step.chart
  obtain ⟨e⟩ := stalk_class_iso (parent.symm.trans hr)
  let g : S →+* R := e.toRingHom.comp (Ideal.Quotient.mk (Ideal.span {f}))
  have surj : Function.Surjective g := e.surjective.comp Ideal.Quotient.mk_surjective
  have ker : RingHom.ker g = Ideal.span {f} := by
    ext a
    rw [RingHom.mem_ker]
    change e (Ideal.Quotient.mk _ a) = 0 ↔ _
    rw [← map_zero e, e.injective.eq_iff, Ideal.Quotient.eq_zero_iff_mem]
  have mem : s j ∈ maximalIdeal R := hs ▸ Ideal.subset_span ⟨j, rfl⟩
  generalize s j = y at mem P mx above child
  obtain ⟨x, rfl⟩ := surj y
  have hx : x ∈ maximalIdeal S := (mem_maximalIdeal x).mpr fun u ↦
    (mem_maximalIdeal _).mp mem (u.map g)
  have hit : algebraMap R (Chart (g x)) (g x) ∈ P.asIdeal := by
    change g x ∈ (PrimeSpectrum.comap (algebraMap R (Chart (g x))) P).asIdeal
    rw [above]
    exact mem
  have param := chart_parameter mem P hit
  have nz : g x ≠ 0 := fun h ↦ param (h.symm ▸ zero_mem _)
  obtain ⟨Q, maxQ, atQ, t, eq, d, _⟩ := local_chart_quotient g surj ker hx nz sq quad P mx hit
  refine ⟨x, hx, chart_parameter hx Q atQ, Q, maxQ, atQ, t, eq, child.trans (Quot.sound ?_)⟩
  exact ⟨d.symm.toCommRingCatIso⟩

end Surfaces.Eff
