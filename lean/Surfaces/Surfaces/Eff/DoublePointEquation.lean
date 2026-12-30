/-
Copyright (c) 2026 The Surfaces contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Surfaces contributors
-/
module

public import Surfaces.Eff.SurfacePresentation
public import Surfaces.Eff.DoublePointChart
public import Surfaces.Eff.ExceptionalSquare
public import Surfaces.Eff.QuadraticLayer

/-! # Hypersurface equations and uniform bounds at singular stalks -/

public section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry IsLocalRing Surfaces.Red

namespace Surfaces.Eff

universe u

variable {k : Type u} [Field k] [Infinite k]

theorem RationalModel.singular_equation
    {X : Scheme.{u}} [X.Over (Spec (.of k))] (h : RationalModel (X ↘ Spec (.of k)))
    (L : InvertibleSheaf X) (can : IsCanonical k X L)
    (x : X) (sing : ¬ IsRegularLocalRing (X.presheaf.stalk x)) :
    ∃ (S : Type u) (_ : CommRing S) (_ : Algebra k S) (_ : Algebra.EssFiniteType k S)
      (_ : IsRegularLocalRing S) (f : S), ringKrullDim S = 3 ∧ f ≠ 0 ∧
        f ∈ maximalIdeal S ^ 2 ∧ Nonempty ((S ⧸ Ideal.span {f}) ≃+* X.presheaf.stalk x) := by
  have := h.integral
  have := h.normal
  have := h.proper
  have := isNoetherian_of_finiteType (X ↘ Spec (.of k))
  have cl := h.singular_closed x sing
  have two := (ringKrullDim_stalk_eq_topologicalKrullDim_of_isClosed
    (X ↘ Spec (.of k)) cl).trans h.dim
  obtain ⟨U, aff, mem, _⟩ := exists_isAffineOpen_mem_and_subset (TopologicalSpace.Opens.mem_top x)
  let g := X ↘ Spec (.of k)
  let _ := ((Scheme.ΓSpecIso (.of k)).inv ≫ g.appLE ⊤ U le_top).hom.toAlgebra
  have : Algebra.FiniteType k Γ(X, U) := g.finiteType_ΓSpecIso_inv_comp_appLE aff
  let _ := TopCat.Presheaf.algebra_section_stalk X.presheaf (⟨x, mem⟩ : U)
  have := aff.isLocalization_stalk ⟨x, mem⟩
  let _ := ((algebraMap Γ(X,U) (X.presheaf.stalk x)).comp (algebraMap k Γ(X,U))).toAlgebra
  have : IsScalarTower k Γ(X,U) (X.presheaf.stalk x) := .of_algebraMap_eq fun _ ↦ rfl
  have : Algebra.EssFiniteType Γ(X,U) (X.presheaf.stalk x) :=
    .of_isLocalization _ (aff.primeIdealOf ⟨x,mem⟩).asIdeal.primeCompl
  have := Algebra.EssFiniteType.comp k Γ(X,U) (X.presheaf.stalk x)
  apply DoublePoint.hypersurface k _ two
  rw [spanFinrank_maximalIdeal_eq_finrank_cotangentSpace]
  exact h.embedding_three L can x sing

open Scheme.IdealSheafData in
/-- Every hypersurface presentation in a regular threefold has order at most two. -/
theorem RationalModel.equation_not_cubic
    {Y : Scheme.{u}} [Y.Over (Spec (.of k))] (h : RationalModel (Y ↘ Spec (.of k)))
    (L : InvertibleSheaf Y) (can : IsCanonical k Y L)
    (y : Y) (sing : ¬ IsRegularLocalRing (Y.presheaf.stalk y))
    {S : Type u} [CommRing S] [IsRegularLocalRing S] (dim : ringKrullDim S = 3)
    {f : S} (e : (S ⧸ Ideal.span {f}) ≃+* Y.presheaf.stalk y) :
    f ∉ maximalIdeal S ^ 3 := by
  obtain ⟨W, aff, hy, _⟩ := exists_isAffineOpen_mem_and_subset (TopologicalSpace.Opens.mem_top y)
  let U : Y.affineOpens := ⟨W, aff⟩
  let I := (Y.fromSpecResidueField y).ker.ideal U
  have cl := h.singular_closed y sing
  have mx : I.IsMaximal := point_maximal y cl U hy
  have mem : y ∈ (Y.fromSpecResidueField y).ker.support := by
    apply (Y.fromSpecResidueField y).range_subset_ker_support
    rw [Scheme.range_fromSpecResidueField]
    exact Set.mem_singleton _
  have z := (mem_support_iff_of_mem (U := U) hy).mp mem
  have eq : I = (aff.primeIdealOf ⟨y, hy⟩).asIdeal := by
    apply mx.eq_of_le (Ideal.IsPrime.ne_top inferInstance)
    intro x hx
    by_contra bad
    exact (Y.mem_zeroLocus_iff _ _).mp z x hx
      ((aff.mem_basicOpen_iff_notMem_primeIdealOf ⟨y, hy⟩ x).mpr bad)
  let _ := Y.presheaf.algebra_section_stalk (⟨y, hy⟩ : U.val)
  have : IsLocalization.AtPrime (Y.presheaf.stalk y) I := by
    have pr : I.primeCompl = (aff.primeIdealOf ⟨y, hy⟩).asIdeal.primeCompl := by
      ext r
      change r ∉ I ↔ r ∉ _
      rw [eq]
      rfl
    change IsLocalization I.primeCompl (Y.presheaf.stalk y)
    rw [pr]
    exact aff.isLocalization_stalk ⟨y, hy⟩
  let g := e.toRingHom.comp (Ideal.Quotient.mk (Ideal.span {f}))
  intro cubic
  apply DoublePoint.not_cubic I dim g (e.surjective.comp Ideal.Quotient.mk_surjective)
    (h.square_length L can y sing U hy)
  intro x hx
  have hx' : x ∈ Ideal.span {f} :=
    Ideal.Quotient.eq_zero_iff_mem.mp
      (e.injective ((RingHom.mem_ker.mp hx).trans (map_zero e).symm))
  exact (Ideal.span_singleton_le_iff_mem _).mpr cubic hx'

/-- A quadratic equation and a uniform fixed-parameter bound at the parent of a singular step. -/
theorem DoublePointStep.bounded_quadratic_equation {A B : StalkClass.{u}}
    (step : DoublePointStep k B A)
    (p : ℕ) [Fact p.Prime] [CharP k p] :
    ∃ (S : Type u) (_ : CommRing S) (_ : Algebra k S) (_ : Algebra.EssFiniteType k S)
      (_ : IsRegularLocalRing S) (f : S), ringKrullDim S = 3 ∧ f ≠ 0 ∧
        f ∈ maximalIdeal S ^ 2 ∧ f ∉ maximalIdeal S ^ 3 ∧ A = Quot.mk _ (.of (S ⧸ Ideal.span {f})) ∧
        ∃ N : ℕ, ∀ x ∈ maximalIdeal S, ∀ n, DoublePoint.Tail x f n → n < N := by
  cases step with
  | @over X base h L can x sing three z above bad =>
    have := h.integral
    have := h.normal
    have := h.proper
    obtain ⟨S, _, _, _, _, f, dim, nz, sq, ⟨e⟩⟩ := h.singular_equation L can x sing
    have : IsDomain (S ⧸ Ideal.span {f}) := Function.Injective.isDomain e e.injective
    have : IsIntegrallyClosed (S ⧸ Ideal.span {f}) := IsIntegrallyClosed.of_equiv e.symm
    have d := (ringKrullDim_eq_of_ringEquiv e).trans
      ((ringKrullDim_stalk_eq_topologicalKrullDim_of_isClosed
        (X ↘ Spec (.of k)) (h.singular_closed x sing)).trans h.dim)
    refine ⟨S, inferInstance, inferInstance, inferInstance, inferInstance, f, dim, nz, sq,
      h.equation_not_cubic L can x sing dim e, Quot.sound ?_, DoublePoint.bounded_tail k p nz d⟩
    exact ⟨e.symm.toCommRingCatIso⟩

/-- The parent of each singular step admits an equation with bounded fixed-parameter tails. -/
theorem DoublePointStep.bounded_equation {A B : StalkClass.{u}} (step : DoublePointStep k B A)
    (p : ℕ) [Fact p.Prime] [CharP k p] :
    ∃ (S : Type u) (_ : CommRing S) (_ : Algebra k S) (_ : Algebra.EssFiniteType k S)
      (_ : IsRegularLocalRing S) (f : S), ringKrullDim S = 3 ∧ f ≠ 0 ∧
        f ∈ maximalIdeal S ^ 2 ∧ A = Quot.mk _ (.of (S ⧸ Ideal.span {f})) ∧
        ∃ N : ℕ, ∀ x ∈ maximalIdeal S, ∀ n, DoublePoint.Tail x f n → n < N := by
  obtain ⟨S, _, _, _, _, f, dim, nz, sq, _, rest⟩ := step.bounded_quadratic_equation p
  exact ⟨S, inferInstance, inferInstance, inferInstance, inferInstance, f, dim, nz, sq, rest⟩

end Surfaces.Eff
