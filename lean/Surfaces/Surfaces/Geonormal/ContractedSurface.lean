/-
Copyright (c) 2026 The Surfaces contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Surfaces contributors
-/
module

public import Surfaces.Geonormal.Contraction
import Surfaces.Eff.Descent
public import Surfaces.Red.Kummer.Affine.OddPowers
import TauCeti.AlgebraicGeometry.Scheme.SectionsBaseChange
import TauCeti.AlgebraicGeometry.Birational.KrullDimension
import TauCeti.AlgebraicGeometry.Normalization.Finite
import TauCeti.AlgebraicGeometry.Normalization.Modification
import TauCeti.AlgebraicGeometry.Morphisms.CodimensionOne.Normal

/-! # The contracted surface and normalized field extensions in Lemma 7.3 -/

public section
noncomputable section

open CategoryTheory Limits AlgebraicGeometry TauCeti.AlgebraicGeometry Surfaces.Red Surfaces.Eff
open TauCeti.AlgebraicGeometry.LineBundleClass
open Scheme.Modules

namespace Surfaces.Geonormal

universe u
variable {k : Type u} [Field k] {X : Scheme.{u}} [X.Over (Spec (.of k))]
  {h : RegularSurface k X} {ω : InvertibleSheaf X}

namespace BadContraction
variable (c : BadContraction h)

theorem dimension : topologicalKrullDim c.W = 2 := by
  have := h.integral
  have := c.modification
  exact ((IsModification.birational c.π).topologicalKrullDim_eq_of_locallyOfFiniteType
    (c.π ≫ c.W ↘ Spec (.of k)) (c.W ↘ Spec (.of k))).symm.trans h.dimension

theorem constants : Function.Bijective (baseRingToGlobalSections k c.W) := by
  have := h.integral
  have := c.modification
  have := IsSchemeTheoreticallyDominant.of_isDominant c.π
  refine ⟨(baseRingToGlobalSections k c.W).injective, fun b ↦ ?_⟩
  obtain ⟨a, ha⟩ := h.constants.2 (c.π.appTop b)
  refine ⟨a, ?_⟩
  apply c.π.app_injective ⊤
  change c.π.appTop (baseRingToGlobalSections k c.W a) = c.π.appTop b
  rw [← ha, baseRingToGlobalSections_apply, baseRingToGlobalSections_apply,
    ← CommRingCat.comp_apply, ← Scheme.Hom.comp_appTop, c.base]

theorem canonical_trivial (nn : Nonnormal h ω) {L : InvertibleSheaf c.W}
    (crepant : LineBundleClass.pullback c.π (LineBundleClass.mk L) = LineBundleClass.mk ω) :
    LineBundleClass.mk L = 1 := by
  have := h.integral
  have := c.modification
  apply modification_injective c.π
  rw [crepant, pullback_one, nn.picard _ nn.numerical]

/-- Scheme-theoretic dominance survives flat base change. This gives reducedness
of every geometric target without any local complete intersection hypothesis. -/
theorem geometric_integral (nn : Nonnormal h ω) :
    GeometricallyIntegral (c.W ↘ Spec (.of k)) := by
  have := h.integral
  have := c.modification
  have := IsSchemeTheoreticallyDominant.of_isDominant c.π
  constructor
  intro K field a Z fst snd sq
  have : Flat fst := MorphismProperty.of_isPullback sq.flip inferInstance
  have big := (IsPullback.of_hasPullback c.π fst).paste_vert sq
  rw [c.base] at big
  have := nn.integral.geometrically_isIntegral _ _ _ big
  have := IsSchemeTheoreticallyDominant.isReduced (Limits.pullback.snd c.π fst)
  have := (Limits.pullback.snd c.π fst).surjective.irreducibleSpace
    (Limits.pullback.snd c.π fst).continuous
  exact isIntegral_of_irreducibleSpace_of_isReduced Z

end BadContraction

open Scheme.IdealSheafData

/-- Over a separably closed base every integral scheme is geometrically irreducible. -/
theorem irreducible_over_sepClosed [IsSepClosed k] [IsIntegral X] :
    GeometricallyIrreducible (X ↘ Spec (.of k)) := by
  have : GeometricallyIrreducible (X.fromSpecStalk (genericPoint X) ≫ X ↘ Spec (.of k)) := by
    rw [Scheme.fromSpecStalk_genericPoint_comp_over]
    infer_instance
  exact GeometricallyIrreducible.of_comp_isDominant (X.fromSpecStalk (genericPoint X)) _

/-- Odd powers on affine charts force injectivity, including for a field
extension of infinite degree. -/
theorem injective_of_powers {Y : Scheme.{u}} (f : Y ⟶ X) [IsAffineHom f]
    (powers : ∀ {U : X.Opens}, IsAffineOpen U → Nonempty (f ⁻¹ᵁ U) →
      Kummer.OddPowers (f.app U).hom) : Function.Injective f := by
  have spec (x y : Y) (e : f x = f y) : x ⤳ y := by
    rw [specializes_iff_forall_open]
    intro W hw hy
    obtain ⟨_, ⟨U, hu, rfl⟩, h, _⟩ := X.isBasis_affineOpens.exists_subset_of_mem_open
      (Set.mem_univ (f y)) isOpen_univ
    replace hu : IsAffineOpen U := hu
    obtain ⟨b, sub, mem⟩ := (hu.preimage f).exists_basicOpen_le
      (V := ⟨W, hw⟩) ⟨y, hy⟩ h
    obtain ⟨n, hn, a, ha⟩ := powers hu ⟨⟨y, h⟩⟩ b
    have eq : f ⁻¹ᵁ X.basicOpen a = Y.basicOpen b := by
      rw [Scheme.preimage_basicOpen, show f.app U a = b ^ n from ha,
        Scheme.basicOpen_pow _ _ hn.pos]
    apply sub
    rw [← eq] at mem ⊢
    exact (show f x ∈ X.basicOpen a from e.symm ▸ (show f y ∈ X.basicOpen a from mem))
  exact fun x y e ↦ ((spec x y e).antisymm (spec y x e.symm)).eq

variable {K : Type u} [Field K] [Algebra k K]
  (N : NormalizedChange K (Spec.algebraMap k K) (X ↘ Spec (.of k)))

abbrev projection := N.π ≫ Extend.fst k K X

abbrev normalizedOver : N.Y.Over (Spec (.of K)) := ⟨N.π ≫ Extend.base k K X⟩

theorem projection_integral [Algebra.IsAlgebraic k K] : IsIntegralHom (projection N) := by
  have := N.finite
  have : IsIntegralHom (Spec.algebraMap k K) :=
    IsIntegralHom.SpecMap_iff.mpr (algebraMap_isIntegral_iff.mpr inferInstance)
  unfold projection
  infer_instance

set_option backward.isDefEq.respectTransparency.types false in
theorem projection_homeomorph [IsIntegral X] [IsNormalScheme X] [IsProper (X ↘ Spec (.of k))]
    [Algebra.IsAlgebraic k K] [IsPurelyInseparable k K] {p : ℕ} [ExpChar k p] (hp : Odd p) :
    IsHomeomorph (projection N) := by
  let f := X ↘ Spec (.of k)
  let g := Spec.algebraMap k K
  let r := Extend.fst k K X
  have : IsAffineHom r := MorphismProperty.of_isPullback (Extend.square k K X).flip inferInstance
  let I := vanishingIdeal (⊤ : TopologicalSpace.Closeds (Limits.pullback f g : Scheme))
  have : Surjective I.subschemeι := by
    constructor
    rw [← Set.range_eq_univ, I.range_subschemeι, coe_support_vanishingIdeal]
    rfl
  obtain ⟨hi, e, eq⟩ := N.presentation
  let ν := (I.subscheme.fromSpecStalk (genericPoint I.subscheme)).fromNormalization
  have : IsFinite ν :=
    isFinite_fromNormalization_fromSpecStalk_genericPoint_of_locallyOfFiniteType
      (I.subschemeι ≫ Limits.pullback.snd f g)
  let l := I.subschemeι ≫ r
  have : IsIntegral (I.subscheme.fromSpecStalk (genericPoint I.subscheme)).normalization :=
    inferInstance
  have := projection_integral N
  have dom : IsDominant (projection N) := by
    unfold projection
    rw [eq]
    infer_instance
  let q := projection N
  refine isHomeomorph_iff_continuous_isClosedMap_bijective.mpr
    ⟨q.continuous, q.isClosedMap, injective_of_powers q ?_, ?_⟩
  · intro U hU mem
    obtain ⟨⟨x, hx⟩⟩ := mem
    have : Nonempty U := ⟨⟨_, hx⟩⟩
    unfold q projection at hx ⊢
    rw [eq] at hx ⊢
    have : Nonempty (l ⁻¹ᵁ U) := ⟨⟨ν (e.hom x), hx⟩⟩
    have : Nonempty (ν ⁻¹ᵁ l ⁻¹ᵁ U) := ⟨⟨e.hom x, hx⟩⟩
    have := IsNormalScheme.isIntegrallyClosed_of_isAffineOpen hU
    have power : Kummer.OddPowers (r.app U).hom := by
      let _ := Extend.over k K X
      rw [Scheme.Hom.app_eq_appLE]
      exact Kummer.odd_pushout (k := k) (K := K) hp _ _ _
        (isPushout_baseRingToStructurePresheaf_app_of_flat (R := k) (R' := K)
          (Extend.square k K X) hU.isCompact hU.isQuasiSeparated rfl)
    have ht : Kummer.OddPowers (l.app U).hom :=
      power.surj _ (I.subschemeι.app_surjective _ (hU.preimage r))
    have inj : Function.Injective (l.app U).hom := by
      rw [Scheme.Hom.app_eq_appLE]
      exact l.appLE_injective_of_isDominant U _ le_rfl
    have ht' := Kummer.odd_chart ν (hU.preimage l) (l.app U).hom inj ht
    exact ht'.surj _ (e.hom.app_surjective _ ((hU.preimage l).preimage ν))
  · rw [← Set.range_eq_univ, ← q.isClosedMap.isClosed_range.closure_eq]
    exact (IsDominant.denseRange (f := q)).closure_range

section Primes
variable {Y Z : Scheme.{u}} {g : Z ⟶ Y}

/-- A homeomorphism of schemes matches their prime curves in both directions. -/
@[expose] def primeEquiv (e : IsHomeomorph g) : CodimensionOnePoint Z ≃ CodimensionOnePoint Y := by
  let iso : Z ≃o Y :=
    { Equiv.ofBijective g e.bijective with
      map_rel_iff' := by
        intro x y
        change g x ≤ g y ↔ x ≤ y
        rw [Scheme.le_iff_specializes, Scheme.le_iff_specializes]
        exact e.isEmbedding.isInducing.specializes_iff }
  exact iso.toEquiv.subtypeEquiv fun x ↦ by
    change Order.coheight x = 1 ↔ Order.coheight (iso x) = 1
    rw [Order.coheight_orderIso]

theorem primeEquiv_apply (e : IsHomeomorph g) (i : CodimensionOnePoint Z) :
    g i = primeEquiv e i := rfl

open TauCeti.AlgebraicGeometry.Scheme.CartierDivisor

/-- The Cartier multiple of each prime comes from the target. -/
theorem prime_from_target [IsIntegral Y] [IsNormalScheme Y] [IsNoetherian Y]
    [IsIntegral Z] [IsNormalScheme Z] [IsNoetherian Z] [IsDominant g]
    (homeo : IsHomeomorph g)
    (twice : ∀ W : SchemeWeilDivisor Y,
      ∃ Q : Scheme.CartierDivisor Y, Q.toWeilDivisor = (2 : ℤ) • W) :
    ∀ a : CodimensionOnePoint Z, ∃ (n : ℕ) (P : Scheme.CartierDivisor Z)
      (L : LineBundleClass Y), 0 < n ∧ P.toWeilDivisor = n • Finsupp.single a 1 ∧
        P.toLineBundleClass = pullback g L := by
  classical
  intro a
  let j := primeEquiv homeo
  obtain ⟨Q, eq⟩ := twice (Finsupp.single (j a) 1)
  obtain ⟨P, rep, orders⟩ := dominant_pullback g Q
  choose e pos scale using fun i ↦ order_scale g i (j i) (primeEquiv_apply homeo i)
  refine ⟨(e a * 2).toNat, P, _, by have := pos a; omega, Finsupp.ext fun i ↦ ?_, rep⟩
  obtain ⟨u, hu⟩ := exists_isLocalEquationAt Q (g i)
  rw [orders i u hu, scale, ← local_equation_ord Q (j i) hu, eq, Finsupp.smul_apply,
    Finsupp.smul_apply, smul_eq_mul, nsmul_eq_mul, Int.toNat_of_nonneg (by have := pos a; omega)]
  by_cases h : a = i
  · subst i
    simp
  simp [h, j.injective.ne h]

/-- Pulling a Cartier double back along a dominant homeomorphism gives
a positive Cartier multiple of each prime on the source. -/
theorem cartier_of_doubles [IsIntegral Y] [IsNormalScheme Y] [IsNoetherian Y]
    [IsIntegral Z] [IsNormalScheme Z] [IsNoetherian Z] [IsDominant g]
    (homeo : IsHomeomorph g)
    (twice : ∀ W : SchemeWeilDivisor Y,
      ∃ Q : Scheme.CartierDivisor Y, Q.toWeilDivisor = (2 : ℤ) • W) :
    Exceptional.CartierMultiples Z := by
  intro a
  obtain ⟨n, P, _, pos, eq, _⟩ := prime_from_target homeo twice a
  exact ⟨n, P, pos, eq⟩

end Primes
end Surfaces.Geonormal
