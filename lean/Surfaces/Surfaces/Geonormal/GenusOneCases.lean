/-
Copyright (c) 2026 The Surfaces contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Surfaces contributors
-/
module

public import Surfaces.Geonormal.AdditiveReduction
public import Surfaces.Geonormal.NonnormalCases
public import Surfaces.Eff.Geometric
import Surfaces.Inseparable.Normality.Scheme
import TauCeti.AlgebraicGeometry.Morphisms.Smooth.Locus.Basic
import TauCeti.AlgebraicGeometry.Scheme.StalkSpecializes
import Mathlib.FieldTheory.PurelyInseparable.Basic

/-! # From the closed fibres to geometric normality in Proposition 5.2 -/

public section
noncomputable section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry Surfaces.Red Surfaces.Eff

namespace Surfaces.Geonormal.GenusOne

universe u
variable {k : Type u} [Field k] {X B : Scheme.{u}} [X.Over (Spec (.of k))]
  [B.Over (Spec (.of k))] {p : ℕ}

/-- The hypotheses from the local reduction theorems are needed only at closed
points. Normality at their generizations follows by localization. -/
theorem normal_of_closed_stalks {Z : Scheme.{u}} [IsIntegral Z] [CompactSpace Z]
    (closed : ∀ z : Z, IsClosed {z} → IsIntegrallyClosed (Z.presheaf.stalk z)) :
    IsNormalScheme Z := by
  refine isNormalScheme_iff_forall_stalk.mpr fun x ↦ ⟨inferInstance, ?_⟩
  obtain ⟨z, hz, cl⟩ := isClosed_closure.exists_closed_singleton
    (Set.singleton_nonempty x).closure
  have sp := specializes_iff_mem_closure.mpr hz
  have := closed z cl
  let _ := (Z.presheaf.stalkSpecializes sp).hom.toAlgebra
  have := Scheme.isLocalization_stalkSpecializes sp
  exact isIntegrallyClosed_of_isLocalization _ _ (Ideal.primeCompl_le_nonZeroDivisors
    ((IsLocalRing.maximalIdeal _).comap (Z.presheaf.stalkSpecializes sp).hom))

variable [IsProper (X ↘ Spec (.of k))]

/-- Smooth points contribute normal local rings over the algebraic closure. -/
theorem normal_at_smooth (z : Extend k (AlgebraicClosure k) X)
    (sm : Extend.fst k (AlgebraicClosure k) X z ∈ (X ↘ Spec (.of k)).smoothLocus) :
    IsIntegrallyClosed ((Extend k (AlgebraicClosure k) X).presheaf.stalk z) := by
  let q := Extend.base k (AlgebraicClosure k) X
  have hz : z ∈ q.smoothLocus :=
    Scheme.Hom.preimage_smoothLocus_le_smoothLocus_pullback_snd
      (X ↘ Spec (.of k)) (Spec.algebraMap k (AlgebraicClosure k)) sm
  have := q.smooth_smoothLocus_ι_comp
  have := LocallyOfFiniteType.isLocallyNoetherian (q.smoothLocus.ι ≫ q)
  have : TauCeti.AlgebraicGeometry.IsRegular q.smoothLocus :=
    ⟨isRegularLocalRing_stalk_of_smooth (q.smoothLocus.ι ≫ q)⟩
  have hn : IsNormalScheme q.smoothLocus := TauCeti.AlgebraicGeometry.IsRegular.isNormal
  exact ((q.smoothLocus.ι.isDomain_and_isIntegrallyClosed_stalk_iff_of_isOpenImmersion
    ⟨z, hz⟩).mpr (isNormalScheme_iff_forall_stalk.mp hn _)).2

/-- The two additive subcases correspond to the two tame changes in Lemma 5.9. -/
inductive Reduction
  | good
  | multiplicative
  | additiveGood (Y : GoodChange) (n : ℕ)
  | additiveMultiplicative (a b bP wX : ℕ)

variable (k) (f : X ⟶ B)

/-- Smoothness of the total space over the ground field along one fibre. -/
@[expose] def SmoothAlong (P : B) : Prop :=
  ∀ x : X, f x = P → x ∈ (X ↘ Spec (.of k)).smoothLocus

/-- A base point is rational if it lies on a section over the field. -/
@[expose] def RationalBasePoint (P : B) : Prop :=
  ∃ s : Spec (.of k) ⟶ B, s ≫ B ↘ Spec (.of k) = 𝟙 _ ∧ P ∈ Set.range s

variable [IsLocallyNoetherian B] [IsProper f]

/-- Inputs for a single closed fibre. The reduction type and the tame data
are supplied by the geometry of the Jacobian. In the additive cases the last
implications include the local smoothness criteria and descent of Lemma 5.12. -/
@[expose] def FibreInput (p : ℕ) (P : B) : Reduction → Prop
  | .good => SmoothAlong k f P
  | .multiplicative =>
    ∀ x : X, f x = P → x ∉ (X ↘ Spec (.of k)).smoothLocus →
      p ≤ 23 ∧ ¬ RationalBasePoint k P ∧ x ∉ f.smoothLocus ∧
      ∀ z : Extend k (AlgebraicClosure k) X, Extend.fst k (AlgebraicClosure k) X z = x →
        IsIntegrallyClosed ((Extend k (AlgebraicClosure k) X).presheaf.stalk z)
  | .additiveGood Y n => LocalBounds p n Y.b ∧ (Y.b = 0 → SmoothAlong k f P)
  | .additiveMultiplicative a b bP wX =>
    bP ≤ 1 ∧ b + wX = 2 * bP + 1 ∧ a = b ∧ (a < p - 1 → SmoothAlong k f P)

variable {k f} [Fact p.Prime] (large : 13 ≤ p) (r : B → Reduction)
  (cases : ∀ P : B, IsClosed {P} → FibreInput k f p P (r P))

include large cases in
/-- The only possible nonsmooth points over closed base points are in the
multiplicative case. Both additive alternatives are excluded numerically. -/
theorem nonsmooth {x : X} (cl : IsClosed {f x}) (bad : x ∉ (X ↘ Spec (.of k)).smoothLocus) :
    r (f x) = .multiplicative ∧ p ≤ 23 ∧ ¬ RationalBasePoint k (f x) ∧ x ∉ f.smoothLocus ∧
      ∀ z : Extend k (AlgebraicClosure k) X, Extend.fst k (AlgebraicClosure k) X z = x →
        IsIntegrallyClosed ((Extend k (AlgebraicClosure k) X).presheaf.stalk z) := by
  have h := cases (f x) cl
  cases e : r (f x) with
  | good =>
    rw [e, FibreInput] at h
    exact (bad (h x rfl)).elim
  | multiplicative =>
    rw [e, FibreInput] at h
    exact ⟨rfl, h x rfl bad⟩
  | additiveGood Y n =>
    rw [e, FibreInput] at h
    exact (bad (h.2 (Y.zero_of_thirteen Fact.out large h.1) x rfl)).elim
  | additiveMultiplicative a b bP wX =>
    rw [e, FibreInput] at h
    obtain ⟨cmp, change, ab, descent⟩ := h
    have bound := multiplicative_bound (p := p) (by omega) cmp change ab
    exact (bad (descent bound.2 x rfl)).elim

include large cases in
/-- The geometric normality assertion of Proposition 5.2 from the local cases. -/
theorem proposition_5_2 [CharP k p] [IsSepClosed k]
    (gi : GeometricallyIntegral (X ↘ Spec (.of k))) : GeomNormal k X := by
  let K := AlgebraicClosure k
  have := gi.geometrically_isIntegral _ _ _ (Extend.square k K X)
  have : IsIntegralHom (Spec.algebraMap k K) :=
    IsIntegralHom.SpecMap_iff.mpr (algebraMap_isIntegral_iff.mpr inferInstance)
  let π := Extend.fst k K X
  have : IsIntegralHom π := MorphismProperty.of_isPullback (Extend.square k K X).flip inferInstance
  have := QuasiCompact.compactSpace_of_compactSpace (X ↘ Spec (.of k))
  have := QuasiCompact.compactSpace_of_compactSpace π
  apply Normality.geometrically_normal (K := K) (by omega : 1 < p)
    (fun c ↦ IsAlgClosed.exists_pow_nat_eq _ (by omega))
  apply normal_of_closed_stalks
  intro z cl
  by_cases sm : π z ∈ (X ↘ Spec (.of k)).smoothLocus
  · exact normal_at_smooth z sm
  have base : IsClosed {f (π z)} := by simpa using f.isClosedMap _ (π.isClosedMap _ cl)
  exact (nonsmooth large r cases base sm).2.2.2.2 z rfl

include cases in
/-- Beyond the multiplicative bound, the nonsmooth locus has no closed points. -/
theorem smooth_of_gt_23 (hp : 23 < p) : Smooth (X ↘ Spec (.of k)) := by
  have := QuasiCompact.compactSpace_of_compactSpace (X ↘ Spec (.of k))
  rw [← Scheme.Hom.smoothLocus_eq_top_iff]
  apply top_unique
  intro x _
  by_contra bad
  obtain ⟨y, hy, cl⟩ := (X ↘ Spec (.of k)).smoothLocus.isOpen.isClosed_compl.exists_closed_singleton
    ⟨x, bad⟩
  have base : IsClosed {f y} := by simpa using f.isClosedMap _ cl
  exact hp.not_ge (nonsmooth (by omega : 13 ≤ p) r cases base hy).2.1

/-- The local data are attached to the given genus-one map. Only closed fibres
need reduction hypotheses. -/
@[expose] def FibreInputs (k : Type u) [Field k] {X : Scheme.{u}} [X.Over (Spec (.of k))]
    (h : RegularSurface k X) (p : ℕ) : Prop :=
  let _ := h.proper
  ∀ (B : Scheme.{u}) [B.Over (Spec (.of k))] [B.IsCurveOver k] [IsNormalScheme B]
      (f : X ⟶ B) (hf : GenusOneMap k f),
    let _ := hf.2.1
    let _ := LocallyOfFiniteType.isLocallyNoetherian (B ↘ Spec (.of k))
    ∃ r : B → Reduction, ∀ P : B, IsClosed {P} → FibreInput k f p P (r P)

omit [IsProper (X ↘ Spec (.of k))] in
/-- Discharge the genus-one branch of Theorem 7.6 using Proposition 5.2. -/
theorem normal_of_fibration [CharP k p] [IsSepClosed k] {h : RegularSurface k X}
    (hp : 13 ≤ p) (gi : GeometricallyIntegral (X ↘ Spec (.of k)))
    (inputs : FibreInputs k h p) (fib : GenusOneFibration k X) : GeomNormal k X := by
  obtain ⟨B, over, curve, norm, f, hf⟩ := fib
  have := h.proper
  have := hf.2.1
  have := LocallyOfFiniteType.isLocallyNoetherian (B ↘ Spec (.of k))
  obtain ⟨r, cases⟩ := inputs B f hf
  exact proposition_5_2 hp r cases gi

end Surfaces.Geonormal.GenusOne
