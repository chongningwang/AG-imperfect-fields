/-
Copyright (c) 2026 The Surfaces contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Surfaces contributors
-/
module

public import Surfaces.Geonormal.ConductorHartogs
public import Surfaces.Geonormal.ConductorTransfer
public import Surfaces.Geonormal.ProjectiveTrace
public import Surfaces.Geonormal.CartierDoubles
public import Surfaces.Geonormal.NormalizedRank
import all Surfaces.Geonormal.ConductorTransfer
import all Surfaces.Geonormal.NonnormalCases
import Surfaces.Eff.FiniteWitness
import Surfaces.Red.Frobenius.Extension

/-! # The two normalizations in Lemma 7.3 -/

public section
noncomputable section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry Surfaces.Red Surfaces.Eff
open TauCeti.AlgebraicGeometry.LineBundleClass

namespace Surfaces.Geonormal
open PointSequence

universe u
variable {k : Type u} [Field k] {X : Scheme.{u}} [X.Over (Spec (.of k))]
  {h : RegularSurface k X} {ω : InvertibleSheaf X} {p : ℕ} [Fact p.Prime] [CharP k p]
  (c : BadContraction h)

/-- The first projection is finite and of height one on all stalks. -/
theorem first_projection (fin : (frobenius k p).Finite)
    (N : NormalizedChange k (frobeniusBase k p) (c.W ↘ Spec (.of k))) :
    let f := N.π ≫ Limits.pullback.fst (c.W ↘ Spec (.of k)) (frobeniusBase k p)
    IsFinite f ∧ IsDominant f ∧ ∀ y, Frobenius.HeightOne p (f.stalkMap y).hom := by
  have := N.finite
  have : IsFinite (frobeniusBase k p) := (IsFinite.SpecMap_iff _).mpr fin
  refine ⟨inferInstance, ?_⟩
  let _ : Algebra k k := (frobenius k p).toAlgebra
  exact Frobenius.normal_extension_height (K := k) (p := p) (fun z ↦ ⟨z, rfl⟩) N

/-- The nonnormality assumption detects failure of normality already after
the first extension. -/
theorem first_nonnormal (hp : 1 < p) :
    ¬ IsNormalScheme (Limits.pullback (c.W ↘ Spec (.of k)) (frobeniusBase k p)) :=
  fun n ↦ c.bad (rootNormality k p hp _ n)

variable [IsSepClosed k]

/-- Geometric data still needed on the actual normalized base changes.
The first divisor must detect nonnormality of the first base change. -/
def NormalizationData (c : BadContraction h) (p : ℕ) [Fact p.Prime] [CharP k p] : Prop :=
  ∀ (N : NormalizedChange k (frobeniusBase k p) (c.W ↘ Spec (.of k))),
    let _ : N.Y.Over (Spec (.of k)) :=
      ⟨N.π ≫ Limits.pullback.snd (c.W ↘ Spec (.of k)) (frobeniusBase k p)⟩
    ∀ (M : NormalizedChange (AlgebraicClosure k) (Spec.algebraMap k (AlgebraicClosure k))
        (N.π ≫ Limits.pullback.snd _ _)),
      let _ := normalizedOver M
      let _ := M.integral
      let _ := M.normal
      let _ := M.proper
      let _ := isNoetherian_of_finiteType (M.π ≫ Limits.pullback.snd _ _)
      RationalSurface (AlgebraicClosure k) M.Y ∧
      ResolutionLocalData (AlgebraicClosure k) M.Y p

/-- The three contraction hypotheses used for part (1). -/
structure ContractionGeometry (c : BadContraction h) (ω : InvertibleSheaf X) : Prop where
  index : c.LocalDoubles
  projective : ∃ L : LineBundleClass c.W, L.IsAmple
  crepant : ∃ L : InvertibleSheaf c.W, IsCanonical k c.W L ∧ pullback c.π (mk L) = mk ω

/-- The checked conclusions on the contracted surface, including positivity for part (2). -/
structure ContractedFacts (c : BadContraction h) : Prop where
  normal : IsNormalScheme c.W
  projective : ∃ L : LineBundleClass c.W, L.IsAmple
  geometric : GeometricallyIntegral (c.W ↘ Spec (.of k))
  constants : Function.Bijective (Scheme.Modules.baseRingToGlobalSections k c.W)
  dimension : topologicalKrullDim c.W = 2
  pic : Module.rank ℤ (Family.NeronSeveri (c.W ↘ Spec (.of k))) = 1
  canonical : ∃ L : InvertibleSheaf c.W, IsCanonical k c.W L ∧ mk L = 1
  twice : ∀ W : SchemeWeilDivisor c.W,
    ∃ Q : Scheme.CartierDivisor c.W, Q.toWeilDivisor = (2 : ℤ) • W
  positive : ∀ Q : Scheme.CartierDivisor c.W, 0 ≤ Q.toWeilDivisor →
    Q.toWeilDivisor ≠ 0 → Q.toLineBundleClass.IsAmple

omit [IsSepClosed k] in
/-- Lemma 7.3(1), restricted to the properties needed for the two normalizations. -/
theorem lemma_7_3_1 (nn : Nonnormal h ω) (ani : AnisotropicCase h)
    (I : ContractionGeometry c ω) : ContractedFacts c := by
  obtain ⟨L, can, eq⟩ := I.crepant
  exact ⟨c.normal, I.projective, c.geometric_integral nn, c.constants, c.dimension,
    c.picard_one nn ani I.projective, ⟨L, can, c.canonical_trivial nn eq⟩,
    c.twice I.index, c.positive nn ani I.projective⟩

/-- The remaining contraction, positivity, conductor and resolution inputs. -/
structure TransportInputs (c : BadContraction h) (ω : InvertibleSheaf X) (p : ℕ)
    [Fact p.Prime] [CharP k p] : Prop extends ContractionGeometry c ω where
  nt24 : GeometricallyIntegral (c.W ↘ Spec (.of k)) →
    Conductor.FiniteDivisibility (c.W ↘ Spec (.of k)) p
  data : GeometricallyIntegral (c.W ↘ Spec (.of k)) →
    Function.Bijective (Scheme.Modules.baseRingToGlobalSections k c.W) →
    (∀ L : InvertibleSheaf c.W, pullback c.π (mk L) = mk ω → mk L = 1) →
    NormalizationData c p

omit [IsSepClosed k] in
/-- Lemma 7.3(2). The first conductor gives the canonical boundary on the
normalization and an ample Cartier divisor downstairs pulling back to 2p C. -/
theorem lemma_7_3_2 (hp : 1 < p) (fin : (frobenius k p).Finite) (F : ContractedFacts c)
    (dvd : Conductor.FiniteDivisibility (c.W ↘ Spec (.of k)) p)
    (N : NormalizedChange k (frobeniusBase k p) (c.W ↘ Spec (.of k))) :
    let _ : N.Y.Over (Spec (.of k)) :=
      ⟨N.π ≫ Limits.pullback.snd (c.W ↘ Spec (.of k)) (frobeniusBase k p)⟩
    let _ := N.integral
    let _ := N.normal
    let _ := N.finite
    let _ := isNoetherian_of_finiteType (N.π ≫ Limits.pullback.snd _ _)
    let f := N.π ≫ Limits.pullback.fst (c.W ↘ Spec (.of k)) (frobeniusBase k p)
    ∃ C : SchemeWeilDivisor N.Y, HasConductorOrders (sourceConductor N.π) p C ∧
      0 ≤ C ∧ C ≠ 0 ∧ BoundaryFormula k p 1 C ∧
      ∃ (Q : Scheme.CartierDivisor c.W) (P : Scheme.CartierDivisor N.Y),
        Q.toLineBundleClass.IsAmple ∧ P.toLineBundleClass = pullback f Q.toLineBundleClass ∧
        P.toWeilDivisor = (2 * (p : ℤ)) • C := by
  intro over int norm finite noeth f
  let B := Limits.pullback (c.W ↘ Spec (.of k)) (frobeniusBase k p)
  let s := Limits.pullback.snd (c.W ↘ Spec (.of k)) (frobeniusBase k p)
  let _ : B.Over (Spec (.of k)) := ⟨s⟩
  have : N.π.IsOver (Spec (.of k)) := ⟨rfl⟩
  let sq := IsPullback.of_hasPullback (c.W ↘ Spec (.of k)) (frobeniusBase k p)
  have := F.geometric.geometrically_isIntegral _ _ _ sq
  have := normalized_modification N
  have := isNoetherian_of_finiteType s
  have : IsFinite (frobeniusBase k p) := (IsFinite.SpecMap_iff _).mpr fin
  have := normal_surface_cm F.dimension
  have := Conductor.cm_of_integral_flat
    (Limits.pullback.fst (c.W ↘ Spec (.of k)) (frobeniusBase k p))
  obtain ⟨ff, fd, height⟩ := first_projection c fin N
  have hf := Canonical.height_homeomorph f (by omega : 0 < p) height
  have homeo : IsHomeomorph N.π := by
    refine isHomeomorph_iff_continuous_isClosedMap_bijective.mpr
      ⟨N.π.continuous, N.π.isClosedMap, ?_, N.π.surjective⟩
    intro x y e
    apply hf.bijective.1
    simp only [f, Scheme.Hom.comp_apply, e]
  obtain ⟨L, canL, triv⟩ := F.canonical
  have can := trivial_canonical_change (X := c.W) (Y := B) (k := k) (K := k) sq
    F.dimension F.projective canL triv
  obtain ⟨C, ord, dual⟩ := composite_conductor (K := k) N.π homeo can
    (dvd k (frobeniusBase k p) _ _ sq N.π) (Conductor.finite_adjunction N.π homeo)
  have ne : C ≠ 0 := fun zero ↦ first_nonnormal c hp
    (normal_of_conductor_zero (Limits.pullback.fst _ _) N.π ord zero)
  have eff := ord.effective hp
  obtain ⟨Q, P, qe, qn, line, mult⟩ :=
    descendDouble f (by omega : 0 < p) height F.twice C eff ne
  exact ⟨C, ord, eff, ne, conductorBoundary eff ne dual, Q, P, F.positive Q qe qn, line, mult⟩

/-- Lemma 7.3, in the form consumed by the proof of Proposition 7.5. -/
theorem lemma_7_3 (large : 7 ≤ p) (fin : (frobenius k p).Finite)
    (resolve : SurfaceResolution (AlgebraicClosure k))
    (nn : Nonnormal h ω) (ani : AnisotropicCase h) (I : TransportInputs c ω p) :
    Transported c p := by
  have F := lemma_7_3_1 c nn ani I.toContractionGeometry
  have gi := F.geometric
  have : GeometricallyIrreducible (c.W ↘ Spec (.of k)) := inferInstance
  let N := NormalizedChange.ofProper (X := c.W) k (frobeniusBase k p)
  let _ : N.Y.Over (Spec (.of k)) :=
    ⟨N.π ≫ Limits.pullback.snd (c.W ↘ Spec (.of k)) (frobeniusBase k p)⟩
  have := N.integral
  have := N.normal
  have : IsProper (N.Y ↘ Spec (.of k)) := N.proper
  have := isNoetherian_of_finiteType (N.Y ↘ Spec (.of k))
  let f := N.π ≫ Limits.pullback.fst (c.W ↘ Spec (.of k)) (frobeniusBase k p)
  obtain ⟨ff, fd, height⟩ := first_projection c fin N
  have hf := Canonical.height_homeomorph f (by omega : 0 < p) height
  have : GeometricallyIrreducible (N.Y ↘ Spec (.of k)) := irreducible_over_sepClosed
  let K := AlgebraicClosure k
  let M : NormalizedChange K (Spec.algebraMap k K) (N.π ≫ Limits.pullback.snd _ _) :=
    NormalizedChange.ofProper (X := N.Y) K (Spec.algebraMap k K)
  let _ := normalizedOver M
  have := M.integral
  have := M.normal
  have : IsProper (M.Y ↘ Spec (.of K)) := M.proper
  have := isNoetherian_of_finiteType (M.Y ↘ Spec (.of K))
  let g := projection M
  have := projection_integral M
  have hg := projection_homeomorph M ((Fact.out : p.Prime).odd_of_ne_two (by omega))
  have : Surjective g := ⟨hg.bijective.2⟩
  have : IsDominant g := inferInstance
  have := N.finite
  have := M.finite
  let sq := IsPullback.of_hasPullback (c.W ↘ Spec (.of k)) (frobeniusBase k p)
  have := gi.geometrically_isIntegral _ _ _ sq
  have := normalized_modification N
  let s := Limits.pullback.snd (c.W ↘ Spec (.of k)) (frobeniusBase k p)
  have geom : GeometricallyIntegral s := MorphismProperty.of_isPullback sq gi
  have red : GeometricallyReduced s := inferInstance
  obtain ⟨rat, loc⟩ :=
    I.data gi F.constants (fun _ ↦ c.canonical_trivial nn) N M
  have : IsFinite (frobeniusBase k p) := (IsFinite.SpecMap_iff _).mpr fin
  obtain ⟨C, first, eff, ne, _, _⟩ := lemma_7_3_2 c (by omega) fin F (I.nt24 gi) N
  let T := Limits.pullback s (Spec.algebraMap k K)
  let _ : T.Over (Spec (.of K)) := ⟨Limits.pullback.snd _ _⟩
  have := geom.geometrically_isIntegral _ _ _
    (IsPullback.of_hasPullback s (Spec.algebraMap k K))
  have := isNoetherian_of_finiteType (Limits.pullback.snd s (Spec.algebraMap k K))
  let ν := M.π ≫ scalarMap N.π s K
  have : IsModification ν := composite_modification (r := N.π) geom M
  have : ν.IsOver (Spec (.of K)) := ⟨composite_over (r := N.π) (f := s) M⟩
  have homeo := composite_homeomorph (r := N.π) geom M (Limits.pullback.fst _ _) hf hg
  obtain ⟨L, canL, triv⟩ := F.canonical
  have pb := (IsPullback.of_hasPullback s (Spec.algebraMap k K)).paste_horiz sq
  have can := trivial_canonical_change (X := c.W) (Y := T) (k := k) (K := K) pb
    F.dimension F.projective canL triv
  have := normal_surface_cm c.dimension
  have := isNoetherian_of_finiteType s
  have := Conductor.cm_of_integral_flat
    (Limits.pullback.fst (c.W ↘ Spec (.of k)) (frobeniusBase k p))
  have : IsIntegralHom (Spec.algebraMap k K) :=
    IsIntegralHom.SpecMap_iff.mpr (algebraMap_isIntegral_iff.mpr inferInstance)
  have := Conductor.cm_of_integral_flat (Limits.pullback.fst s (Spec.algebraMap k K))
  have div := Conductor.algebraic_change pb ν (I.nt24 gi)
  have adj := Conductor.finite_adjunction ν homeo
  obtain ⟨D, last, dual⟩ := composite_conductor (K := K) ν homeo can div adj
  have le := normalized_conductor_le (r := N.π) red M
  have compare := compare_of_conductor_le g (primeEquiv hg) (primeEquiv_apply hg)
    (by omega : 1 < p) le first last
  have dim : topologicalKrullDim M.Y = 2 :=
    (hg.topologicalKrullDim_eq _).trans ((hf.topologicalKrullDim_eq _).trans c.dimension)
  have twice := F.twice
  have cart := cartier_of_doubles (g := g ≫ f) (hf.comp hg) twice
  obtain ⟨L, amp⟩ := F.projective
  obtain ⟨j, _⟩ := Finsupp.support_nonempty_iff.mpr ne
  have pic : Module.rank ℤ (Family.NeronSeveri (M.Y ↘ Spec (.of K))) = 1 :=
    le_antisymm (c.rank_le nn ani (g := g ≫ f) (hf.comp hg) twice _)
      (rank_pos resolve dim (LinearSystem.ample_inverse (g ≫ f) amp) ((primeEquiv hg).symm j))
  exact ⟨N.Y, M.Y, N.integral, N.normal, inferInstance, M.integral, M.normal, inferInstance,
    normalizedOver M, M.proper, f, fd, ff, g, inferInstance, inferInstance, primeEquiv hg,
    C, D, rat, dim, loc, height, primeEquiv_apply hg, (primeEquiv hg).surjective, twice,
    F.positive, eff, ne,
    compare, dual, pic, cart⟩

end Surfaces.Geonormal
