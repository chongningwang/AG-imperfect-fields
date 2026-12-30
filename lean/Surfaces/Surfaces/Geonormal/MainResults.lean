/-
Copyright (c) 2026 The Surfaces contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Surfaces contributors
-/
module

public import Surfaces.Geonormal.Smoothness
import all Surfaces.Geonormal.Smoothness
public import Surfaces.Geonormal.Theorem83
public import Surfaces.Geonormal.Theorem76
import Surfaces.Eff.Main
import all Surfaces.Geonormal.SurfaceClassification
/-! # The main geometric results using the local genus theorem -/

public section
noncomputable section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry Surfaces.Red Surfaces.Eff
open TauCeti.AlgebraicGeometry.LineBundleClass IsLocalRing

namespace Surfaces.Geonormal
open Taylor

universe u

/-- Local geometric inputs in Corollary 8.5. The differential quotient
comes from descent to a regular surface. -/
structure SliceHypotheses (K R : Type u) [Field K] [CommRing R] [IsLocalRing R]
    [Algebra K R] : Prop where
  ci : OnePresentation K R ((maximalIdeal R).spanFinrank - 2)
  quotient : ∃ π : KaehlerDifferential K R →ₗ[R] R, Function.Surjective π
  rational : HasTypeACompletion K R → ∀ M : ReferenceResolution R, M.h1Dim K = 0

section Local
variable (K : Type u) [Field K] [IsAlgClosed K] {V : Scheme.{u}} [IsIntegral V]
  [IsNormalScheme V] [V.Over (Spec (.of K))] [LocallyOfFiniteType (V ↘ Spec (.of K))]
  {p : ℕ} [CharP K p]

/-- Theorem 8.3 gives the numerical lower bound on the actual cohomology
of any local resolution at a positive-genus point. -/
theorem positive_genus_bound (large : 7 ≤ p) (dim : topologicalKrullDim V = 2)
    {y : V} (sing : Singular y) (slice : SliceHypotheses K (V.presheaf.stalk y))
    (M : ReferenceResolution (V.presheaf.stalk y)) (pos : 0 < M.h1Dim K) :
    p / 6 ≤ M.h1Dim K := by
  have closed := sing.isClosed (V ↘ Spec (.of K)) dim
  obtain ⟨π, onto⟩ := slice.quotient
  obtain ⟨D, t, ht, hit⟩ := derivationParameter (closed_residue_lift K closed) π onto
  have resolve : HasLocalResolution (V.presheaf.stalk y) :=
    ⟨M.W, M.regular, M.p, M.modification (surface_stalk_dim K dim closed)⟩
  rcases theorem_8_3 K large dim sing slice.ci D ht hit resolve with typeA | bound
  · exact False.elim (pos.ne' (slice.rational typeA M))
  · rwa [geometricGenusAt_eq K dim sing resolve M] at bound

end Local

variable {k : Type u} [Field k] {X : Scheme.{u}} [X.Over (Spec (.of k))]
  {ω : InvertibleSheaf X} {p : ℕ}

/-- The cohomological consequence of Lemma 8.2(2) needed for crepancy. -/
def GenusOnePoint (k : Type u) [Field k] (X : Scheme.{u}) [X.Over (Spec (.of k))] : Prop :=
  ∃ y : Geometric k X, Singular y ∧
    ∃ M : ReferenceResolution ((Geometric k X).presheaf.stalk y),
      M.h1Dim (AlgebraicClosure k) = 1

/-- Hypotheses for finding a crepant minimal model. -/
structure CrepancyInputs (ω : InvertibleSheaf X) : Prop where
  resolve : SurfaceResolution (AlgebraicClosure k)
  elimination : Elimination (AlgebraicClosure k)
  ruled : RuledClassification (AlgebraicClosure k)
  genusOne : ∀ (T : MinimalModel k X) Ω Z, Correction ω T Ω Z →
    RationalSurface (AlgebraicClosure k) T.Y → Z ≠ 0 → GenusOnePoint k X
  slices : let _ := Extend.over k (AlgebraicClosure k) X
           ∀ y : Geometric k X, Singular y →
             SliceHypotheses (AlgebraicClosure k) ((Geometric k X).presheaf.stalk y)

variable [CharP k p]

/-- The noncrepant alternative in Lemma 8.2 contradicts Theorem 8.3. -/
theorem no_genus_one (large : 13 ≤ p) (h : RegularSurface k X) (n : GeomNormal k X)
    (slices : let _ := Extend.over k (AlgebraicClosure k) X
              ∀ y : Geometric k X, Singular y →
                SliceHypotheses (AlgebraicClosure k) ((Geometric k X).presheaf.stalk y)) :
    ¬ GenusOnePoint k X := by
  let K := AlgebraicClosure k
  let _ := Extend.over k K X
  have := n _ _ _ (Extend.square k K X)
  have := (n.integral h).geometrically_isIntegral _ _ _ (Extend.square k K X)
  have : IsProper (Geometric k X ↘ Spec (.of K)) := Extend.proper K h
  rintro ⟨y, sy, M, one⟩
  have bound := positive_genus_bound K (p := p) (by omega) (Extend.dimension K h)
    sy (slices y sy) M (by rw [one]; decide)
  rw [one] at bound
  omega

/-- Corollary 8.5 for the correction returned by the minimal resolution
construction over the algebraic closure of the original field. -/
theorem crepant_of_slices (large : 13 ≤ p) (h : RegularSurface k X)
    (can : IsCanonical k X ω) (deg : TestDegrees k X ω (· = 0))
    (n : GeomNormal k X)
    (I : CrepancyInputs (k := k) ω) :
    ∃ T : MinimalModel k X, ∃ Ω, Correction ω T Ω 0 := by
  have geometry := (CanonicalExistence.geometry_iff_resolution _).mpr I.resolve
  have res : ResolutionInputs k (AlgebraicClosure k) :=
    ⟨geometry.resolutionExists, I.elimination, geometry.canonical, geometry.program.restrict⟩
  obtain ⟨T, Ω, Z, c, alt⟩ := resolutionAlternative res I.ruled h can ((numTrivial_mk ω).mpr deg) n
  have zero : Z = 0 := by
    by_contra nz
    exact no_genus_one large h n I.slices (I.genusOne T Ω Z c (alt.resolve_right nz) nz)
  exact ⟨T, Ω, zero ▸ c⟩

/-- Only the chain types and the upper bound on the number of exceptional
curves enter the large-characteristic smoothness assertion. -/
structure ChainBounds (p : ℕ) (T : MinimalModel k X) : Prop where
  chains : ∀ y : Geometric k X, Singular y → ∃ e : ℕ, 0 < e ∧ TypeA T y (p ^ e - 1)
  bound : Nat.card (Exceptional.Vertex T.σ) ≤ 21

namespace ChainBounds
omit [CharP k p] in
section
variable {T : MinimalModel k X}

/-- Counting just the exceptional curves above one point bounds p and
forces exponent one. -/
theorem single (B : ChainBounds p T) (large : 13 ≤ p) {y : Geometric k X} (sy : Singular y) :
    TypeA T y (p - 1) ∧ p - 1 ≤ Nat.card (Exceptional.Vertex T.σ) := by
  classical
  obtain ⟨e, pos, chain⟩ := B.chains y sy
  have le := chainRank T {y} (fun _ ↦ p ^ e - 1) (by
    intro z hz
    rwa [Finset.mem_singleton.mp hz])
  rw [Finset.sum_singleton] at le
  have one : e = 1 := by
    by_contra ne
    have high : 13 ^ 2 ≤ p ^ e :=
      (Nat.pow_le_pow_left large 2).trans (Nat.pow_le_pow_right (by omega) (by omega))
    have := B.bound
    omega
  rw [one, pow_one] at chain le
  exact ⟨chain, le⟩

/-- Two distinct singular points would already contribute at least 24
exceptional curves, so no enumeration of the singular locus is needed. -/
theorem unique (B : ChainBounds p T) (large : 13 ≤ p) {y z : Geometric k X}
    (sy : Singular y) (sz : Singular z) : z = y := by
  classical
  by_contra ne
  have le := chainRank T {z, y} (fun _ ↦ p - 1) (by
    intro w hw
    simp only [Finset.mem_insert, Finset.mem_singleton] at hw
    rcases hw with rfl | rfl
    · exact (B.single large sz).1
    · exact (B.single large sy).1)
  rw [Finset.sum_insert (by simpa using ne : z ∉ ({y} : Finset _)), Finset.sum_singleton] at le
  have := B.bound
  omega

theorem smooth (B : ChainBounds p T) (large : 23 ≤ p) (h : RegularSurface k X) :
    Smooth (X ↘ Spec (.of k)) := by
  by_contra bad
  obtain ⟨y, sy⟩ := singularOfNotSmooth h bad
  have := (B.single (by omega) sy).2.trans B.bound
  omega

end
end ChainBounds

/-- The two inputs used after crepancy for the singular case in Theorem 8.1(3).
The canonical comparison is only needed on a K3 resolution. -/
structure K3Inputs (T : MinimalModel k X) : Prop where
  high : 12 ≤ Nat.card (Exceptional.Vertex T.σ) →
    IsK3 (AlgebraicClosure k) (T.Y ↘ Spec (.of (AlgebraicClosure k)))
  duality : ∀ h : IsK3 (AlgebraicClosure k) (T.Y ↘ Spec (.of (AlgebraicClosure k))),
    let _ := h.smoothOfRelativeDimension
    let _ := SmoothOfRelativeDimension.smooth 2 (T.Y ↘ Spec (.of (AlgebraicClosure k)))
    IsCanonical (AlgebraicClosure k) T.Y
      (FiniteLocallyFreeSheaf.det
        (FiniteLocallyFreeSheaf.relativeDifferentials (AlgebraicClosure k) T.Y))

/-- A non-smooth surface has precisely one singular geometric point, and
the full exceptional chain forces the K3 and canonical line conclusions. -/
theorem singular_of_chains (large : 13 ≤ p) (h : RegularSurface k X)
    (n : GeomNormal k X) {T : MinimalModel k X} {Ω : InvertibleSheaf T.Y}
    (c : Correction ω T Ω 0) (B : ChainBounds p T) (I : K3Inputs T)
    (bad : ¬ Smooth (X ↘ Spec (.of k))) : SingularCase k X ω p := by
  have := n _ _ _ (Extend.square k (AlgebraicClosure k) X)
  have := (n.integral h).geometrically_isIntegral _ _ _ (Extend.square k (AlgebraicClosure k) X)
  obtain ⟨y, sy⟩ := singularOfNotSmooth h bad
  obtain ⟨chain, lower⟩ := B.single large sy
  have prime := CharP.char_is_prime_of_two_le k p (by omega)
  have k3 := I.high (by omega)
  have compare : CanonicalComparison ω T := by
    intro hk
    have eq := c.formula
    rw [T.regular.line_zero, mul_one] at eq
    exact eq.symm.trans (canonical_unique c.canonical (I.duality hk))
  exact ⟨residualCharacteristic prime large (lower.trans B.bound),
    ⟨T, y, c.minimal, sy, fun _ sz ↦ B.unique large sy sz, chain, k3⟩,
    mk_eq_one_iff.mp (canonicalOfK3 h T compare k3)⟩

/-- Obtain the geometric minimal model from the same surface theory used
in Theorem 7.6 and the local inputs of Corollary 8.5. -/
theorem main_crepant (large : 13 ≤ p)
    (inputs : ∀ [Fact p.Prime], Theorem76Inputs k X p)
    (h : RegularSurface k X) (can : IsCanonical k X ω) (deg : TestDegrees k X ω (· = 0))
    (analysis : GeomNormal k X → CrepancyInputs (k := k) ω) :
    GeomNormal k X ∧ ∃ T : MinimalModel k X, ∃ Ω, Correction ω T Ω 0 := by
  have n := theorem_7_6 large inputs h can deg
  exact ⟨n, crepant_of_slices large h can deg n (analysis n)⟩

/-- Theorem 8.1(2) with no K3, duality on smooth models or Frobenius
splitting hypothesis. -/
theorem theorem_8_1_smooth (large : 23 ≤ p)
    (inputs : ∀ [Fact p.Prime], Theorem76Inputs k X p)
    (h : RegularSurface k X) (can : IsCanonical k X ω) (deg : TestDegrees k X ω (· = 0))
    (analysis : GeomNormal k X → CrepancyInputs (k := k) ω)
    (bounds : GeomNormal k X → ∀ (T : MinimalModel k X) Ω,
      Correction ω T Ω 0 → ChainBounds p T) :
    Smooth (X ↘ Spec (.of k)) := by
  obtain ⟨n, T, Ω, c⟩ := main_crepant (by omega) inputs h can deg analysis
  exact (bounds n T Ω c).smooth large h

/-- Theorem 8.1 with the genus estimate supplied by Theorem 8.3. -/
theorem theorem_8_1 (large : 13 ≤ p)
    (inputs : ∀ [Fact p.Prime], Theorem76Inputs k X p)
    (h : RegularSurface k X) (can : IsCanonical k X ω) (deg : TestDegrees k X ω (· = 0))
    (analysis : GeomNormal k X → CrepancyInputs (k := k) ω)
    (bounds : GeomNormal k X → ∀ (T : MinimalModel k X) Ω,
      Correction ω T Ω 0 → ChainBounds p T)
    (k3 : GeomNormal k X → ∀ (T : MinimalModel k X) Ω, Correction ω T Ω 0 → K3Inputs T)
    (split : GeomNormal k X → ∀ (T : MinimalModel k X) Ω, Correction ω T Ω 0 →
      ∀ y : Geometric k X, (Singular y → TypeA T y (p - 1)) →
        StrongFRegular p ((Geometric k X).presheaf.stalk y)) :
    SmoothnessConclusions k X ω p := by
  obtain ⟨n, T, Ω, c⟩ := main_crepant large inputs h can deg analysis
  have B := bounds n T Ω c
  exact ⟨n _ _ _ (Extend.square k (AlgebraicClosure k) X),
    fun y ↦ split n T Ω c y fun sy ↦ (B.single large sy).1,
    fun bound ↦ B.smooth bound h, singular_of_chains large h n c B (k3 n T Ω c)⟩

/-- Theorem A(1). Strong F-regularity only uses the type A description,
independently of any rank bound or K3 classification. -/
theorem theorem_A_1 (large : 13 ≤ p)
    (inputs : ∀ [Fact p.Prime], Theorem76Inputs k X p)
    (h : RegularSurface k X) (can : IsCanonical k X ω) (deg : TestDegrees k X ω (· = 0))
    (analysis : GeomNormal k X → CrepancyInputs (k := k) ω)
    (chains : GeomNormal k X → ∀ (T : MinimalModel k X) Ω, Correction ω T Ω 0 →
      ∀ y : Geometric k X, Singular y → ∃ m, TypeA T y m)
    (split : GeomNormal k X → ∀ (T : MinimalModel k X) Ω, Correction ω T Ω 0 →
      ∀ y : Geometric k X, (Singular y → ∃ m, TypeA T y m) →
        StrongFRegular p ((Geometric k X).presheaf.stalk y)) :
    GeomNormal k X ∧ ∀ y : Geometric k X,
      StrongFRegular p ((Geometric k X).presheaf.stalk y) := by
  obtain ⟨n, T, Ω, c⟩ := main_crepant large inputs h can deg analysis
  exact ⟨n, fun y ↦ split n T Ω c y (chains n T Ω c y)⟩

/-- Theorem B(1,2). Neither conclusion requires a splitting criterion or
any of the examples establishing sharpness. -/
theorem theorem_B_1_2 (large : 13 ≤ p)
    (inputs : ∀ [Fact p.Prime], Theorem76Inputs k X p)
    (h : RegularSurface k X) (can : IsCanonical k X ω) (deg : TestDegrees k X ω (· = 0))
    (analysis : GeomNormal k X → CrepancyInputs (k := k) ω)
    (bounds : GeomNormal k X → ∀ (T : MinimalModel k X) Ω,
      Correction ω T Ω 0 → ChainBounds p T)
    (k3 : GeomNormal k X → ∀ (T : MinimalModel k X) Ω, Correction ω T Ω 0 → K3Inputs T) :
    (23 ≤ p → Smooth (X ↘ Spec (.of k))) ∧
      (¬ Smooth (X ↘ Spec (.of k)) → SingularCase k X ω p) := by
  obtain ⟨n, T, Ω, c⟩ := main_crepant large inputs h can deg analysis
  have B := bounds n T Ω c
  exact ⟨fun bound ↦ B.smooth bound h, singular_of_chains large h n c B (k3 n T Ω c)⟩

end Surfaces.Geonormal
