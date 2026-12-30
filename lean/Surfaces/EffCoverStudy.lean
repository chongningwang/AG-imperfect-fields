/-
Copyright (c) 2026 The Surfaces contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Surfaces contributors
-/
import Surfaces.Eff

/-! # Testing Red's resolution argument on the covers in Eff

Run this standalone check from lean/Surfaces.
    lake env lean -DautoImplicit=false -DwarningAsError=true EffCoverStudy.lean

The argument uses the individual theorems underlying the separably closed
resolution statement. Only infinitude and odd characteristic enter here.
This file does not change the public library.
-/

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry Surfaces.Red
open TauCeti.AlgebraicGeometry.LineBundleClass

namespace Surfaces.Eff
universe u

variable {k : Type u} [Field k] {X : Scheme.{u}} [X.Over (Spec (.of k))]
  {p : ℕ} [Fact p.Prime] [CharP k p]

omit [Fact p.Prime] [CharP k p] in
theorem HeightCover.infinite_base [Infinite k] (b : HeightCover k X p) : Infinite b.F :=
  Infinite.of_injective _ (Spec.preimage b.v).hom.injective

/-- Resolve the specified cover over its own exact field of constants. -/
theorem HeightCover.resolve_odd [Infinite k] (b : HeightCover k X p) (r : RegularSurface k X)
    (hp : 2 < p) : Nonempty (Desingularization (b.Y ↘ Spec (.of b.F))) := by
  have := b.characteristic
  have := b.infinite_base
  obtain ⟨Z, i, n, π, m, amp, rat⟩ := b.rational_model r
  let : Z.Over (Spec (.of b.F)) := ⟨π ≫ b.Y ↘ Spec (.of b.F)⟩
  have : IsProper (Z ↘ Spec (.of b.F)) :=
    inferInstanceAs (IsProper (π ≫ b.Y ↘ Spec (.of b.F)))
  have dim := ((IsModification.birational π).topologicalKrullDim_eq_of_locallyOfFiniteType
    (Z ↘ Spec (.of b.F)) (b.Y ↘ Spec (.of b.F))).trans (b.dimension r)
  have h : RationalModel (Z ↘ Spec (.of b.F)) := ⟨i, n, inferInstance, dim, amp, rat⟩
  obtain ⟨W, f, t, model, L, can⟩ := h.canonical_tower
  let _ : W.Over (Spec (.of b.F)) := ⟨f ≫ Z ↘ Spec (.of b.F)⟩
  have := (h.tower t.closed).1
  have desc : DoublePointDescent b.F :=
    doublePointDescent_of_branch_termination (DoublePoint.branch_termination (p := p) hp)
  obtain ⟨D, g, T, reg⟩ := desc.resolve W model L can
  obtain ⟨M, d⟩ := model.tower T.closed
  have := d.integral
  exact b.resolve_of_regular r (g ≫ f ≫ π) d.ample reg

theorem cover_restriction (F : Type u) [Field F] : WeilRestriction F :=
  OpenDuality.weil (ProperExcision.openDuality (resolutionExcision F))

/-- Running the surface program on an already regular model needs no resolution input. -/
theorem cover_program (F : Type u) [Field F] : SurfaceTheory F :=
  ⟨CanonicalExistence.canonicalExists F, WeilRestriction.cartier (cover_restriction F),
    SteinFactorization.curve (steinFactorization F), boundedBlowdowns F⟩

theorem infinite_of_nonnormal (h : RegularSurface k X) (nn : ¬ GeomNormal k X) : Infinite k := by
  apply not_finite_iff_infinite.mp
  intro fin
  exact nn (projective h).geomNormal

open RegularSurface Modification
variable {A : Model k} {T H D G : SchemeWeilDivisor A.X} {n e m : ℕ}

/-- The auxiliary additive cover at the positive endpoint has the same height-one data. -/
theorem AlphaCover.resolve_odd [Infinite k] (c : AlphaCover k p T)
    (odd : 2 < p) (can : CanonicalModel A) :
    Nonempty (AlphaResolution A c) := by
  have hp := (Fact.out : p.Prime).one_lt
  obtain ⟨ω, dual, line⟩ := can
  obtain ⟨C, b, prim⟩ := c.formula A.regular dual line
  have := c.b.proper
  have amp := c.b.ample A.regular
  obtain ⟨Z⟩ := c.b.resolve_odd A.regular odd
  obtain ⟨R, -, -, min⟩ := Z.exists_minimal
  obtain ⟨Ω, can⟩ := CanonicalExistence.canonicalExists c.b.F R.regular
  have := R.regular.integral
  obtain ⟨K, E, rep, -, eff, lift⟩ := b.lift R (cover_restriction c.b.F) amp min can
  have strict := (strict_part R b.1).effective
  have pos := scaled_effective strict (p - 1)
  refine ⟨R, min, Ω, can, K, rep, _, fun i ↦ add_nonneg (pos i) (eff i), lift, ?_⟩
  intro z
  apply prim
  apply strict_injective R.σ
  rw [map_zero]
  ext i
  have e := DFunLike.congr_fun z i
  rw [Finsupp.add_apply, Finsupp.smul_apply, Finsupp.zero_apply, nsmul_eq_mul] at e
  have ne := strict i
  have ge := eff i
  have aux : (0 : ℤ) < ↑(p - 1) := by omega
  change (Modification.strict R.σ C) i = 0
  nlinarith

theorem LastTwist.index_odd [Infinite k] (last : LastTwist A.regular T m)
    (odd : 2 < p) (pt : PositiveEnd A)
    (nef : ∀ i, 0 ≤ row A.regular i T)
    (pos : ∀ i, 0 < row A.regular i H) (mult : EffectiveMultiple A.regular H D e)
    (eff : ∀ i, 0 ≤ G i)
    (src : A.regular.pairing (-(A.K - (p - 1) • (m • T))) =
      n • A.regular.pairing H + A.regular.pairing G) : n ≤ e + 2 := by
  obtain ⟨c⟩ := last.cover (p := p)
  have := c.b.characteristic
  obtain ⟨r⟩ := c.resolve_odd odd pt.1
  exact r.bound (cover_program c.b.F) pt (fun i ↦ by
    rw [map_nsmul]; exact smul_nonneg (Nat.zero_le _) (nef i)) pos mult eff src

theorem PositiveEnd.regularity_ge_five (pt : PositiveEnd A) (hp : 5 ≤ p)
    [Infinite k] : A.regular.middle A.K = 0 := by
  by_contra ne
  have irreg : 0 < A.regular.middle (- -A.K) := by
    rw [neg_neg]; exact (A.regular.middle_nonneg _).lt_of_ne (Ne.symm ne)
  obtain ⟨m, last⟩ := pt.last pt.anti irreg
  obtain ⟨D, mult⟩ := pt.effective last
  have hi := last.index_odd (by omega : 2 < p) pt (fun i ↦ (pt.anti i).le) pt.anti mult
    (G := 0) (fun _ ↦ le_rfl) (by rw [canonical_twist, map_zero, add_zero])
  unfold indexFactor at hi
  have lo := Nat.mul_le_mul_right m (show 4 ≤ p - 1 by omega)
  have := last.positive
  omega

theorem PositiveEnd.trivial_ge_five {L : LineBundleClass A.X} (pt : PositiveEnd A) (hp : 5 ≤ p)
    [Infinite k] (num : NumTrivial k A.X L) : L = 1 := by
  obtain ⟨_, test⟩ := pt.2.2
  by_contra ne
  exact (test.irregular A.serre num ne).ne' (pt.regularity_ge_five hp)

variable {h : RegularSurface k X} {ω : InvertibleSheaf X} {L : LineBundleClass X}

theorem ResolvedChange.pull_ge_five [Infinite k] (m : ResolvedChange h p ω) (hp : 5 ≤ p)
    (num : NumTrivial k X L) : pullback m.b.f L = 1 := by
  have := m.b.characteristic
  have := m.b.infinite_base
  have := m.A.regular.integral
  apply modification_injective m.A.σ
  rw [pullback_one]
  rcases m.program (cover_program m.b.F) (by omega) with ruled | ⟨Z, run, pt⟩
  · obtain ⟨r⟩ := ruled
    exact m.cycle.large_ruling r hp (m.pull num)
  obtain ⟨g, M, _, -, n, eq, -⟩ := discrepancy_descent run.reaches (m.pull num)
  rw [eq, pt.trivial_ge_five hp n, pullback_one]

/-- Keep the original cover, boundary and determinant on the resolved model. -/
theorem CoverFormula.odd_resolution [Infinite k] (hp : 2 < p) (h : RegularSurface k X)
    (num : NumTrivial k X (LineBundleClass.mk ω))
    {b : HeightCover k X p} {C : SchemeWeilDivisor b.Y}
    (cf : CoverFormula h b (LineBundleClass.mk ω) C) :
    ∃ M : ResolvedChange h p ω, M.b = b ∧ HEq M.D C := by
  obtain ⟨B⟩ := b.resolve_odd h hp
  obtain ⟨A, -, -, min⟩ := B.exists_minimal
  obtain ⟨Ω, can⟩ := CanonicalExistence.canonicalExists b.F A.regular
  obtain ⟨K, E, rep, c⟩ := cf.boundary.cycle A (cover_restriction b.F) (b.ample h) min can
    (b.pull h num)
  exact ⟨⟨b, C, cf, A, min, Ω, can, K, rep, E, c⟩, rfl, HEq.rfl⟩

/-- In particular the full Frobenius witness retains its prescribed roots in characteristic 3. -/
theorem full_resolution_odd (hp : 2 < p) (fin : (frobenius k p).Finite)
    (h : RegularSurface k X) (can : IsCanonical k X ω) (num : NumTrivial k X (mk ω))
    (nn : ¬ GeomNormal k X) :
    ∃ m : ResolvedChange h p ω, FullRoots m.b ∧ Nonempty (m.b.F ≃+* k) := by
  have := infinite_of_nonnormal h nn
  obtain ⟨b, D, cf, full, e⟩ := full_cover fin h can nn
  obtain ⟨M, eq, _⟩ := cf.odd_resolution hp h num
  refine ⟨M, ?_⟩
  rw [eq]
  exact ⟨full, e⟩

theorem transfer_ge_five [Infinite k] (hp : 5 ≤ p) (h : RegularSurface k X)
    (num : NumTrivial k X (mk ω)) {b : HeightCover k X p} {C : SchemeWeilDivisor b.Y}
    (cf : CoverFormula h b (mk ω) C) (line : NumTrivial k X L) : pullback b.f L = 1 := by
  obtain ⟨M, eq, _⟩ := cf.odd_resolution (by omega) h num
  rw [← eq]
  exact M.pull_ge_five hp line

theorem line_power_ge_five (hp : 5 ≤ p) (h : RegularSurface k X) (can : IsCanonical k X ω)
    (num : NumTrivial k X (mk ω)) (nn : ¬ GeomNormal k X)
    (line : NumTrivial k X L) : L ^ p = 1 := by
  have := infinite_of_nonnormal h nn
  obtain ⟨b, D, cf⟩ := finite_cover (p := p) h can nn
  exact b.descend h (transfer_ge_five hp h num cf line)

set_option maxHeartbeats 700000 in
-- Comparing the exact constant field with the base of the normalized change is expensive.
theorem normalized_ge_five [Infinite k] {F : Type u} [Field F] [Algebra k F] (hp : 5 ≤ p)
    (h : RegularSurface k X) (can : IsCanonical k X ω) (num : NumTrivial k X (mk ω))
    (geom : GeometricallyIntegral (X ↘ Spec (.of k))) (line : NumTrivial k X L)
    (w : Witness h p F) (N : NormalizedChange F (Spec.algebraMap k F) (X ↘ Spec (.of k))) :
    pullback (N.π ≫ Extend.fst k F X) L = 1 := by
  have := h.integral
  have := h.regularScheme
  have := w.finite
  have := N.integral
  have := N.normal
  have := N.finite
  have : IsFinite (Spec.algebraMap k F) :=
    (IsFinite.SpecMap_iff _).mpr (RingHom.finite_algebraMap.mpr inferInstance)
  let f := N.π ≫ Extend.fst k F X
  obtain ⟨dom, ht⟩ := Frobenius.extension_height h w.height N
  have : IsDominant f := dom
  have : IsFinite f := by unfold f Extend.fst; infer_instance
  obtain ⟨-, -, -, -, uni⟩ := root_factor f
    (Scheme.natCast_eq_zero_of_hom (X ↘ Spec (.of k)) (characteristic k p)) (height_generic f ht)
  let _ : N.Y.Over (Spec (.of F)) := ⟨N.π ≫ Extend.base k F X⟩
  have : IsProper (N.Y ↘ Spec (.of F)) := N.proper
  have := isNoetherian_of_finiteType (N.Y ↘ Spec (.of F))
  have const := Twist.constants N.π rfl (Canonical.generic_mono N) geom
  have comm : f ≫ (X ↘ Spec (.of k)) = (N.Y ↘ Spec (.of F)) ≫ Spec.algebraMap k F := by
    unfold f
    rw [Category.assoc, (Extend.square k F X).w]
    exact (Category.assoc _ _ _).symm
  let b : HeightCover k X p :=
    ⟨F, inferInstance, Spec.algebraMap k F, inferInstance, N.Y, inferInstance,
      N.integral, N.normal, N.proper, const, f, inferInstance, uni, ht, comm⟩
  obtain ⟨D, formula, det, moves⟩ := w.formula N can (by omega)
  have cf : CoverFormula h b (mk ω) D := ⟨formula, det, moves⟩
  exact transfer_ge_five (b := b) hp h num cf line

open Twist

theorem Twist.integral_ge_seven (hp : 7 ≤ p)
    (h : RegularSurface k X) (can : IsCanonical k X ω) (pow : mk ω ^ p = 1)
    (ord : orderOf L = p) :
    let _ := h.integral
    let _ := Extend.over k (RatFunc k) X
    let g := Extend.fst k (RatFunc k) X
    let _ := (surface (Extend.square k (RatFunc k) X) h).integral
    ∀ [IsDominant g] {d : Datum p L} (c : CyclicCover p (coefficient k d g)),
      let _ := c.over (RatFunc k)
      GeometricallyIntegral (c.Y ↘ Spec (.of (RatFunc k))) := by
  intro _ _ g _ _ d c _
  let K := RatFunc k
  have : CharP K p := charP_of_injective_ringHom (algebraMap k K).injective p
  have q := Extend.square k K X
  have s := surface q h
  have v := regular_variety h
  have t := Twist.projective q c v ord
  have := t.proper
  have dim : topologicalKrullDim c.Y = 2 :=
    (IsUniversalHomeomorphism.isHomeomorph c.f).topologicalKrullDim_eq.trans s.dimension
  have r : RegularSurface K c.Y :=
    ⟨t.integral, dim, t.regular.isRegularLocalRing_stalk, t.proper, t.ample, t.constants⟩
  let η := (InvertibleSheaf.pullback g).obj ω
  let Ω := (InvertibleSheaf.pullback c.f).obj η
  have dual : IsCanonical K c.Y Ω :=
    Twist.canonical q c v (n := 2) (ω := η) (canonicalBaseChange k (RatFunc k) h ω can)
  refine regularCase hp r Ω dual (NumTrivial.nef_neg ?_)
  apply torsion_numTrivial (n := p) (by omega)
  change mk ((InvertibleSheaf.pullback c.f).obj ((InvertibleSheaf.pullback g).obj ω)) ^ p = 1
  rw [← pullback_mk, ← pullback_mk, ← pullback_pow, ← pullback_pow, pow,
    pullback_one, pullback_one]

/-- Every numerically trivial line is trivial in large characteristic
on a geometrically nonnormal surface with numerically trivial canonical class. -/
theorem line_trivial_ge_seven (hp : 7 ≤ p)
    (h : RegularSurface k X) (can : IsCanonical k X ω) (num : NumTrivial k X (mk ω))
    (nn : ¬ GeomNormal k X) (line : NumTrivial k X L) : L = 1 := by
  by_contra ne
  have := h.integral
  have pos := (Fact.out : p.Prime).one_lt
  have := infinite_of_nonnormal h nn
  have int := regularCase hp h ω can num.nef_neg
  have pow := line_power_ge_five (by omega) h can num nn line
  have ord := orderOf_eq_prime pow ne
  obtain ⟨F, field, alg, w⟩ := exists_witness pos h nn
  have := w.finite
  let N := h.normalizedChange F (Spec.algebraMap k F)
  have := N.integral
  have := N.normal
  let _ : N.Y.Over (Spec (.of F)) := ⟨N.π ≫ Extend.base k F X⟩
  have : IsProper (N.Y ↘ Spec (.of F)) := N.proper
  have := (Frobenius.extension_height h w.height N).1
  have triv := normalized_ge_five (by omega) h can num int line w N
  let K := RatFunc k
  have : CharP K p := charP_of_injective_ringHom (algebraMap k K).injective p
  let _ := Extend.over k K X
  have q := Extend.square k K X
  have : Surjective (Extend.fst k K X) := MorphismProperty.of_isPullback q.flip inferInstance
  have := (surface q h).integral
  obtain ⟨d⟩ := datum pow
  obtain ⟨c⟩ := exists_cover (regular_variety h) d ne q
  let _ := c.over K
  have bad := Twist.nonreduced q c (regular_variety h) int N.π rfl (Canonical.generic_mono N) triv
  have powK := line_power_ge_five (by omega) h can num nn num
  have : GeometricallyIntegral (c.Y ↘ Spec (.of K)) :=
    integral_ge_seven hp h can powK ord c
  exact bad inferInstance

omit [Fact p.Prime] in
/-- Eff 1.1(C) in characteristic at least five, even without the Albanese condition. -/
theorem caseC_ge_five (hp : 5 ≤ p) (h : RegularSurface k X) (can : IsCanonical k X ω)
    (test : TestDegrees k X ω (· = 0)) (nn : ¬ GeomNormal k X) :
    (7 ≤ p → mk ω = 1) ∧ (p = 5 → mk ω ^ p = 1) := by
  have : Fact p.Prime := ⟨CharP.char_is_prime_of_two_le k p (by omega)⟩
  have num := (numTrivial_mk ω).mpr test
  exact ⟨fun large ↦ line_trivial_ge_seven large h can num nn num,
    fun _ ↦ line_power_ge_five hp h can num nn num⟩

#print axioms HeightCover.resolve_odd
#print axioms AlphaCover.resolve_odd
#print axioms full_resolution_odd
#print axioms line_power_ge_five
#print axioms line_trivial_ge_seven
#print axioms caseC_ge_five


end Surfaces.Eff
