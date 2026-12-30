/-
Copyright (c) 2026 The Surfaces contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Surfaces contributors
-/
module

public import Surfaces.Eff.BranchTermination
public import Surfaces.Eff.FullResolution
public import Surfaces.Eff.AlphaResolution
public import Surfaces.Eff.CanonicalExists

/-! # Height-one covers over infinite fields of odd characteristic -/

public section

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
variable {A : Model k} {T : SchemeWeilDivisor A.X}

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

variable {ω : InvertibleSheaf X}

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

end Surfaces.Eff
