/-
Copyright (c) 2026 The Surfaces contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Surfaces contributors
-/
module

public import Surfaces.Eff.SplitBoundary
public import Surfaces.Eff.RulingRank
public import Surfaces.Eff.RuledTwist
public import Surfaces.Eff.CurveTrace

/-! # Nefness and equality along a ruled contraction sequence (Eff 3.15) -/

public section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry Surfaces.Red

namespace Surfaces.Eff

universe u

open RegularSurface

variable {k : Type u} [Field k]

/-- A sequence of model steps ending at the given ruling. The compatibility
at each step is the fiber-degree identity supplied by ruling_down. -/
inductive RulingContraction {Z : Model k} (t : NegativeRuling k Z.X Z.K) :
    {A : Model k} → NegativeRuling k A.X A.K → (A.X ⟶ Z.X) → Prop
  | refl : RulingContraction t t (𝟙 _)
  | step {A B : Model k} {r : NegativeRuling k A.X A.K} {u : NegativeRuling k B.X B.K}
      (s : Model.Step A B) (deg : ∀ D, fiberDegree u.g (s.data.push D) = fiberDegree r.g D)
      {f : B.X ⟶ Z.X} (tail : RulingContraction t u f) :
      RulingContraction t r (s.f ≫ f)

variable {A Z : Model k} {r : NegativeRuling k A.X A.K} {t : NegativeRuling k Z.X Z.K}
  {H V : SchemeWeilDivisor A.X} {f : A.X ⟶ Z.X}

/-- A relatively minimal endpoint is anti-nef. Square zero rules out
even the first contraction and forces both boundary equalities. -/
theorem SplitBoundary.ruled_equality (b : SplitBoundary A r H V)
    (run : RulingContraction t r f) (min : RelMinimal Z.regular t)
    (th : Z.regular.SerreTheory Z.K) :
    Z.AntiNef ∧ (Z.regular.pairing Z.K Z.K = 0 →
      IsIso f ∧ V = 0 ∧ A.regular.pairing H H = 0 ∧
      ∀ D, Z.regular.pairing D Z.K = 0 → Z.regular.pairing D D = 0) := by
  induction run with
  | refl =>
    refine ⟨b.anti min, fun sq ↦ ?_⟩
    obtain ⟨z, iso⟩ := b.flat min sq
    exact ⟨inferInstance, z, iso, fun _ orth ↦ min.isotropic th sq orth⟩
  | step s deg _ ih =>
    obtain ⟨nef, eq⟩ := ih (b.push s deg)
    refine ⟨nef, fun sq ↦ ?_⟩
    obtain ⟨-, z, iso, -⟩ := eq sq
    exact (b.obstruction s z iso).elim

open Scheme.Modules Trace
open TauCeti.AlgebraicGeometry.LineBundleClass

/-- Eff 3.14, numerical part. B is a divisor representing the pullback
of the dualizing line on the base of the ruling. -/
theorem NegativeRuling.relative_intersection (r : NegativeRuling k A.X A.K)
    (nef : A.AntiNef) (gen : 0 < Scheme.genus k r.B)
    {ω : InvertibleSheaf r.B} (dual : DualizingAt k r.B 1 ω.obj)
    {B : SchemeWeilDivisor A.X} (rep : A.regular.line B =
      LineBundleClass.pullback r.g (LineBundleClass.mk ω)) :
    A.regular.pairing A.K (A.K - B) =
      A.regular.pairing A.K A.K + 2 * eulerDegree k (LineBundleClass.mk ω) ∧
    0 ≤ A.regular.pairing A.K (A.K - B) ∧
    (A.regular.pairing A.K (A.K - B) = 0 ↔
      A.regular.pairing A.K A.K = 0 ∧ Scheme.genus k r.B = 1) := by
  have deg := dual.degree
  rw [finrank_cohomology_zero_trivial_eq_one_of_surjective k
    (r.base_constants A.regular).2] at deg
  obtain ⟨_, test⟩ := r.test A.regular
  have sq := test.nef_square A.serre nef
  rw [map_neg A.regular.pairing, LinearMap.neg_apply, map_neg, neg_neg] at sq
  rw [map_sub, fiber_pairing A.regular r.base rep, r.degree A.serre]
  omega

/-- Under positive relative intersection a nontrivial numerically trivial line
forces characteristic two and a cover killing every numerically trivial line. -/
theorem NegativeRuling.cover_of_relative_positive {p : ℕ} [Fact p.Prime] [CharP k p]
    (r : NegativeRuling k A.X A.K) (can : CanonicalModel A)
    (geom : SurfaceGeometryIn.{u} p) (nef : A.AntiNef)
    {ω : InvertibleSheaf r.B} (dual : DualizingAt k r.B 1 ω.obj)
    {B : SchemeWeilDivisor A.X} (rep : A.regular.line B =
      LineBundleClass.pullback r.g (LineBundleClass.mk ω))
    (pos : 0 < A.regular.pairing A.K (A.K - B))
    {L : LineBundleClass A.X} (num : NumTrivial k A.X L) (ne : L ≠ 1) :
    p = 2 ∧ ∃ D : SchemeWeilDivisor A.X, (∀ i, 0 ≤ D i) ∧
      ∃ c : AlphaCover k p (-A.K + D), ∀ M, NumTrivial k A.X M →
        LineBundleClass.pullback c.b.f M = 1 := by
  apply (r.alternative can geom nef num ne).resolve_left
  intro flat
  have eq := (r.relative_intersection nef (r.positive_genus A.serre num ne) dual rep).2.2
  exact pos.ne' (eq.mpr ⟨flat.2.1, flat.1⟩)

end Surfaces.Eff
