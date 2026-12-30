/-
Copyright (c) 2026 The Curves contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Curves contributors
-/
module

public import Curves.LineRegular
public import Curves.ArtinFactor
public import Curves.PoleAtInfinity

/-! # Artin–Schreier equations on regular covers of the line -/

@[expose] public section
noncomputable section

open CategoryTheory AlgebraicGeometry TauCeti TauCeti.AlgebraicGeometry Module

universe u

namespace Curves.Cover

variable {k : Type u} [Field k] {p : ℕ} [Fact p.Prime] {r : RatFunc k}

abbrev lineFunction (r : RatFunc k) : (projectiveLine k).functionField :=
  (projectiveLine.functionFieldEquiv k).symm r

theorem line_obstruction {n : ℕ} (hr : r.intDegree = n) (hn : ¬ p ∣ n)
    (b : (projectiveLine k).functionField) : b ^ p - b ≠ lineFunction r := by
  intro h
  let i := projectiveLine.functionFieldEquiv k
  apply Curves.Infinity.not_artin_schreier (Fact.out : p.Prime).one_lt hr hn (i b)
  rw [← map_pow, ← map_sub, h]
  exact i.apply_symm_apply r

variable {E : Type u} [Field E] [Algebra k E] [Algebra (RatFunc k) E]
  [IsScalarTower k (RatFunc k) E] [FiniteDimensional (RatFunc k) E]

omit [Fact p.Prime] in
theorem line_artin_root {z : E} (hz : z ^ p - z = algebraMap (RatFunc k) E r) :
    (lineEquiv k E).symm z ^ p - (lineEquiv k E).symm z =
      (lineCover k E).functionFieldMap.hom (lineFunction r) := by
  apply (lineEquiv k E).injective
  rw [map_sub, map_pow, AlgEquiv.apply_symm_apply, hz, line_pullback, lineFunction,
    AlgEquiv.apply_symm_apply]

end Curves.Cover
