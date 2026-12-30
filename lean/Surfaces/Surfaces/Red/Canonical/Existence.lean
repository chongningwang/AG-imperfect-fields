/-
Copyright (c) 2026 The Surfaces contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Surfaces contributors
-/
module

public import Curves.HeightOne.Existence
public import Surfaces.Red.Canonical.Spreading

/-! # Constructing the relative canonical Weil divisor for a finite height-one map -/

public section
noncomputable section

open CategoryTheory Limits AlgebraicGeometry TauCeti.AlgebraicGeometry Filter

namespace Surfaces.Red.Canonical

universe u

variable {X Y : Scheme.{u}} [IsIntegral X] [IsIntegral Y] [IsNoetherian X]
  [IsNoetherian Y] [IsNormalScheme X] [IsNormalScheme Y] {p : ℕ}

section Surface

variable {k : Type u} [Field k] [X.Over (Spec (.of k))] [ExpChar k p]

omit [IsIntegral X] [AlgebraicGeometry.IsNoetherian X] [IsNormalScheme X] in
/-- On the normalized reduction, construct the relative divisor and the two
parts of the correction simultaneously. No duality datum is required as input. -/
theorem finite_formula (h : RegularSurface k X)
    (N : NormalizedChange k (frobeniusBase k p) (X ↘ Spec (.of k)))
    (hp : 1 < p) [IsFinite (frobeniusBase k p)] (ω : InvertibleSheaf X)
    (bad : ¬ IsReduced (pullback (X ↘ Spec (.of k)) (frobeniusBase k p))) :
    let _ := h.integral
    let _ := N.integral
    let _ := N.proper
    let _ := isNoetherian_of_finiteType
      (N.π ≫ pullback.snd (X ↘ Spec (.of k)) (frobeniusBase k p))
    let f := N.π ≫ pullback.fst (X ↘ Spec (.of k)) (frobeniusBase k p)
    let _ : IsDominant f := (Frobenius.normalized_height h N (by omega)).1
    let _ := f.functionFieldMap.hom.toAlgebra
    let L := LineBundleClass.pullback f (LineBundleClass.mk ω)
    let m := Frobenius.multiple h N
    ∃ (D : SchemeWeilDivisor N.Y) (P Q : Scheme.CartierDivisor N.Y)
      (M F : SchemeWeilDivisor N.Y), FiniteDuality X.functionField D ∧
      P.toLineBundleClass = L ∧ Movable M ∧ M ≠ 0 ∧ Fixed (M + F) F ∧
      Q.toWeilDivisor = D + P.toWeilDivisor + (p - 1) • (M + F) ∧
      Q.toLineBundleClass = L ∧
      m (D + P.toWeilDivisor) * (m M * m F) ^ (p - 1) = L ^ p := by
  intro ix iy pr no f dom alg L m
  have := N.finite
  have := N.normal
  have := h.regularScheme
  have := h.proper
  have := isNoetherian_of_finiteType (X ↘ Spec (.of k))
  have := expChar_of_injective_algebraMap (algebraMap k X.functionField).injective p
  obtain ⟨D, hd⟩ := exists_duality f hp (Frobenius.normalized_height h N (by omega)).2
  obtain ⟨P, Q, M, F, data⟩ := pullbackFormula h N hp ω D bad hd
  exact ⟨D, P, Q, M, F, hd, data⟩

end Surface

end Surfaces.Red.Canonical
