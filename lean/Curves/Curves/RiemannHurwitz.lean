/-
Copyright (c) 2026 The Curves contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Curves contributors
-/
module

public import Curves.RiemannRoch
public import Curves.SourceDifferent

/-! # Riemann–Hurwitz for a finite separable cover over an arbitrary field -/

@[expose] public section
noncomputable section

open CategoryTheory MonoidalCategory AlgebraicGeometry TauCeti.AlgebraicGeometry
open AlgebraicGeometry.Scheme.Modules

universe u

namespace Curves.Cover

variable (k : Type u) [Field k] {X Y : Scheme.{u}}
  [X.Over (Spec (.of k))] [X.IsCurveOver k] [IsNormalScheme X]
  [Y.Over (Spec (.of k))] [Y.IsCurveOver k] [∀ y : Y, IsRegularLocalRing (Y.presheaf.stalk y)]
  (f : X ⟶ Y) [IsDominant f] [IsFinite f] [f.IsOver (Spec (.of k))]

/-- Riemann–Hurwitz in terms of the different, with absolute residue degrees and Euler
characteristics computed over the ground field. -/
theorem riemannHurwitz (hs : Separable f) :
    letI := f.functionFieldMap.hom.toAlgebra
    (∑ᶠ x : closedPoints X, (Module.finrank k (X.residueField x.val) : ℤ) *
      differentExponent k f hs x) =
    2 * ((Module.finrank Y.functionField X.functionField : ℤ) *
      eulerCharBelow k Y (𝟙_ Y.Modules) 2 - eulerCharBelow k X (𝟙_ X.Modules) 2) := by
  let _ := f.functionFieldMap.hom.toAlgebra
  have := flat k f
  have := Scheme.IsCurveOver.isNoetherian k Y
  have : (𝟙_ X.Modules).IsQuasicoherent := isQuasicoherent_structureSheaf X
  have hr := euler_add_dual k (bundle f)
  have he : eulerCharBelow k Y (bundle f).obj 2 = eulerCharBelow k X (𝟙_ X.Modules) 2 :=
    eulerCharBelow_pushforward_of_isAffineHom k f (𝟙_ X.Modules) 2
  rw [he, bundle_rank] at hr
  rw [← euler_sub_eq_source_different k f hs]
  change eulerCharBelow k Y (bundle f).dual.obj 2 - _ = _
  omega

/-- A separable cover contributes a nonnegative Euler characteristic defect. -/
theorem euler_le_degree_mul (hs : Separable f) :
    letI := f.functionFieldMap.hom.toAlgebra
    eulerCharBelow k X (𝟙_ X.Modules) 2 ≤ (Module.finrank Y.functionField X.functionField : ℤ) *
      eulerCharBelow k Y (𝟙_ Y.Modules) 2 := by
  let _ := f.functionFieldMap.hom.toAlgebra
  have h := riemannHurwitz k f hs
  have hn : 0 ≤ ∑ᶠ x : closedPoints X, (Module.finrank k (X.residueField x.val) : ℤ) *
      differentExponent k f hs x :=
    finsum_nonneg fun _ ↦ mul_nonneg (Int.natCast_nonneg _) (Int.natCast_nonneg _)
  omega

end Curves.Cover
