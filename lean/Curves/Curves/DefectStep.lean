/-
Copyright (c) 2026 The Curves contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Ramification contributors
-/
module

public import Curves.PowerFactor

/-! # Two cases in the growth of pointwise defects -/

@[expose] public section
noncomputable section

open CategoryTheory Limits AlgebraicGeometry TauCeti.AlgebraicGeometry MonoidalCategory
open AlgebraicGeometry.Scheme.Modules

universe u

namespace Curves.PowerSpan

open Module Cover ConstantExtension Modification

variable {m n r p a b : ℕ}

theorem lower_positive (h : r * m ≤ n) (hl : a ≤ 2 * m) : r * a ≤ 2 * n :=
  (Nat.mul_le_mul_left r hl).trans (by rw [mul_left_comm]; exact Nat.mul_le_mul_left 2 h)

theorem lower_zero (h : m ≤ n) (hd : p * a ≤ b)
    (hu : r * (p - 1) * b ≤ 2 * m) : r * p * (p - 1) * a ≤ 2 * n := by
  rw [mul_right_comm r p, mul_assoc]
  exact (Nat.mul_le_mul_left _ hd).trans (hu.trans (Nat.mul_le_mul_left 2 h))

variable (k : Type u) [Field k] {X Y Z : Scheme.{u}}
  [X.Over (Spec (.of k))] [X.IsCurveOver k] [IsRegular X]
  [Y.Over (Spec (.of k))] [Y.IsCurveOver k] [IsRegular Y]
  [Z.Over (Spec (.of k))] [Z.IsCurveOver k] [IsRegular Z]
  [GeometricallyIntegral (X ↘ Spec (.of k))]
  (f : X ⟶ Y) [IsDominant f] [IsFinite f] [f.IsOver (Spec (.of k))]
  (g : Y ⟶ Z) [IsDominant g] [IsFinite g] [g.IsOver (Spec (.of k))]
  {e : ℕ} [Fact p.Prime] [CharP k p]
  (hf : FieldPowers f (p ^ e)) (hg : FieldPowers g p)
  (df : fieldDegree f = p ^ e) (dg : fieldDegree g = p)
  (h : FieldPowers (f ≫ g) (p ^ (e + 1))) (d : fieldDegree (f ≫ g) = p ^ (e + 1))
  (x : closedPoints X)

include hf hg df dg h d in
theorem defect_lower :
    p ^ e * localDefect k g p (f x.val) ≤ localDefect k (f ≫ g) (p ^ (e + 1)) x.val := by
  have := geometric_cover f k
  obtain ⟨ht, _⟩ := geometric_defect k p _ _ h d x
  obtain ⟨hl, a, ha, hd⟩ := geometric_defect_prime k p g (onClosed f x) hg dg
  have : FiniteDimensional k (Z.presheaf.stalk (g (f x.val)) ⧸
      defect k p (stalkAlg k g (f x.val))) := hl
  rw [← df]
  exact lower_step k f g x.val (hf.stalk f _) (hg.stalk g _)
    (geometric_lifts k p _ _) (geometric_lifts k p _ _) a ha hd

include hf hg df dg h d in
theorem defect_upper (hz : localDefect k g p (f x.val) = 0)
    (hn : localDefect k (f ≫ g) (p ^ (e + 1)) x.val ≠ 0) :
    localDefect k f (p ^ e) x.val ≠ 0 ∧
      localDefect k f (p ^ e) x.val ≤ localDefect k (f ≫ g) (p ^ (e + 1)) x.val := by
  have := geometric_cover f k
  obtain ⟨ht, _⟩ := geometric_defect k p _ _ h d x
  obtain ⟨hu, _⟩ := geometric_defect k p _ _ hf df x
  have : FiniteDimensional k (Z.presheaf.stalk (g (f x.val)) ⧸
      defect k p (stalkAlg k g (f x.val))) :=
    (geometric_defect_prime k p g (onClosed f x) hg dg).1
  exact ⟨fun hu' ↦ hn (zero_step k f g x.val hu' hz),
    upper_step k f g _ (geometric_lifts_prime k p _) (hg.stalk g _)⟩

omit [IsRegular X] in
include hg dg in
theorem residue_step (hz : localDefect k g p (f x.val) = 0)
    (hs : ¬ Algebra.IsSeparable k (Z.residueField (g (f x.val)))) :
    p * finrank k (Z.residueField (g (f x.val))) ≤ finrank k (Y.residueField (f x.val)) := by
  have := geometric_cover f k
  let y := onClosed f x
  obtain ⟨ht, _⟩ := geometric_defect_prime k p g y hg dg
  exact residue_growth k g y (hg.stalk g _) hs hz

end Curves.PowerSpan
