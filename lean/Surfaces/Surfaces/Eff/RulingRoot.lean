/-
Copyright (c) 2026 The Surfaces contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Surfaces contributors
-/
module

public import Surfaces.Eff.CanonicalTorsorHeight

/-! # Height descent for an effective twist of the anticanonical class

The effective twist contributes to the same correction as the exceptional
discrepancy in the derivative argument.
-/

public section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry Surfaces.Red
open TauCeti.AlgebraicGeometry.LineBundleClass

namespace Surfaces.Eff

universe u

variable {k : Type u} [Field k] {X : Scheme.{u}} [X.Over (Spec (.of k))]
  {h : RegularSurface k X} {ω : InvertibleSheaf X} {L : LineBundleClass X}
  {p : ℕ} [Fact p.Prime] [CharP k p]

namespace ResolvedChange

variable (m : ResolvedChange h p ω)

theorem via_twist {Z : Model m.b.F} (g : m.A.Y ⟶ Z.X) [IsModification g]
    (cmp : EffectiveDiscrepancy m.model Z g) {D : SchemeWeilDivisor Z.X}
    (eff : ∀ i, 0 ≤ D i) (c : AlphaCover m.b.F p (-Z.K + D)) {M : LineBundleClass Z.X}
    (eq : pullback m.A.σ (pullback m.b.f L) = pullback g M)
    (triv : pullback c.b.f M = 1) : L ^ p = 1 := by
  have step := m.via_canonical_effective g cmp Nat.one_pos (D := D) eff (L := L) (M := M)
  rw [one_smul] at step
  exact step c eq triv

end ResolvedChange

end Surfaces.Eff
