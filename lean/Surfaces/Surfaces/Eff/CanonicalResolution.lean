/-
Copyright (c) 2026 The Surfaces contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Surfaces contributors
-/
module

public import Surfaces.Eff.RegularDualizing
public import Surfaces.Eff.RationalAssembly
import TauCeti.FieldTheory.IsSepClosed

/-! # Reduction of Red 1.2 to rational models with a canonical line bundle -/

public section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry Surfaces.Red

namespace Surfaces.Eff

universe u

/-- Resolution restricted to rational models admitting a canonical line bundle. -/
@[expose] def CanonicalRationalResolution (p : ℕ) : Prop :=
  ∀ (k : Type u) [Field k] [CharP k p] [IsSepClosed k]
    {Z : Scheme.{u}} [Z.Over (Spec (.of k))], RationalModel (Z ↘ Spec (.of k)) →
    ∀ L : InvertibleSheaf Z, IsCanonical k Z L →
    ∃ (D : Scheme.{u}) (_ : IsIntegral D) (g : D ⟶ Z), IsModification g ∧ HasAmpleLine D ∧
      ∀ d : D, IsRegularLocalRing (D.presheaf.stalk d)

variable {p : ℕ}

/-- First make the dualizing sheaf invertible by blowing up singular points,
then resolve the resulting model. -/
theorem CanonicalRationalResolution.rational (resolve : CanonicalRationalResolution.{u} p) :
    RationalSurfaceResolution.{u} p := by
  intro k _ _ _ X _ proper int norm dim amp rat
  have h : RationalModel (X ↘ Spec (.of k)) := ⟨int, norm, proper, dim, amp, rat⟩
  obtain ⟨Z, f, t, model, L, can⟩ := h.canonical_tower
  let _ : Z.Over (Spec (.of k)) := ⟨f ≫ X ↘ Spec (.of k)⟩
  have := (h.tower t.closed).1
  obtain ⟨D, i, g, m, a, r⟩ := resolve k model L can
  exact ⟨D, i, g ≫ f, inferInstance, a, r⟩

/-- The remaining resolution input to Red 1.2 may assume canonical invertibility. -/
theorem regularCase_of_canonical_rational_resolution {k : Type u} [Field k] [CharP k p]
    {X : Scheme.{u}} [X.Over (Spec (.of k))] (resolve : CanonicalRationalResolution.{u} p) :
    RegularCase k X p :=
  regularCase_of_rational_resolution resolve.rational

end Surfaces.Eff
