/-
Copyright (c) 2026 The Surfaces contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Surfaces contributors
-/
module

public import Surfaces.Eff.DoublePoint
import TauCeti.FieldTheory.IsSepClosed

/-! # Resolution by descent at double points -/

public section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry Surfaces.Red

namespace Surfaces.Eff

universe u

/-- On each singular model it suffices to find one decreasing blowup.
The relation may depend on the ground field. -/
@[expose] def DoublePointDescent (k : Type u) [Field k] : Prop :=
  ∃ r : Scheme.{u} → Scheme.{u} → Prop, WellFounded r ∧
    ∀ (X : Scheme.{u}) [X.Over (Spec (.of k))], RationalModel (X ↘ Spec (.of k)) →
      ∀ L : InvertibleSheaf X, IsCanonical k X L →
      (∀ x : X, ¬ IsRegularLocalRing (X.presheaf.stalk x) → IsClosed {x} ∧ embeddingDim x = 3) →
      (∃ x : X, ¬ IsRegularLocalRing (X.presheaf.stalk x)) →
      ∃ x : X, ¬ IsRegularLocalRing (X.presheaf.stalk x) ∧ r (X.fromSpecResidueField x).ker.blowup X

theorem DoublePointDescent.resolve {k : Type u} [Field k] [Infinite k]
    (descent : DoublePointDescent k) (X : Scheme.{u}) :
    ∀ [X.Over (Spec (.of k))], RationalModel (X ↘ Spec (.of k)) →
    ∀ L : InvertibleSheaf X, IsCanonical k X L →
    ∃ (D : Scheme.{u}) (g : D ⟶ X), SingularPointTower g ∧
      ∀ d : D, IsRegularLocalRing (D.presheaf.stalk d) := by
  obtain ⟨r, wf, step⟩ := descent
  induction X using wf.induction with
  | h X ih =>
    intro over h L can
    by_cases reg : ∀ x : X, IsRegularLocalRing (X.presheaf.stalk x)
    · exact ⟨X, 𝟙 X, .id, reg⟩
    obtain ⟨x, sing, lt⟩ := step X h L can
      (fun x s ↦ ⟨h.singular_closed x s, h.embedding_three L can x s⟩) (not_forall.mp reg)
    have cl := h.singular_closed x sing
    let J := (X.fromSpecResidueField x).ker
    let f := J.blowupToBase
    let _ : J.blowup.Over (Spec (.of k)) := ⟨f ≫ X ↘ Spec (.of k)⟩
    obtain ⟨D, g, t, regular⟩ := ih J.blowup lt (h.point x cl).2 _
      (h.crepant_point L can x cl sing)
    have one : SingularPointTower f := by
      simpa only [Category.comp_id] using SingularPointTower.step .id x cl sing
    exact ⟨D, g ≫ f, t.comp one, regular⟩

variable {p : ℕ}

theorem canonical_resolution_of_double_point_descent
    (desc : ∀ (k : Type u) [Field k] [CharP k p] [IsSepClosed k], DoublePointDescent k) :
    CanonicalRationalResolution.{u} p := by
  intro k _ _ _ X _ h L can
  obtain ⟨D, g, t, reg⟩ := (desc k).resolve X h L can
  obtain ⟨m, model⟩ := h.tower t.closed
  exact ⟨D, model.integral, g, m, model.ample, reg⟩

theorem regularCase_of_double_point_descent {k : Type u} [Field k] [CharP k p]
    {X : Scheme.{u}} [X.Over (Spec (.of k))]
    (desc : ∀ (K : Type u) [Field K] [CharP K p] [IsSepClosed K], DoublePointDescent K) :
    RegularCase k X p :=
  regularCase_of_canonical_rational_resolution (canonical_resolution_of_double_point_descent desc)

end Surfaces.Eff
