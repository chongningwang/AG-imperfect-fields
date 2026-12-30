/-
Copyright (c) 2026 The Surfaces contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Surfaces contributors
-/
module

public import Surfaces.Eff.CaseB

/-! # The canonical exponent for each horizontal configuration in Eff 5.1 -/

public section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry Surfaces.Red
open TauCeti.AlgebraicGeometry.LineBundleClass

namespace Surfaces.Eff

universe u

open RegularSurface Modification

variable {k : Type u} [Field k] {X : Scheme.{u}} [X.Over (Spec (.of k))]
  {h : RegularSurface k X} {ω : InvertibleSheaf X} {p : ℕ} [Fact p.Prime] [CharP k p]

/-- Keep the multiplicity and degree of a horizontal prime when descending
the canonical exponent from the ruling to the original surface. -/
theorem ResolvedChange.caseB_component (m : ResolvedChange h p ω)
    (can : IsCanonical k X ω) (num : NumTrivial k X (LineBundleClass.mk ω))
    (nt : ¬ TrivialAlbanese k X) (r : NegativeRuling m.b.F m.A.Y m.K) :
    let _ := m.A.regular.integral
    ∃ (i : CodimensionOnePoint m.A.Y) (n : ℕ), strict m.A.σ m.D i = n ∧
      RulingExponent p n (horizontalDegree (onPrime r.g i)) (LineBundleClass.mk ω ^ p) := by
  intro _
  have := h.integral
  have := m.b.characteristic
  have hp := (Fact.out : p.Prime).one_lt
  obtain ⟨_, _, _, pa, ha, nc⟩ := (nonconstant_iff h.constants).mp nt
  have c := m.cycle
  obtain ⟨i, n, mult, pos, hd, conf⟩ := conic_horizontal hp c.strict.effective
    (c.generic_relation r.base r.ample (r.degree c.theory)
      (r.vertical h m.b.v m.square nt c.theory))
  obtain ⟨gen, tr⟩ := horizontal_geometry m.A.regular h (m.b.Y ↘ Spec (.of m.b.F))
    (IsUniversalHomeomorphism.isHomeomorph m.b.f) can num m.b.v m.square pa ha
    ((r.images h m.b.v m.square c.theory pa ha nc).2 i (horizontal_dominant hd))
  have step := c.component r.base (m.b.ample h) (r.descent c.theory c.num)
    (m.section_powers nt r) gen mult pos tr hd conf
  have descend {a : ℕ}
      (t : pullback m.A.σ (pullback m.b.f (LineBundleClass.mk ω)) ^ a = 1) :
      (LineBundleClass.mk ω ^ p) ^ a = 1 := by
    rw [← pow_mul]
    exact resolved_descent h m.A.σ m.b.f m.b.generic t
  refine ⟨i, n, mult, ?_⟩
  rcases step with ⟨e, b, d, t⟩ | ⟨e, b, d, t⟩ | ⟨e, b, d, t⟩ | ⟨e, b, d, t⟩
  · exact .inl ⟨e, b, d, by simpa using descend (a := 1) (by rw [pow_one, t])⟩
  · exact .inr (.inl ⟨e, b, d, descend t⟩)
  · exact .inr (.inr (.inl ⟨e, b, d, descend t⟩))
  · exact .inr (.inr (.inr ⟨e, b, d, descend t⟩))

end Surfaces.Eff
