/-
Copyright (c) 2026 The Surfaces contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Surfaces contributors
-/
module

public import Surfaces.Eff.PositiveCase

/-! # The canonical torsor over a resolved surface change (Eff 3.8(2)) -/

public section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry Surfaces.Red
open TauCeti.AlgebraicGeometry.LineBundleClass

namespace Surfaces.Eff

universe u

/-- Dropping an effective summand weakens the order bounds on the same root equation. -/
theorem AlphaClass.drop_effective {Z : Scheme.{u}} [IsIntegral Z] [IsLocallyNoetherian Z]
    {H D : SchemeWeilDivisor Z} {p : ℕ} {a : Z.functionField}
    (cls : AlphaClass p (H + D) a) (eff : 0 ≤ D) : AlphaClass p H a := by
  refine ⟨cls.nonpower, fun x ↦ ?_⟩
  obtain ⟨U, hx, b, bound⟩ := cls.bound x
  refine ⟨U, hx, b, fun ne i hi ↦ le_trans ?_ (bound ne i hi)⟩
  rw [smul_add, Finsupp.add_apply]
  simp only [Finsupp.smul_apply, nsmul_eq_mul]
  exact le_add_of_nonneg_right (mul_nonneg (by positivity) (eff i))

namespace ResolvedChange

variable {k : Type u} [Field k] {X : Scheme.{u}} [X.Over (Spec (.of k))]
  {h : RegularSurface k X} {ω : InvertibleSheaf X} {p : ℕ} [Fact p.Prime] [CharP k p]
  (m : ResolvedChange h p ω) {Z : Model m.b.F}

/-- The inclusion of the original function field in the field of the torsor
has height one. The intermediate embedding identifies the field of the
contracted model with that of the resolution. -/
theorem canonical_torsor_height (g : m.A.Y ⟶ Z.X) [IsModification g]
    (cmp : EffectiveDiscrepancy m.model Z g) {j : ℕ} (hj : 0 < j)
    {D : SchemeWeilDivisor Z.X} (eff : 0 ≤ D)
    (c : AlphaCover m.b.F p (j • (-Z.K) + D)) :
    let _ := h.integral
    let _ := m.A.regular.integral
    ∃ ι : X.functionField →+* Z.X.functionField,
      g.functionFieldMap.hom.comp ι = (m.A.σ ≫ m.b.f).functionFieldMap.hom ∧
      Frobenius.HeightOne p (c.b.f.functionFieldMap.hom.comp ι) := by
  intro _ _
  have := m.b.characteristic
  have := charP_of_injective_ringHom (algebraMap m.b.F Z.X.functionField).injective p
  have := charP_of_injective_ringHom c.b.f.functionFieldMap.hom.injective p
  let _ := c.b.f.functionFieldMap.hom.toAlgebra
  let e := RingEquiv.ofBijective g.functionFieldMap.hom (Modification.bijective g)
  let ι := e.symm.toRingHom.comp (m.A.σ ≫ m.b.f).functionFieldMap.hom
  have comm (x) : g.functionFieldMap.hom (ι x) = (m.A.σ ≫ m.b.f).functionFieldMap.hom x :=
    e.apply_symm_apply _
  refine ⟨ι, RingHom.ext comm, height_adjoin c.basis.adjoin_gen_eq_top _ ?_ ?_⟩
  · intro z
    obtain ⟨a, ha⟩ := m.height (g.functionFieldMap.hom z)
    have eq : ι a = z ^ p := g.functionFieldMap.hom.injective (by rw [comm, ha, map_pow])
    refine ⟨a, ?_⟩
    rw [RingHom.comp_apply, eq, map_pow]
    rfl
  · obtain ⟨a, ha⟩ := m.canonical_root g cmp hj (c.cls.drop_effective eff)
    have eq : ι a = c.a := g.functionFieldMap.hom.injective ((comm a).trans ha)
    exact ⟨a, by rw [RingHom.comp_apply, eq]; exact c.eq⟩

/-- A line killed on the extra cover descends with one factor of p, even at p = 2. -/
theorem via_canonical_effective (g : m.A.Y ⟶ Z.X) [IsModification g]
    (cmp : EffectiveDiscrepancy m.model Z g) {j : ℕ} (hj : 0 < j)
    {D : SchemeWeilDivisor Z.X} (eff : 0 ≤ D)
    (c : AlphaCover m.b.F p (j • (-Z.K) + D)) {L : LineBundleClass X}
    {M : LineBundleClass Z.X} (eq : pullback m.A.σ (pullback m.b.f L) = pullback g M)
    (triv : pullback c.b.f M = 1) : L ^ p = 1 := by
  have := m.b.characteristic
  have := m.A.regular.integral
  have := h.integral
  have := h.regularScheme
  exact c.descend m.A.regular (m.A.σ ≫ m.b.f) m.height g
    (m.canonical_root g cmp hj (c.cls.drop_effective eff)) (by rw [← pullback_comp, eq]) triv

end ResolvedChange
end Surfaces.Eff
