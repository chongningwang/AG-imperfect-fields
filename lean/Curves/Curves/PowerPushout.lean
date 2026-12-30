/-
Copyright (c) 2026 The Curves contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Ramification contributors
-/
module

public import Curves.PowerCharts
public import Mathlib.Algebra.Category.Ring.Constructions

/-! # Power containment and locality of pushouts -/

@[expose] public section
noncomputable section

open CategoryTheory Limits AlgebraicGeometry TauCeti.AlgebraicGeometry MonoidalCategory

universe u

namespace Curves.HasPowers

theorem local_desc {R T S : CommRingCat.{u}} (i : R ⟶ T) (j : T ⟶ S)
    [IsLocalHom (i ≫ j).hom] {q : ℕ} (hq : 0 < q) (h : HasPowers q i.hom) :
    IsLocalHom j.hom := by
  refine ⟨fun x hx ↦ ?_⟩
  obtain ⟨a, ha⟩ := h x
  have hu : IsUnit ((i ≫ j).hom a) := by
    change IsUnit (j.hom (i.hom a))
    rw [ha, map_pow]
    exact hx.pow q
  have hv := (isUnit_of_map_unit (i ≫ j).hom a hu).map i.hom
  rw [ha] at hv
  exact isUnit_of_dvd_unit (dvd_pow_self _ hq.ne') hv

variable {A B R T : CommRingCat.{u}} {f : A ⟶ B} {a : A ⟶ R} {b : B ⟶ T} {g : R ⟶ T}
  (sq : IsPushout f a b g) {p e : ℕ}

include sq in
theorem extend [ExpChar T p] (h : HasPowers (p ^ e) f.hom) :
    HasPowers (p ^ e) g.hom := by
  let D := g.hom.range.comap (iterateFrobenius T p e)
  have ht : Subring.closure (Set.range b ∪ Set.range g) ≤ D := by
    apply Subring.closure_le.mpr
    rintro _ (⟨y, rfl⟩ | ⟨y, rfl⟩)
    · obtain ⟨x, hx⟩ := h y
      refine ⟨a x, ?_⟩
      change (a ≫ g).hom x = b.hom y ^ p ^ e
      rw [← sq.w]
      exact (congrArg b.hom hx).trans (map_pow _ _ _)
    · exact ⟨y ^ p ^ e, map_pow g.hom _ _⟩
  rw [CommRingCat.closure_range_union_range_eq_top_of_isPushout sq] at ht
  exact fun x ↦ ht (show x ∈ (⊤ : Subring T) from trivial)

include sq in
theorem local_pushout (k : Type u) [Field k] [ExpChar k p] [Algebra k R]
    (h : HasPowers (p ^ e) f.hom) {S : CommRingCat.{u}} [IsLocalRing S]
    (j : T ⟶ S) [IsLocalHom (g ≫ j).hom] :
    IsLocalRing T ∧ IsLocalHom g.hom ∧ IsLocalHom j.hom := by
  have : Nontrivial T := j.hom.domain_nontrivial
  let _ := (g.hom.comp (algebraMap k R)).toAlgebra
  have := expChar_of_injective_algebraMap (algebraMap k T).injective p
  have := local_desc g j (pow_pos (expChar_pos k p) e) (extend sq h)
  exact ⟨j.hom.domain_isLocalRing, isLocalHom_of_comp g.hom j.hom, this⟩

end Curves.HasPowers

namespace Curves.Modification

open IsLocalRing

theorem factor_stalk {V : Scheme.{u}} {x : V} {R : CommRingCat.{u}} [IsLocalRing R]
    (s : Spec R ⟶ V) (h : s (closedPoint R) = x) :
    ∃ φ : V.presheaf.stalk x ⟶ R, Spec.map φ ≫ V.fromSpecStalk x = s := by
  subst x
  exact ⟨Scheme.stalkClosedPointTo s, Scheme.Spec_stalkClosedPointTo_fromSpecStalk s⟩

theorem stalk_ext {V : Scheme.{u}} {x : V} {R : CommRingCat.{u}}
    {φ ψ : V.presheaf.stalk x ⟶ R}
    (he : Spec.map φ ≫ V.fromSpecStalk x = Spec.map ψ ≫ V.fromSpecStalk x) : φ = ψ :=
  Spec.map_injective ((cancel_mono _).mp he)

end Curves.Modification
