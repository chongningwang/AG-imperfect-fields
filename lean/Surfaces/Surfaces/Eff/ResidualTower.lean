/-
Copyright (c) 2026 The Surfaces contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Surfaces contributors
-/
module

public import Surfaces.Eff.CartierPresentations
public import Surfaces.Eff.SimultaneousCartier
public import TauCeti.AlgebraicGeometry.IdealSheaf.Colon

/-! # Residual ideals under blowups at singular points -/

public section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry Scheme.IdealSheafData

namespace Surfaces.Eff

universe u

variable {Y Z : Scheme.{u}}

private theorem point_le (I : Y.IdealSheafData) (y : Y)
    (bad : ¬ (I.stalkIdeal y).IsPrincipal) :
    I ≤ (Y.fromSpecResidueField y).ker := by
  refine (le_support_iff_le_vanishingIdeal.mp (le_refl I.support)).trans
    (vanishingIdeal_le_ker_of_range_subset _ ?_)
  rw [Scheme.range_fromSpecResidueField, Set.singleton_subset_iff]
  apply (mem_support_iff_stalkIdeal_ne_top I y).mpr
  intro e
  apply bad
  rw [e]
  infer_instance

private theorem principal_mul {R : Type*} [CommRing R] {I J : Ideal R}
    (h : I.IsPrincipal) (g : J.IsPrincipal) : (I * J).IsPrincipal := by
  obtain ⟨a, rfl⟩ := h
  obtain ⟨b, rfl⟩ := g
  rw [Ideal.span_singleton_mul_span_singleton]
  infer_instance

private theorem principal_comap (I : Y.IdealSheafData) (f : Z ⟶ Y)
    (h : ∀ y, (I.stalkIdeal y).IsPrincipal) (z : Z) :
    ((I.comap f).stalkIdeal z).IsPrincipal := by
  rw [stalkIdeal_comap]
  obtain ⟨a, e⟩ := h (f z)
  rw [e, Ideal.map_span, Set.image_singleton]
  infer_instance

private theorem strict_factor {R : Type*} [CommRing R] [IsLocalRing R] [IsNoetherianRing R]
    (I J : Ideal R) (ne : I * J ≠ ⊥) (pr : J ≠ ⊤) : I * J < I := by
  refine lt_of_le_of_ne Ideal.mul_le_left fun eq ↦ ne ?_
  rw [eq]
  refine Submodule.eq_bot_of_eq_ideal_smul_of_le_jacobson_annihilator
    (IsNoetherian.noetherian I) (I := J) ?_ ?_
  · exact eq.symm.trans (mul_comm I J)
  · apply le_trans _ (Ideal.jacobson_mono (bot_le : (⊥ : Ideal R) ≤ I.annihilator))
    rw [IsLocalRing.jacobson_eq_maximalIdeal _ bot_ne_top]
    exact IsLocalRing.le_maximalIdeal pr

private theorem finite_acc {ι : Type*} [Finite ι] (R : ι → Type u)
    [∀ i, CommRing (R i)] [∀ i, IsNoetherianRing (R i)] :
    WellFoundedGT (∀ i, Ideal (R i)) := by
  rw [wellFoundedGT_iff_monotone_chain_condition]
  intro a
  choose n hn using fun i ↦ WellFoundedGT.monotone_chain_condition
    (⟨fun m ↦ a m i, fun _ _ h ↦ a.monotone h i⟩ : ℕ →o Ideal (R i))
  obtain ⟨N, hN⟩ := Finite.exists_le n
  exact ⟨N, fun m h ↦ funext fun i ↦ (hn i N (hN i)).symm.trans
    (hn i m ((hN i).trans h))⟩

private theorem exceptional_principal (J : Y.IdealSheafData) (x : J.blowup) :
    ((J.comap J.blowupToBase).stalkIdeal x).IsPrincipal := by
  obtain ⟨U, hx, a, e⟩ := J.isEffectiveCartier_comap_blowupToBase.locallyPrincipal x
  rw [stalkIdeal_eq_map _ U x hx, e, Ideal.map_span, Set.image_singleton]
  infer_instance

/-- Remove one copy of the exceptional divisor from the total transform. -/
theorem residual_factor (I : Y.IdealSheafData) (y : Y)
    (bad : ¬ (I.stalkIdeal y).IsPrincipal) :
    let J := (Y.fromSpecResidueField y).ker
    let b := J.blowupToBase
    ∃ R : J.blowup.IdealSheafData, I.comap b = R * J.comap b := by
  intro J b
  exact ⟨_, eq_colon_mul _ _ J.isEffectiveCartier_comap_blowupToBase.locallyPrincipal
    (comap_mono b (point_le I y bad))⟩

variable {ι : Type*} [Finite ι] (T : ι → Scheme.{u}) (x : ∀ i, T i)
    [∀ i, IsNoetherianRing ((T i).presheaf.stalk (x i))] (p : ∀ i, T i ⟶ Y)

/-- A finite family of pointed schemes with unique lifts through singular point towers
can be cleared of nonprincipal singular closed centers. The ideal must pull back
nontrivially at each marked point. -/
theorem principal_at_test_centers (I : Y.IdealSheafData)
    (nz : ∀ i, ((I.comap (p i)).stalkIdeal (x i)) ≠ ⊥)
    (lift : ∀ {X : Scheme.{u}} (f : X ⟶ Y), SingularPointTower f →
      ∀ i, ∃! l : T i ⟶ X, l ≫ f = p i) :
    ∃ (X : Scheme.{u}) (f : X ⟶ Y), SingularPointTower f ∧
      ∀ i (l : T i ⟶ X), l ≫ f = p i → IsClosed {l (x i)} →
        ¬ IsRegularLocalRing (X.presheaf.stalk (l (x i))) →
        ((I.comap f).stalkIdeal (l (x i))).IsPrincipal := by
  let S : Set (∀ i, Ideal ((T i).presheaf.stalk (x i))) := {v |
    ∃ (X : Scheme.{u}) (f : X ⟶ Y), SingularPointTower f ∧
      ∃ (l : ∀ i, T i ⟶ X), (∀ i, l i ≫ f = p i) ∧
      ∃ R D : X.IdealSheafData, I.comap f = R * D ∧
        (∀ z, (D.stalkIdeal z).IsPrincipal) ∧
        ∀ i, v i = (R.comap (l i)).stalkIdeal (x i)}
  have : WellFoundedGT (∀ i, Ideal ((T i).presheaf.stalk (x i))) :=
    finite_acc (fun i ↦ ↥((T i).presheaf.stalk (x i)))
  have init : S.Nonempty := by
    refine ⟨_, Y, 𝟙 Y, .id, p, fun i ↦ Category.comp_id _, I, ⊤, ?_, ?_, fun i ↦ rfl⟩
    · rw [comap_id, mul_top]
    · intro z
      rw [stalkIdeal_top]
      infer_instance
  obtain ⟨v, ⟨X, f, t, l, hl, R, D, fac, pr, val⟩, max⟩ := wellFounded_gt.has_min S init
  refine ⟨X, f, t, ?_⟩
  intro i a ha
  have e := (lift f t i).unique ha (hl i)
  subst a
  intro cl sing
  let y := l i (x i)
  rw [fac, stalkIdeal_mul]
  apply principal_mul _ (pr _)
  by_contra bad
  let J := (X.fromSpecResidueField y).ker
  let b := J.blowupToBase
  have t' : SingularPointTower (b ≫ f) := .step t y cl sing
  choose m hm using fun j ↦ (lift _ t' j).exists
  have compat (j) : m j ≫ b = l j :=
    (lift f t j).unique (by rw [Category.assoc, hm]) (hl j)
  obtain ⟨A, eq⟩ := residual_factor R y bad
  let w := fun j ↦ (A.comap (m j)).stalkIdeal (x j)
  let B := fun j ↦ (J.comap (l j)).stalkIdeal (x j)
  have decomp (j) : v j = w j * B j := by
    rw [val, ← compat, comap_comp, eq, comap_mul, stalkIdeal_mul]
    unfold w B
    rw [← comap_comp, compat]
  apply max w
  · refine ⟨_, _, t', m, hm, A, J.comap b * D.comap b, ?_, ?_, fun _ ↦ rfl⟩
    · rw [comap_comp, fac, comap_mul, eq, mul_assoc]
    · intro z
      rw [stalkIdeal_mul]
      exact principal_mul (exceptional_principal J z) (principal_comap D b pr z)
  · have nonzero : w i * B i ≠ ⊥ := by
      rw [← decomp, val]
      intro zero
      apply nz i
      rw [← hl, comap_comp, fac, comap_mul, stalkIdeal_mul, zero, Ideal.bot_mul]
    have proper : B i ≠ ⊤ := by
      apply (mem_support_iff_stalkIdeal_ne_top _ _).mp
      rw [support_comap]
      change y ∈ (J.support : Set X)
      unfold J
      rw [Scheme.Hom.support_ker, Scheme.range_fromSpecResidueField]
      exact subset_closure (Set.mem_singleton y)
    exact lt_of_le_not_ge (fun j ↦ (decomp j).trans_le Ideal.mul_le_left)
      fun h ↦ (strict_factor _ _ nonzero proper).not_ge ((h i).trans_eq (decomp i))

end Surfaces.Eff
