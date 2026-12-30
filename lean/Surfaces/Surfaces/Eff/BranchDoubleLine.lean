/-
Copyright (c) 2026 The Surfaces contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Surfaces contributors
-/
module

public import Surfaces.Eff.RankTwoPersistence
public import Surfaces.Eff.DoubleLine
import Mathlib.Algebra.CharP.Invertible
import all Surfaces.Eff.LocalStrictTransform

/-! # Only double lines can occur on an infinite singular branch -/

public section

open IsLocalRing

namespace Surfaces.Eff

namespace DoublePoint

universe u

variable {k : Type u} [Field k] [Infinite k]

/-- K4 in a specified presentation. The bound comes from the absolute
Jacobian calculation and is only needed at the start of this tail. -/
theorem double_line_of_branch (s : ℕ → StalkClass.{u})
    (steps : ∀ j, DoublePointStep k (s (j + 1)) (s j))
    {R : Type u} [CommRing R] [IsRegularLocalRing R] {f : R}
    (dim : ringKrullDim R = 3) (parent : s 0 = Quot.mk _ (.of (Hypersurface f)))
    (two : IsUnit (2 : R))
    (bound : ∃ N : ℕ, ∀ r ∈ maximalIdeal R, ∀ n, Tail r f n → n < N) :
    DoubleLine f := by
  obtain ⟨sq, order⟩ := (steps 0).parent_order dim parent
  have three : Module.finrank (ResidueField R) (CotangentSpace R) = 3 := by
    rw [← IsRegularLocalRing.spanFinrank_maximalIdeal (R := R),
      spanFinrank_maximalIdeal_eq_finrank_cotangentSpace] at dim
    exact_mod_cast dim
  obtain ⟨v, hv⟩ := three_generators three
  have gen : Ideal.span {v 0,v 1,v 2} = maximalIdeal R := by
    rw [← hv]
    congr 1
    ext a
    simp [Fin.exists_fin_succ, eq_comm]
  exact double_line_of_no_transverse two gen sq order
    (fun _ ↦ no_transverse s steps dim parent bound)

/-- Apply K4 to the particular equation carried along the branch, without
choosing a new presentation or assuming a bound for that equation. -/
theorem branch_double_line_at (s : ℕ → StalkClass.{u})
    (steps : ∀ j, DoublePointStep k (s (j + 1)) (s j))
    (p : ℕ) [Fact p.Prime] [CharP k p] (hp : 2 < p) (n : ℕ)
    {R : Type u} [CommRing R] [IsRegularLocalRing R] [Algebra k R] [Algebra.EssFiniteType k R]
    {f : R} (dim : ringKrullDim R = 3) (parent : s n = Quot.mk _ (.of (Hypersurface f))) :
    DoubleLine f := by
  obtain ⟨A, _, _, _, _, hA, two, _⟩ := (steps n).chart
  obtain ⟨e⟩ := stalk_class_iso (R := .of (Hypersurface f)) (T := A) (parent.symm.trans hA)
  have : IsDomain (R ⧸ Ideal.span {f}) := Function.Injective.isDomain e e.injective
  have : IsIntegrallyClosed (R ⧸ Ideal.span {f}) := IsIntegrallyClosed.of_equiv e.symm
  have nz : f ≠ 0 := fun h ↦ ((steps n).parent_order dim parent).2 (h.symm ▸ zero_mem _)
  have bound := bounded_tail k p nz ((ringKrullDim_eq_of_ringEquiv e).trans two)
  have u : IsUnit (2 : k) := (CharP.isUnit_ofNat_iff (Fact.out : p.Prime)).mpr
    (fun dvd ↦ (Nat.le_of_dvd (by decide : 0 < 2) dvd).not_gt hp)
  have unit : IsUnit (2 : R) := by simpa only [map_ofNat] using u.map (algebraMap k R)
  exact double_line_of_branch (fun j ↦ s (n + j)) (fun j ↦ steps (n + j))
    dim parent unit bound

private theorem eft_localization {F R C T : Type u} [Field F] [CommRing R] [CommRing C]
    [CommRing T] [Algebra F R] [Algebra.EssFiniteType F R] [Algebra R C]
    [Algebra.FiniteType R C] [Algebra C T] (M : Submonoid C) [IsLocalization M T] :
    ∃ _ : Algebra F T, Algebra.EssFiniteType F T := by
  let _ := ((algebraMap R C).comp (algebraMap F R)).toAlgebra
  have : IsScalarTower F R C := .of_algebraMap_eq fun _ ↦ rfl
  have := Algebra.EssFiniteType.comp F R C
  let _ := ((algebraMap C T).comp (algebraMap F C)).toAlgebra
  have : IsScalarTower F C T := .of_algebraMap_eq fun _ ↦ rfl
  have : Algebra.EssFiniteType C T := .of_isLocalization _ M
  exact ⟨inferInstance, Algebra.EssFiniteType.comp F C T⟩

open QuadraticTransform in
/-- A localized ambient chart can serve as the input to K4 at the next step. -/
theorem chart_essFiniteType {F : Type u} [Field F] {R : Type u} [CommRing R]
    [IsRegularLocalRing R] [Algebra F R] [Algebra.EssFiniteType F R]
    (dim : ringKrullDim R = 3) {x : R} (hx : x ∈ maximalIdeal R)
    (param : x ∉ maximalIdeal R ^ 2) (P : PrimeSpectrum (Chart x)) :
    let T := Localization.AtPrime P.asIdeal
    ∃ _ : Algebra F T, Algebra.EssFiniteType F T := by
  classical
  intro T
  obtain ⟨y, z, gen⟩ := complete_parameters dim hx param
  obtain ⟨u, v, _, _, mono⟩ := chart_ratios gen
  have : Algebra.FiniteType R (Chart x) := ⟨⟨{u,v}, by simpa using mono⟩⟩
  exact eft_localization (R := R) (T := T) (F := F) P.asIdeal.primeCompl

/-- Every stage of a hypothetical infinite branch admits an equation
whose initial form is a unit times the square of a parameter. -/
theorem branch_double_lines (s : ℕ → StalkClass.{u})
    (steps : ∀ j, DoublePointStep k (s (j + 1)) (s j))
    (p : ℕ) [Fact p.Prime] [CharP k p] (hp : 2 < p) (n : ℕ) :
    ∃ (R : Type u) (_ : CommRing R) (_ : Algebra k R) (_ : Algebra.EssFiniteType k R)
      (_ : IsRegularLocalRing R) (f : R), ringKrullDim R = 3 ∧
      s n = Quot.mk _ (.of (Hypersurface f)) ∧ DoubleLine f ∧
      ∃ N : ℕ, ∀ r ∈ maximalIdeal R, ∀ j, Tail r f j → j < N := by
  obtain ⟨R, _, _, _, _, f, dim, _, _, _, parent, bound⟩ :=
    (steps n).bounded_quadratic_equation p
  have two : IsUnit (2 : k) := (CharP.isUnit_ofNat_iff (Fact.out : p.Prime)).mpr
    (fun dvd ↦ (Nat.le_of_dvd (by decide : 0 < 2) dvd).not_gt hp)
  have unit : IsUnit (2 : R) := by simpa only [map_ofNat] using two.map (algebraMap k R)
  refine ⟨R, inferInstance, inferInstance, inferInstance, inferInstance, f, dim, parent, ?_, bound⟩
  exact double_line_of_branch (fun j ↦ s (n + j)) (fun j ↦ steps (n + j))
    dim parent unit bound

end DoublePoint
end Surfaces.Eff
