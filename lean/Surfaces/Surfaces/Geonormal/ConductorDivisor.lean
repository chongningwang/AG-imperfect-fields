/-
Copyright (c) 2026 The Surfaces contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Surfaces contributors
-/
module

public import Surfaces.Geonormal.ConductorTower
import all Surfaces.Geonormal.ConductorTower
import TauCeti.AlgebraicGeometry.IdealSheaf.Conductor.Cokernel

/-! # Constructing the first conductor divisor from local divisibility -/

public section
noncomputable section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry Surfaces.Red Surfaces.Eff
open Scheme.IdealSheafData

namespace Surfaces.Geonormal

universe u
variable {X Y : Scheme.{u}} [IsIntegral Y]

theorem sourceConductor_generic [IsIntegral X] (r : Y ⟶ X) [IsFinite r] [IsModification r] :
    genericPoint Y ∉ (sourceConductor r).support := by
  have := IsSchemeTheoreticallyDominant.of_isDominant r
  have : Nonempty r.isoLocus := (IsModification.dense_isoLocus r).nonempty.to_subtype
  rw [sourceConductor, support_comap]
  change r (genericPoint Y) ∉ (r.conductor.support : Set X)
  rw [r.support_conductor_eq_centre, r.genericPoint_eq_of_isDominant]
  change genericPoint X ∈ r.centreᶜ
  rw [Scheme.Hom.compl_centre]
  exact Scheme.genericPoint_mem _

theorem stalkIdeal_ne_bot_of_generic (I : Y.IdealSheafData)
    (h : genericPoint Y ∉ I.support) (y : Y) : I.stalkIdeal y ≠ ⊥ := by
  obtain ⟨_, ⟨U, aff, rfl⟩, hy, -⟩ :=
    Y.isBasis_affineOpens.exists_subset_of_mem_open (Set.mem_univ y) isOpen_univ
  have : Nonempty U := ⟨⟨y, hy⟩⟩
  intro zero
  rw [I.stalkIdeal_eq_map ⟨U, aff⟩ y hy,
    Ideal.map_eq_bot_iff_of_injective (germ_injective_of_isIntegral Y y hy)] at zero
  apply h
  rw [mem_support_iff_stalkIdeal_ne_top, I.stalkIdeal_eq_map ⟨U, aff⟩ _ (Scheme.genericPoint_mem U),
    zero, Ideal.map_bot]
  exact bot_ne_top

variable [IsNormalScheme Y] [IsNoetherian Y]

/-- The local divisibility assertion needed from NT24, Corollary 5.10. -/
def ConductorDivisible (I : Y.IdealSheafData) (p : ℕ) : Prop :=
  ∀ i : CodimensionOnePoint Y, (i : Y) ∈ I.support →
    ∀ a : Y.presheaf.stalk (i : Y), a ≠ 0 → I.stalkIdeal i = Ideal.span {a} →
      ((p - 1 : ℕ) : ℤ) ∣ Y.ord (algebraMap _ Y.functionField a) (i : Y)

theorem conductorDivisor_exists (I : Y.IdealSheafData) (p : ℕ)
    (h : genericPoint Y ∉ I.support) (dvd : ConductorDivisible I p) :
    ∃ C : SchemeWeilDivisor Y, HasConductorOrders I p C := by
  classical
  have localOrder (i : CodimensionOnePoint Y) :
      ∃ n : ℤ, ((i : Y) ∉ I.support → n = 0) ∧
        ∃ a : Y.presheaf.stalk (i : Y), a ≠ 0 ∧ I.stalkIdeal i = Ideal.span {a} ∧
          Y.ord (algebraMap _ Y.functionField a) (i : Y) = ((p - 1 : ℕ) : ℤ) * n := by
    by_cases mem : (i : Y) ∈ I.support
    · have := IsNormalScheme.isDiscreteValuationRing_stalk _ i.property
      obtain ⟨a, eq⟩ := Submodule.IsPrincipal.principal (I.stalkIdeal i)
      have ne : a ≠ 0 := by
        intro zero
        apply stalkIdeal_ne_bot_of_generic I h i
        rw [eq, zero]
        exact Ideal.span_singleton_zero
      obtain ⟨n, val⟩ := dvd i mem a ne eq
      exact ⟨n, fun hm ↦ (hm mem).elim, a, ne, eq, val⟩
    · rw [mem_support_iff_stalkIdeal_ne_top, not_ne_iff] at mem
      exact ⟨0, fun _ ↦ rfl, 1, one_ne_zero, by rw [mem, Ideal.span_singleton_one],
        by rw [map_one, Scheme.ord_one, mul_zero]; rfl⟩
  choose n off ord using localOrder
  have : Nonempty I.support.compl := ⟨⟨genericPoint Y, h⟩⟩
  have fin : (Function.support n).Finite := by
    refine (CodimensionOnePoint.finite_setOfPred_notMem I.support.compl).subset ?_
    exact fun i hi out ↦ hi (off i out)
  exact ⟨Finsupp.ofSupportFinite n fin, ord⟩

end Surfaces.Geonormal
