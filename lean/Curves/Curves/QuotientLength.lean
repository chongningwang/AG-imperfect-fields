/-
Copyright (c) 2026 The Curves contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Ramification contributors
-/
module

public import Mathlib.RingTheory.RingHom.Flat
public import Curves.TraceBaseChange
public import TauCeti.RingTheory.Length
public import Mathlib.Algebra.Category.Ring.Constructions

/-! # Local length of the normalization quotient under flat base change -/

@[expose] public section
noncomputable section

open Module IsLocalRing
open scoped TensorProduct

namespace Curves.Modification

variable (A B R S : Type*) [CommRing A] [CommRing B] [CommRing R] [CommRing S]
  [Algebra A B] [Algebra A R] [Algebra B S] [Algebra R S] [Algebra A S]
  [IsScalarTower A B S] [IsScalarTower A R S] [Algebra.IsPushout A R B S]

theorem unit_range :
    LinearMap.range ((Algebra.IsPushout.equiv A R B S).toLinearMap.comp
      ((Algebra.linearMap A B).baseChange R)) = (1 : Submodule R S) := by
  rw [Submodule.one_eq_range]
  let F := (Algebra.IsPushout.equiv A R B S).toLinearMap.comp
    ((Algebra.linearMap A B).baseChange R)
  have hf (r : R) (a : A) : F (r ⊗ₜ[A] a) = algebraMap R S (r * algebraMap A R a) := by
    simp only [F, LinearMap.comp_apply, LinearMap.baseChange_tmul, AlgEquiv.toLinearMap_apply,
      Algebra.IsPushout.equiv_tmul, Algebra.linearMap_apply, map_mul,
      ← IsScalarTower.algebraMap_apply]
  apply le_antisymm
  · rintro _ ⟨x, rfl⟩
    change F x ∈ _
    induction x using TensorProduct.inductionOn with
    | tmul r a => exact ⟨_, (hf r a).symm⟩
    | add x y hx hy => rw [map_add]; exact Submodule.add_mem _ hx hy
  · rintro _ ⟨r, rfl⟩
    exact ⟨r ⊗ₜ[A] (1 : A), by
      change F _ = algebraMap R S r
      rw [hf, map_one, mul_one]⟩

def quotientBaseChange :
    R ⊗[A] (B ⧸ (1 : Submodule A B)) ≃ₗ[R] (S ⧸ (1 : Submodule R S)) := by
  rw [show (1 : Submodule A B) = _ from Submodule.one_eq_range]
  exact (Different.cokernelBaseChange A R (Algebra.linearMap A B)).trans
    (Submodule.Quotient.equiv _ _ (Algebra.IsPushout.equiv A R B S).toLinearEquiv
      (by rw [← LinearMap.range_comp]; exact unit_range A B R S))

variable [IsLocalRing A] [IsLocalRing R] [IsLocalHom (algebraMap A R)] [Module.Flat A R]

theorem quotient_length :
    Module.length R (S ⧸ (1 : Submodule R S)) =
      Module.length A (B ⧸ (1 : Submodule A B)) *
        Module.length R (R ⧸ (maximalIdeal A).map (algebraMap A R)) := by
  rw [← (quotientBaseChange A B R S).length_eq, length_baseChange A R]

theorem quotient_length_le :
    Module.length A (B ⧸ (1 : Submodule A B)) ≤ Module.length R (S ⧸ (1 : Submodule R S)) := by
  have : Nontrivial (R ⧸ (maximalIdeal A).map (algebraMap A R)) :=
    Ideal.Quotient.nontrivial_iff.mpr (ne_top_of_le_ne_top (maximalIdeal.isMaximal R).ne_top
      (map_maximalIdeal_le (algebraMap A R)))
  rw [quotient_length A B R S]
  exact le_mul_of_one_le_right' (Order.one_le_iff_pos.mpr Module.length_pos)

open CategoryTheory

theorem quotient_length_pushout {A B R S : CommRingCat} [IsLocalRing A] [IsLocalRing R]
    (f : A ⟶ B) (r : A ⟶ R) (i : B ⟶ S) (g : R ⟶ S) [IsLocalHom r.hom]
    (hf : r.hom.Flat) (sq : IsPushout f r i g) :
    let _ := f.hom.toAlgebra
    let _ := g.hom.toAlgebra
    Module.length A (B ⧸ (1 : Submodule A B)) ≤ Module.length R (S ⧸ (1 : Submodule R S)) := by
  intro _ _
  let _ := r.hom.toAlgebra
  let _ := i.hom.toAlgebra
  let _ := (r ≫ g).hom.toAlgebra
  have : IsScalarTower A R S := IsScalarTower.of_algebraMap_eq' rfl
  have : IsScalarTower A B S := IsScalarTower.of_algebraMap_eq'
    (congrArg CommRingCat.Hom.hom sq.w.symm)
  have : Module.Flat A R := hf
  have : IsLocalHom (algebraMap A R) := inferInstanceAs (IsLocalHom r.hom)
  have : Algebra.IsPushout A R B S := CommRingCat.isPushout_iff_isPushout.mp sq.flip
  exact quotient_length_le A B R S

end Curves.Modification
