/-
Copyright (c) 2026 The Curves contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Ramification contributors
-/
module

public import Curves.StalkPushout
public import Curves.ClosedPoints
public import Curves.PerfectParameter
public import Mathlib.RingTheory.TensorProduct.Quotient

/-! # Perfect parameter quotients after extending constants -/

@[expose] public section
noncomputable section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry MonoidalCategory
open AlgebraicGeometry.Scheme.Modules IsLocalRing
open scoped TensorProduct

universe u

namespace Curves.PerfectParameter

variable (k K R : Type*) [Field k] [Field K] [Algebra k K] [CommRing R] [Algebra k R]

theorem dvr [IsDomain R] [IsDiscreteValuationRing R] [FiniteDimensional k (ResidueField R)] :
    PerfectParameter k R := by
  obtain ⟨t, ht⟩ := IsDiscreteValuationRing.exists_irreducible R
  refine of_equiv ht.ne_zero ht.not_isUnit ?_ (PerfectProduct.field k (ResidueField R))
  exact Ideal.quotientEquivAlg _ _ (AlgEquiv.refl : R ≃ₐ[k] R)
    (by simpa using ht.maximalIdeal_eq.symm)

theorem tensor_quotient (J : Ideal R) [FiniteDimensional k (R ⧸ J)]
    (hp : PerfectProduct k (R ⧸ J)) :
    let I := J.map (Algebra.TensorProduct.includeRight (A := K) (R := k))
    FiniteDimensional K ((K ⊗[k] R) ⧸ I) ∧ PerfectProduct K ((K ⊗[k] R) ⧸ I) := by
  let e := Algebra.TensorProduct.tensorQuotientEquiv (R := k) K R K J
  exact ⟨Module.Finite.equiv e.toLinearEquiv, hp.tensor.congr e⟩

theorem tensor (h : PerfectParameter k R) : PerfectParameter K (K ⊗[k] R) := by
  obtain ⟨u, hu, hn, hf, hp⟩ := h
  let i : R →ₐ[k] K ⊗[k] R := Algebra.TensorProduct.includeRight
  have hi : Function.Injective i :=
    Algebra.TensorProduct.includeRight_injective (algebraMap k K).injective
  have ha := tensor_quotient k K R _ hp
  dsimp only at ha
  rw [Ideal.map_span, Set.image_singleton] at ha
  refine ⟨i u, (map_ne_zero_iff _ hi).mpr hu, ?_, ha⟩
  have : Nontrivial (R ⧸ Ideal.span {u}) :=
    Ideal.Quotient.nontrivial_iff.mpr (mt Ideal.span_singleton_eq_top.mp hn)
  have e := Algebra.TensorProduct.tensorQuotientEquiv (R := k) K R K (Ideal.span {u})
  rw [Ideal.map_span, Set.image_singleton] at e
  exact mt Ideal.span_singleton_eq_top.mpr
    (Ideal.Quotient.nontrivial_iff.mp e.injective.nontrivial)

end Curves.PerfectParameter

namespace Curves.ConstantExtension

attribute [local instance] over

variable (k K : Type u) [Field k] [Field K] [Algebra k K]
  (X : Scheme.{u}) [X.Over (Spec (.of k))]
  {p e : ℕ} [ExpChar k p] (hK : HasPowers (p ^ e) (algebraMap k K))

include hK in
theorem projection_closed (x : closedPoints (base k K X)) :
    projection k K X x.val ∈ closedPoints X := by
  have h := HasPowers.baseChange_homeomorph _ (square k K X) hK
  exact mem_closedPoints_iff.mpr (by
    simpa only [Set.image_singleton] using
      h.isClosedMap _ (mem_closedPoints_iff.mp x.property))

include hK in
theorem perfect_stalk [X.IsCurveOver k] [IsRegular X] (x : closedPoints (base k K X)) :
    PerfectParameter K ((base k K X).presheaf.stalk x.val) := by
  let y : closedPoints X := ⟨_, projection_closed k K X hK x⟩
  have := closedPoint_dvr k y
  have : FiniteDimensional k (ResidueField (X.presheaf.stalk y.val)) := finite_residueField k y
  exact (PerfectParameter.tensor k K _ (PerfectParameter.dvr k (X.presheaf.stalk y.val))).congr
    (stalkTensor k K X hK x.val)

end Curves.ConstantExtension
