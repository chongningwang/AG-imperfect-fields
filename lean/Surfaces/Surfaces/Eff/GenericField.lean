/-
Copyright (c) 2026 The Surfaces contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Surfaces contributors
-/
module

public import Surfaces.Eff.GenericRegular
import TauCeti.LinearAlgebra.TensorProduct.FiniteExtension
import Mathlib.RingTheory.RingHom.Flat
import Mathlib.RingTheory.TensorProduct.Quotient
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure

/-! # A regular open in a domain of finite type over an arbitrary field -/

public section

open PrimeSpectrum TauCeti.Excellence Algebra.TensorProduct
open scoped TensorProduct

namespace Surfaces.Eff

universe u

namespace FieldJ2

private theorem quotient_flat {R S : Type u} [CommRing R] [CommRing S]
    (f : R →+* S) (hf : f.Flat) (I : Ideal R) (J : Ideal S) (eq : I.map f = J)
    (le : I ≤ J.comap f) : (Ideal.quotientMap J f le).Flat := by
  subst J
  let _ := f.toAlgebra
  let e := (Algebra.TensorProduct.comm R (R ⧸ I) S).toRingEquiv.trans
    (quotIdealMapEquivTensorQuot S I).symm.toRingEquiv
  have flat := RingHom.Flat.isStableUnderBaseChange.tensorProduct (R ⧸ I)
    (show (algebraMap R S).Flat from hf)
  have eq : Ideal.quotientMap (I.map f) f le =
      e.toRingHom.comp (algebraMap (R ⧸ I) ((R ⧸ I) ⊗[R] S)) := by
    ext x
    change Ideal.Quotient.mk (I.map f) (f x) =
      (quotIdealMapEquivTensorQuot S I).symm (1 ⊗ₜ[R] Ideal.Quotient.mk I x)
    rw [quotIdealMapEquivTensorQuot_symm_tmul, Algebra.smul_def, mul_one]
    rfl
  rw [eq]
  exact flat.comp (.of_bijective e.bijective)

variable (k A K : Type u) [Field k] [CommRing A] [Algebra k A] [Field K] [Algebra k K]

private theorem finite_definition [Algebra.IsAlgebraic k K]
    (P : Ideal (A ⊗[k] K)) (fg : P.FG) :
    ∃ (L : IntermediateField k K) (_ : FiniteDimensional k L),
      let f := (lTensor (S := k) A L.val).toRingHom
      (P.comap f).map f = P := by
  obtain ⟨t, ht⟩ := fg
  let e := Algebra.TensorProduct.comm k A K
  obtain ⟨L, fin, sub⟩ := Set.exists_finiteDimensional_intermediateField_subset_range_rTensor
    _ (t.finite_toSet.image e)
  refine ⟨L, fin, ?_⟩
  intro f
  refine le_antisymm Ideal.map_comap_le ?_
  rw [← ht]
  apply Ideal.span_le.mpr
  intro x hx
  obtain ⟨y, hy⟩ := sub (Set.mem_image_of_mem e hx)
  have eq : f (Algebra.TensorProduct.comm k L A y) = x := by
    apply e.injective
    rw [← hy]
    clear hy
    induction y with
    | add a b ha hb => simp only [map_add, ha, hb]
    | tmul a b => rfl
  exact eq ▸ Ideal.mem_map_of_mem f (show Algebra.TensorProduct.comm k L A y ∈
    Ideal.comap f (Ideal.span (t : Set (A ⊗[k] K))) from
      Ideal.mem_comap.mpr (eq.symm ▸ Ideal.subset_span hx))

private theorem tensor_ft [Algebra.FiniteType k A] :
    ∃ _ : Algebra K (A ⊗[k] K), Algebra.FiniteType K (A ⊗[k] K) := by
  let e := Algebra.TensorProduct.comm k K A
  let g := e.toRingEquiv.toRingHom.comp (algebraMap K (K ⊗[k] A))
  exact ⟨g.toAlgebra, (show g.FiniteType from
    (RingHom.FiniteType.of_surjective _ e.surjective).comp
      (RingHom.finiteType_algebraMap.mpr inferInstance))⟩


private theorem descend_component {C D : Type u} [CommRing C] [CommRing D] [IsDomain A]
    [IsNoetherianRing A] (a : A →+* C) (b : C →+* D) (fin : a.Finite) (flat : b.Flat)
    (int : (b.comp a).IsIntegral) (P : Ideal D) [P.IsPrime] (bot : P.comap (b.comp a) = ⊥)
    (eq : (P.comap b).map b = P) (reg : GenericallyRegular (D ⧸ P)) :
    GenericallyRegular A := by
  let I := P.comap b
  let f := (Ideal.Quotient.mk I).comp a
  let g := Ideal.quotientMap P b (show I ≤ P.comap b from le_rfl)
  have inj : Function.Injective f := by
    rw [RingHom.injective_iff_ker_eq_bot, ← bot]
    ext x
    exact Ideal.Quotient.eq_zero_iff_mem
  have ig : g.IsIntegral := by
    apply RingHom.IsIntegral.tower_top f
    change ((Ideal.Quotient.mk P).comp (b.comp a)).IsIntegral
    exact RingHom.IsIntegral.trans _ _ int
      (show (algebraMap D (D ⧸ P)).IsIntegral from algebraMap_isIntegral_iff.mpr inferInstance)
  let _ := f.toAlgebra
  let _ := g.toAlgebra
  have : Algebra.IsIntegral (C ⧸ I) (D ⧸ P) := algebraMap_isIntegral_iff.mp ig
  have : Module.Flat (C ⧸ I) (D ⧸ P) := quotient_flat b flat I P eq le_rfl
  have : Module.Finite A (C ⧸ I) :=
    (RingHom.Finite.of_surjective _ (Ideal.Quotient.mk_surjective (I := I))).comp fin
  exact finite_descent A (C ⧸ I) inj
    (flat_descent (C ⧸ I) (D ⧸ P) Ideal.quotientMap_injective reg)

/-- After passing to an algebraic closure choose a prime over zero.
Its equations descend to a finite extension of the ground field. -/
theorem generic_regular [IsDomain A] [Algebra.FiniteType k A] : GenericallyRegular A := by
  let F := AlgebraicClosure k
  let B := A ⊗[k] F
  have := Algebra.FiniteType.isNoetherianRing k A
  have inj : Function.Injective (algebraMap A B) :=
    includeLeft_injective (S := k) (A := A) (algebraMap k F).injective
  have int : (algebraMap A B).IsIntegral := algebraMap_isIntegral_iff.mpr
    (Algebra.IsIntegral.tensorProduct k A F)
  obtain ⟨p, hp⟩ := int.comap_surjective inj ⊥
  obtain ⟨alg, ft⟩ := tensor_ft k A F
  have := Algebra.FiniteType.isNoetherianRing F B
  have reg := of_open (B ⧸ p.asIdeal)
    (IsJ2.isOpen_regularLocus_of_finiteType (R := F))
  obtain ⟨L, fin, eq⟩ := finite_definition k A F p.asIdeal p.asIdeal.fg_of_isNoetherianRing
  let f := (lTensor (S := k) A L.val).toRingHom
  let a : A →+* A ⊗[k] ↥L := (includeLeft (R := k) (S := k) (A := A) (B := ↥L)).toRingHom
  have fac : f.comp a = algebraMap A B := by
    ext x
    change x ⊗ₜ[k] L.val 1 = x ⊗ₜ[k] (1 : F)
    rw [map_one]
  refine descend_component A a f (show (algebraMap A (A ⊗[k] ↥L)).Finite from
    RingHom.finite_algebraMap.mpr inferInstance)
    (RingHom.Flat.lTensor (S := k) (f := L.val) A
      (RingHom.Flat.of_isField (Field.toIsField L) L.val.toRingHom))
    (fac.symm ▸ int) p.asIdeal ?_ eq reg
  rw [fac]
  exact congrArg PrimeSpectrum.asIdeal hp

end FieldJ2

end Surfaces.Eff
