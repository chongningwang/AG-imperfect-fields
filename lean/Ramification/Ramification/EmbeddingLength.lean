/-
Copyright (c) 2026 The Ramification contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Ramification contributors
-/
module

public import Ramification.EmbeddingTrace
public import Curves.Different
public import TauCeti.RingTheory.RamificationInertia.DiscreteValuationRing
public import TauCeti.RingTheory.DedekindDomain.Different.Discriminant
public import Mathlib.RingTheory.RamificationInertia.Basic

/-! # The colength of the Dedekind embedding -/

@[expose] public section
noncomputable section

open Algebra Module IsLocalRing
open scoped TensorProduct

namespace Ramification.Dedekind

section

variable (O S : Type*) [CommRing O] [IsDomain O] [IsDiscreteValuationRing O]
  [CommRing S] [IsDomain S] [IsDiscreteValuationRing S] [Algebra O S]
  [IsLocalHom (algebraMap O S)] [Module.Finite O S] [Free O S]

/-- There is only one prime over the maximal ideal, so the degree is the product
of the ramification index and the full residue degree. -/
theorem local_degree :
    (maximalIdeal S).ramificationIdx O * finrank (ResidueField O) (ResidueField S) =
      finrank O S := by
  let p := maximalIdeal O
  let q : p.primesOver S := ⟨maximalIdeal S, inferInstance, inferInstance⟩
  let _ : Unique (p.primesOver S) := ⟨⟨q⟩, fun w ↦ Subtype.ext
    (eq_maximalIdeal (Ideal.IsMaximal.of_liesOver_isMaximal w.val p))⟩
  have h := Ideal.sum_ramification_inertia_eq_finrank p S
  rw [Fintype.sum_unique] at h
  rw [← TauCeti.IsLocalRing.inertiaDeg_maximalIdeal]
  exact h

variable {O S} {R ι : Type*} [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
  [Algebra O R] [IsLocalHom (algebraMap O R)] [FaithfulSMul O R]
  [Fintype ι] [DecidableEq ι]
  (σ : ι → S →ₐ[O] R) (b : Basis ι O S)
  (hσ : ∀ x, algebraMap O R (trace O S x) = ∑ i, σ i x)

include hσ in
omit [IsDomain S] [IsDiscreteValuationRing S] [IsLocalHom (algebraMap O S)]
  [Module.Finite O S] [Free O S] in
private theorem det_order :
    2 * Ring.ord R (embeddingMatrix σ b).det =
      ((maximalIdeal R).ramificationIdx O : ℕ∞) * Ring.ord O (discr O b) := by
  rw [Ring.ord_eq_addVal, Ring.ord_eq_addVal, ← nsmul_eq_mul,
    ← TauCeti.IsDiscreteValuationRing.addVal_algebraMap, discr_eq_det_sq σ b hσ,
    IsDiscreteValuationRing.addVal_pow, nsmul_eq_mul, Nat.cast_ofNat]

variable [Algebra S R] [IsScalarTower O S R] [IsLocalHom (algebraMap S R)] [Flat S R]

include hσ in
/-- The order of the discriminant after base change is twice the colength of the
embedding. The resulting length formula does not assume a power basis. -/
theorem embedding_length_of_trace
    (hd : Ring.ord O (discr O b) = (Curves.Different.exponent O S : ℕ∞) *
      finrank (ResidueField O) (ResidueField S)) :
    Function.Injective (embedding σ) ∧
    2 * length R ((ι → R) ⧸ LinearMap.range (embedding σ).toLinearMap) =
      ↑(finrank O S * (maximalIdeal R).ramificationIdx S * Curves.Different.exponent O S) := by
  have he := det_order σ b hσ
  rw [hd] at he
  have hn : (embeddingMatrix σ b).det ≠ 0 := by
    intro hz
    rw [hz, Ring.ord_eq_addVal] at he
    simp only [IsDiscreteValuationRing.addVal_zero, ENat.mul_top (by decide : (2 : ℕ∞) ≠ 0),
      ← Nat.cast_mul] at he
    exact ENat.natCast_ne_top _ he.symm
  let c := b.baseChange R
  let d := Pi.basisFun R ι
  have hc := Curves.cokernel_comparison (embedding σ).toLinearMap
    (embeddingMatrix σ b).mulVecLin c.equivFun d.equivFun
    fun x ↦ (LinearMap.toMatrix_mulVec_repr c d (embedding σ).toLinearMap x).symm
  refine ⟨hc.1.mpr (Matrix.mulVec_injective_of_det_ne_zero hn), ?_⟩
  rw [hc.2, Matrix.length_quotient_range_mulVecLin_eq_ord_det _ hn, he,
    Ideal.ramificationIdx_tower (maximalIdeal S) (maximalIdeal R), ← local_degree O S]
  push_cast
  ring

end

variable (O F E L : Type*) [CommRing O] [Field F] [Field E] [Field L]
  [Algebra O F] [Algebra F E] [Algebra F L] [Algebra O E] [Algebra O L]
  [IsScalarTower O F E] [IsScalarTower O F L] [Algebra E L] [IsScalarTower F E L]

/-- The inclusion of the integers of the intermediate field into the splitting ring. -/
abbrev upperAlgebra : Algebra (integralClosure O E) (integralClosure O L) :=
  (integralEmbeddings O F E L (IsScalarTower.toAlgHom F E L)).toRingHom.toAlgebra

/-- The induced inclusion of rings of integers is injective and integral. -/
theorem upper_integral :
    letI := upperAlgebra O F E L
    FaithfulSMul (integralClosure O E) (integralClosure O L) ∧
      Algebra.IsIntegral (integralClosure O E) (integralClosure O L) := by
  let _ := upperAlgebra O F E L
  let S := integralClosure O E
  let R := integralClosure O L
  have : IsScalarTower O S R := .of_algebraMap_eq fun x ↦
    ((integralEmbeddings O F E L (IsScalarTower.toAlgHom F E L)).commutes x).symm
  refine ⟨(faithfulSMul_iff_algebraMap_injective S R).mpr ?_, Algebra.IsIntegral.tower_top O⟩
  intro a b h
  exact Subtype.ext ((algebraMap E L).injective (congrArg Subtype.val h))

variable [IsDiscreteValuationRing (integralClosure O L)]

/-- The factor converting normalized orders in the intermediate field to orders in
the splitting field. -/
def relativeIndex : ℕ :=
  letI := upperAlgebra O F E L
  (maximalIdeal (integralClosure O L)).ramificationIdx (integralClosure O E)

theorem relativeIndex_pos : 0 < relativeIndex O F E L := by
  let _ := upperAlgebra O F E L
  obtain ⟨_, _⟩ := upper_integral O F E L
  exact Ideal.ramificationIdx_pos (integralClosure O E) (maximalIdeal (integralClosure O L))

/-- The relative index can be recovered from the two indices over the base. -/
theorem ramificationIdx_eq_mul_relativeIndex
    [IsDiscreteValuationRing (integralClosure O E)] :
    (maximalIdeal (integralClosure O L)).ramificationIdx O =
      (maximalIdeal (integralClosure O E)).ramificationIdx O * relativeIndex O F E L := by
  let _ := upperAlgebra O F E L
  let S := integralClosure O E
  let R := integralClosure O L
  have : IsScalarTower O S R := .of_algebraMap_eq fun x ↦
    ((integralEmbeddings O F E L (IsScalarTower.toAlgHom F E L)).commutes x).symm
  obtain ⟨_, _⟩ := upper_integral O F E L
  have := Algebra.IsIntegral.isLocalHom S R
  have : IsTorsionFree S R :=
    isTorsionFree_iff_algebraMap_injective.mpr (FaithfulSMul.algebraMap_injective _ _)
  exact Ideal.ramificationIdx_tower (maximalIdeal S) (maximalIdeal R)

variable [Normal F L] [IsDomain O] [IsFractionRing O F] [IsDiscreteValuationRing O]
  [FiniteDimensional F E] [Algebra.IsSeparable F E]
  [IsDiscreteValuationRing (integralClosure O E)]

/-- The different exponent of the intermediate extension, measured in its own DVR. -/
def differentOrder : ℕ :=
  haveI := FaithfulSMul.of_field_isFractionRing O (integralClosure O E) F E
  haveI : IsTorsionFree O (integralClosure O E) :=
    isTorsionFree_iff_algebraMap_injective.mpr (FaithfulSMul.algebraMap_injective _ _)
  Curves.Different.exponent O (integralClosure O E)

/-- The Dedekind embedding is injective, and twice its colength is the degree times
the different exponent measured in the splitting field. -/
theorem embedding_length :
    let D := embedding (integralEmbeddings O F E L)
    Function.Injective D ∧
      2 * length (integralClosure O L)
        (((E →ₐ[F] L) → integralClosure O L) ⧸ LinearMap.range D.toLinearMap) =
        ↑(finrank F E * relativeIndex O F E L * differentOrder O F E) := by
  classical
  let S := integralClosure O E
  let R := integralClosure O L
  let _ := upperAlgebra O F E L
  have : IsScalarTower O S R := .of_algebraMap_eq fun x ↦
    ((integralEmbeddings O F E L (IsScalarTower.toAlgHom F E L)).commutes x).symm
  obtain ⟨_, _⟩ := upper_integral O F E L
  have := FaithfulSMul.of_field_isFractionRing O S F E
  have := FaithfulSMul.of_field_isFractionRing O R F L
  have := Algebra.IsIntegral.isLocalHom O S
  have := Algebra.IsIntegral.isLocalHom O R
  have := Algebra.IsIntegral.isLocalHom S R
  have : IsTorsionFree S R :=
    isTorsionFree_iff_algebraMap_injective.mpr (FaithfulSMul.algebraMap_injective _ _)
  have := IsIntegralClosure.isFractionRing_of_finite_extension O F E S
  have := IsIntegralClosure.finite O F E S
  have : IsTorsionFree O E := IsTorsionFree.trans F
  have := IsIntegralClosure.module_free O F E S
  have hr := IsFractionRing.finrank_eq O F S E
  let b := (finBasisOfFinrankEq O S (hr.symm.trans (card_embeddings F E L).symm)).reindex
    (Fintype.equivFin (E →ₐ[F] L)).symm
  have h := embedding_length_of_trace (integralEmbeddings O F E L) b
    (integral_trace_sum O F E L) (TauCeti.ord_discr_eq_multiplicity_mul_finrank F E b)
  rw [← hr] at h
  exact h

end Ramification.Dedekind
