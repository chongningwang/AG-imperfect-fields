/-
Copyright (c) 2026 The Surfaces contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Surfaces contributors
-/
module

public import Surfaces.Eff.ExceptionalSections
public import TauCeti.RingTheory.Ideal.Cotangent.Localization

/-! # Cotangent dimension at a closed point on a surface -/

public section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry Surfaces.Red
open Scheme.Modules Scheme.IdealSheafData IsLocalRing

namespace Surfaces.Eff

universe u

variable {Y : Scheme.{u}} {k : Type u} [Field k]

noncomputable abbrev embeddingDim (y : Y) :=
  Module.finrank (ResidueField (Y.presheaf.stalk y)) (CotangentSpace (Y.presheaf.stalk y))

theorem point_maximal (y : Y) (cl : IsClosed {y}) (U : Y.affineOpens) (hy : y ∈ U.val) :
    ((Y.fromSpecResidueField y).ker.ideal U).IsMaximal := by
  obtain ⟨e⟩ := point_quotient_residue y cl U hy
  exact Ideal.Quotient.maximal_of_isField _ (e.isField (Field.toIsField (Y.residueField y)))

theorem point_cotangent_dimension (y : Y) (cl : IsClosed {y}) (U : Y.affineOpens)
    (hy : y ∈ U.val) :
    let I := (Y.fromSpecResidueField y).ker.ideal U
    Module.finrank (Γ(Y, U.val) ⧸ I) I.Cotangent = embeddingDim y := by
  intro I
  have mx : I.IsMaximal := point_maximal y cl U hy
  have mem : y ∈ (Y.fromSpecResidueField y).ker.support := by
    apply (Y.fromSpecResidueField y).range_subset_ker_support
    rw [Scheme.range_fromSpecResidueField]
    exact Set.mem_singleton _
  have z := (mem_support_iff_of_mem (U := U) hy).mp mem
  have eq : I = (U.property.primeIdealOf ⟨y, hy⟩).asIdeal := by
    apply mx.eq_of_le (Ideal.IsPrime.ne_top inferInstance)
    intro x hx
    by_contra bad
    exact (Y.mem_zeroLocus_iff _ _).mp z x hx
      ((U.property.mem_basicOpen_iff_notMem_primeIdealOf ⟨y, hy⟩ x).mpr bad)
  let _ := Y.presheaf.algebra_section_stalk (⟨y, hy⟩ : U.val)
  have : IsLocalization.AtPrime (Y.presheaf.stalk y) I := by
    have pr : I.primeCompl = (U.property.primeIdealOf ⟨y, hy⟩).asIdeal.primeCompl := by
      ext r
      change r ∉ I ↔ r ∉ _
      rw [eq]
      rfl
    change IsLocalization I.primeCompl (Y.presheaf.stalk y)
    rw [pr]
    exact U.property.isLocalization_stalk ⟨y, hy⟩
  exact Ideal.finrank_cotangent_eq_finrank_cotangentSpace I (Y.presheaf.stalk y)

theorem RationalModel.embedding_bounds {base : Y ⟶ Spec (.of k)} (h : RationalModel base)
    (y : Y) (cl : IsClosed {y}) :
    2 ≤ embeddingDim y ∧ (embeddingDim y = 2 ↔ IsRegularLocalRing (Y.presheaf.stalk y)) := by
  have := h.integral
  have := h.proper
  have := isNoetherian_of_finiteType base
  have dim := (ringKrullDim_stalk_eq_topologicalKrullDim_of_isClosed base cl).trans h.dim
  have le := ringKrullDim_le_spanFinrank_maximalIdeal (Y.presheaf.stalk y)
  rw [dim, spanFinrank_maximalIdeal_eq_finrank_cotangentSpace] at le
  rw [IsRegularLocalRing.iff_finrank_cotangentSpace, dim]
  unfold embeddingDim
  constructor
  · exact_mod_cast le
  · norm_cast

end Surfaces.Eff
