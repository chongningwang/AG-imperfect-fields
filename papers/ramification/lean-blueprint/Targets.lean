import Ramification
import Curves

/-! Axiom checks for the ramification paper and the shared curve theory it uses. -/

-- Ramification.Filtration
#print axioms Ramification.DVR.filtration
#print axioms Ramification.DVR.mem_filtration_iff
#print axioms Ramification.DVR.filtration_antitone
#print axioms Ramification.DVR.filtration_zero
#print axioms Ramification.DVR.filtration_one
#print axioms Ramification.DVR.gradedDim
#print axioms Ramification.DVR.gradedDim_add
#print axioms Ramification.DVR.multiplicity
#print axioms Ramification.DVR.multiplicity_add
#print axioms Ramification.DVR.jump_iff
#print axioms Ramification.DVR.exponent
#print axioms Ramification.DVR.diagonal_ne_zero
#print axioms Ramification.DVR.valuation_diagonal
#print axioms Ramification.DVR.mem_pow_iff
#print axioms Ramification.DVR.filtration_eq_span
#print axioms Ramification.DVR.finrank_filtration
#print axioms Ramification.DVR.multiplicity_eq_count
#print axioms Ramification.DVR.filtration_finite
#print axioms Ramification.DVR.multiplicity_support_finite
#print axioms Ramification.DVR.range_baseChange
#print axioms Ramification.DVR.multiplicity_zero

-- Ramification.Definition
#print axioms Ramification.DVR.hilbertPolynomial
#print axioms Ramification.DVR.hilbertPolynomial_coeff
#print axioms Ramification.DVR.hilbertPolynomial_smith
#print axioms Ramification.DVR.hilbertPolynomial_one
#print axioms Ramification.DVR.hilbertPolynomial_one_fibre
#print axioms Ramification.DVR.weightedRank
#print axioms Ramification.DVR.loss
#print axioms Ramification.DVR.scaledLoss
#print axioms Ramification.DVR.weightedRank_smith
#print axioms Ramification.DVR.weightedRank_zero
#print axioms Ramification.DVR.weightedRank_generic
#print axioms Ramification.DVR.weightedRank_pos
#print axioms Ramification.DVR.loss_eq_log_sub
#print axioms Ramification.DVR.loss_smith
#print axioms Ramification.DVR.weightedRank_analytic
#print axioms Ramification.DVR.loss_analytic
#print axioms Ramification.DVR.weightedRank_tendsto

-- Ramification.BaseChange
#print axioms Ramification.DVR.smithBaseChange
#print axioms Ramification.DVR.order_baseChange
#print axioms Ramification.DVR.weightedRank_baseChange
#print axioms Ramification.DVR.scaledLoss_baseChange

-- Ramification.Loss
#print axioms Ramification.weightedRank
#print axioms Ramification.loss
#print axioms Ramification.weightedRank_zero
#print axioms Ramification.weightedRank_pos
#print axioms Ramification.weightedRank_pairwiseSum
#print axioms Ramification.loss_pairwiseSum

open Module Polynomial Ramification.DVR

namespace RamificationPlan

/-- The rectangular map x ↦ (πⁿx, 0) contributes just one jump, including when n = 0. -/
theorem rectangular {R : Type*} [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
    {π : R} (hπ : Irreducible π) (n : ℕ) :
    hilbertPolynomial (LinearMap.range
      (LinearMap.toSpanSingleton R _ (π ^ n • Pi.basisFun R (Fin 2) 0))) = X ^ n := by
  let b := Pi.basisFun R (Fin 2)
  let φ := LinearMap.toSpanSingleton R _ (π ^ n • b 0)
  have hinj : Function.Injective φ := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro x hx
    change x • (π ^ n • b 0) = 0 at hx
    simpa only [smul_eq_zero, pow_ne_zero n hπ.ne_zero, b.ne_zero, or_false] using hx
  let s : Basis.SmithNormalForm (LinearMap.range φ) (Fin 2) 1 :=
    { bM := b
      bN := (Basis.singleton (Fin 1) R).map (LinearEquiv.ofInjective φ hinj)
      f := Fin.castLEEmb (by decide)
      a := fun _ ↦ π ^ n
      snf := by
        intro i
        rw [Basis.map_apply, Basis.singleton_apply, LinearEquiv.ofInjective_apply]
        rw [Subsingleton.elim i 0]
        exact one_smul R (π ^ n • b 0) }
  change hilbertPolynomial (LinearMap.range φ) = X ^ n
  rw [hilbertPolynomial_smith s, Fin.sum_univ_one]
  change X ^ (IsDiscreteValuationRing.addVal R (π ^ n)).toNat = (X : ℕ[X]) ^ n
  simp [hπ.addVal_pow]

#print axioms rectangular

end RamificationPlan

-- Ramification.Composition
#print axioms Ramification.DVR.below
#print axioms Ramification.DVR.below_eq_count
#print axioms Ramification.DVR.below_le
#print axioms Ramification.DVR.below_comp
#print axioms Ramification.DVR.weightedRank_comp

-- Ramification.Rules
#print axioms Ramification.DVR.weightedRank_scalar
#print axioms Ramification.DVR.smithProd
#print axioms Ramification.DVR.hilbertPolynomial_prod
#print axioms Ramification.DVR.weightedRank_prodMap

-- Ramification.Uniqueness
#print axioms Ramification.DVR.RankRule
#print axioms Ramification.DVR.canonicalRule
#print axioms Ramification.DVR.RankRule.unique_pos
#print axioms Ramification.DVR.RankRule.unique
#print axioms Ramification.DVR.RankRule.unique_loss

-- Ramification.Vanishing
#print axioms Ramification.DVR.exponent_eq_zero_of_free_quotient
#print axioms Ramification.DVR.loss_eq_zero_of_free_coker

-- Curves.Generic
#print axioms Curves.stalkMap
#print axioms Curves.finite_free_stalk
#print axioms Curves.finite_nonfree_coker

-- Curves.ClosedPoints
#print axioms Curves.finite_residueField
#print axioms Curves.closedPoint_dvr
-- Ramification.Global
#print axioms Ramification.Curve.localLoss
#print axioms Ramification.Curve.localLoss_smith
#print axioms Ramification.Curve.finite_support_localLoss
#print axioms Ramification.Curve.globalLoss
#print axioms Ramification.Curve.globalLoss_eq_sum

-- Ramification.Derivatives
#print axioms Ramification.mean
#print axioms Ramification.variance
#print axioms Ramification.hasDerivAt_loss_zero
#print axioms Ramification.hasDerivAt_deriv_loss_zero
#print axioms Ramification.DVR.hasDerivAt_loss_zero
#print axioms Ramification.DVR.hasDerivAt_scaledLoss_zero
#print axioms Ramification.DVR.hasDerivAt_deriv_loss_zero
#print axioms Ramification.DVR.neg_second_deriv_loss

-- Ramification.Torsion
#print axioms Ramification.DVR.torsionEquiv
#print axioms Ramification.DVR.length_torsion
#print axioms Ramification.DVR.annihilator_torsion

-- Ramification.RankDrop
#print axioms Ramification.DVR.rankDrop
#print axioms Ramification.DVR.rankDrop_eq_count
#print axioms Ramification.DVR.specialRank_add_rankDrop
#print axioms Ramification.DVR.length_torsion_ne_top
#print axioms Ramification.DVR.rankDrop_le_length
#print axioms Ramification.DVR.rankDrop_eq_length_iff
#print axioms Ramification.DVR.rankDrop_eq_length_iff_annihilated
#print axioms Ramification.DVR.length_eq_rank_mul_mean
#print axioms Ramification.DVR.length_eq_rank_mul_deriv
#print axioms Ramification.DVR.rank_sub_special_le_rank_mul_deriv

-- Ramification.Tensor
#print axioms Ramification.DVR.tensorRange
#print axioms Ramification.DVR.smithTensor
#print axioms Ramification.DVR.exponent_tensor
#print axioms Ramification.DVR.weightedRank_tensor
#print axioms Ramification.DVR.loss_tensor

namespace RamificationPlan

/-- A repeated jump contributes twice to both derivatives. -/
theorem repeated_jump :
    HasDerivAt (Ramification.loss ![0, 1, 1]) (2 / 3) 0 ∧
    HasDerivAt (deriv (Ramification.loss ![0, 1, 1])) (-(2 / 9)) 0 := by
  constructor
  · apply (Ramification.hasDerivAt_loss_zero ![0, 1, 1]).congr_deriv
    norm_num [Ramification.mean, Fin.sum_univ_succ]
  · apply (Ramification.hasDerivAt_deriv_loss_zero ![0, 1, 1]).congr_deriv
    norm_num [Ramification.variance, Ramification.mean, Fin.sum_univ_succ]

#print axioms repeated_jump

end RamificationPlan

-- Ramification.Diagonal
#print axioms Ramification.DVR.Diagonal
#print axioms Ramification.DVR.Diagonal.smith
#print axioms Ramification.DVR.Diagonal.exponent_smith
#print axioms Ramification.DVR.Diagonal.inclusion_smith
#print axioms Ramification.DVR.Diagonal.exists_sorted
#print axioms Ramification.DVR.Diagonal.ofMap
#print axioms Ramification.DVR.Diagonal.smul_le_iff
#print axioms Ramification.DVR.Diagonal.length
#print axioms Ramification.DVR.Diagonal.compare

-- Ramification.Conductor
#print axioms Ramification.DVR.conductor
#print axioms Ramification.DVR.powerLattice
#print axioms Ramification.DVR.mem_powerLattice
#print axioms Ramification.DVR.Generator
#print axioms Ramification.DVR.IsConductorExponent
#print axioms Ramification.DVR.power_le_conductor
#print axioms Ramification.DVR.Diagonal.conductorExponent
#print axioms Ramification.DVR.Generator.restrict
#print axioms Ramification.DVR.Generator.eval_restrict
#print axioms Ramification.DVR.Generator.restrict_injective
#print axioms Ramification.DVR.Generator.range_restrict
#print axioms Ramification.DVR.Generator.conductorDiagonal

-- Ramification.ConductorLength
#print axioms Ramification.DVR.defect
#print axioms Ramification.DVR.defect_zero_iff
#print axioms Ramification.DVR.length_power
#print axioms Ramification.DVR.Diagonal.max_eq
#print axioms Ramification.DVR.Diagonal.le_exponent
#print axioms Ramification.DVR.Diagonal.reflected
#print axioms Ramification.DVR.length_defect
#print axioms Ramification.DVR.pair_le

-- Ramification.Pairs
#print axioms Ramification.DVR.defect_length_nat
#print axioms Ramification.DVR.pairs_of_eq
#print axioms Ramification.DVR.pair_lower
#print axioms Ramification.DVR.one_step

-- Ramification.Odd
#print axioms Ramification.HigherOddVanish
#print axioms Ramification.higherOdd_of_linear
#print axioms Ramification.linear_of_higherOdd

-- Ramification.Centered
#print axioms Ramification.centered
#print axioms Ramification.centered_deriv
#print axioms Ramification.centered_even
#print axioms Ramification.centered_real
#print axioms Ramification.functional_of_even
#print axioms Ramification.max_le_slope

-- Ramification.Duality
#print axioms Ramification.DVR.IsGorenstein
#print axioms Ramification.DVR.gorenstein_iff_generator
#print axioms Ramification.DVR.Diagonal.loss_eq
#print axioms Ramification.DVR.twice_centered_deriv
#print axioms Ramification.DVR.eq_of_higherOdd
#print axioms Ramification.DVR.conductor_tfae
#print axioms Ramification.DVR.conductor_duality

namespace RamificationPlan

/-- The identity inclusion has conductor exponent zero, including in the odd-derivative criterion. -/
theorem trivial_conductor (R : Type*) [CommRing R] [IsDomain R] [IsDiscreteValuationRing R] :
    Ramification.HigherOddVanish
      (loss (⊤ : Subalgebra R R).toSubmodule.subtype) := by
  let A : Subalgebra R R := ⊤
  let e : A ≃ₐ[R] R := Subalgebra.topEquiv
  have hg : IsGorenstein A := by
    refine ⟨e.toLinearMap, fun f ↦ ⟨e.symm (f 1), fun y ↦ ?_, fun x hx ↦ ?_⟩⟩
    · change f y = e (e.symm (f 1) * y)
      rw [map_mul, e.apply_symm_apply, mul_comm]
      have hy : e y • (1 : A) = y := by
        apply e.injective
        rw [map_smul, map_one, smul_eq_mul, mul_one]
      simpa only [hy, smul_eq_mul] using f.map_smul (e y) (1 : A)
    · apply e.injective
      have h1 : f 1 = e (x * 1) := hx 1
      rw [mul_one] at h1
      rw [e.apply_symm_apply, h1]
  obtain ⟨π, hπ⟩ := IsDiscreteValuationRing.exists_irreducible R
  obtain ⟨a, m, _, _, hm, _, _, ht, _⟩ :=
    conductor_duality e.toLinearEquiv.finrank_eq (by simp) hg hπ
  have hz : m = 0 := Nat.eq_zero_of_le_zero (hm.2 (show 0 ∈ _ from fun _ ↦ trivial))
  subst m
  apply (ht.out 1 5).mp
  apply le_antisymm _ (power_le_conductor hm)
  intro x _
  exact (mem_powerLattice x).mpr ⟨x, by simp⟩

#print axioms trivial_conductor

end RamificationPlan

-- Ramification.Digits
#print axioms Ramification.Dedekind.matchCount
#print axioms Ramification.Dedekind.matchCount_le
#print axioms Ramification.Dedekind.matchCount_self
#print axioms Ramification.Dedekind.jump
#print axioms Ramification.Dedekind.jump_mono
#print axioms Ramification.Dedekind.factorization
#print axioms Ramification.Dedekind.root_of_blocks

-- Ramification.Levels
#print axioms Ramification.Dedekind.TransitiveLevels
#print axioms Ramification.Dedekind.number_levels

-- Ramification.Residues
#print axioms Ramification.Dedekind.reduction
#print axioms Ramification.Dedekind.count
#print axioms Ramification.Dedekind.reduction_eq
#print axioms Ramification.Dedekind.count_pos
#print axioms Ramification.Dedekind.count_zero
#print axioms Ramification.Dedekind.separates
#print axioms Ramification.Dedekind.Ordering
#print axioms Ramification.Dedekind.exists_ordering
#print axioms Ramification.Dedekind.Ordering.stable

-- Ramification.Newton
#print axioms Ramification.Dedekind.Ordering.point
#print axioms Ramification.Dedekind.Ordering.column
#print axioms Ramification.Dedekind.Ordering.pivot
#print axioms Ramification.Dedekind.Ordering.column_zero
#print axioms Ramification.Dedekind.Ordering.column_order
#print axioms Ramification.Dedekind.Ordering.pivot_order
#print axioms Ramification.Dedekind.Ordering.pivot_dvd

-- Ramification.Interpolation
#print axioms Ramification.Dedekind.Ordering.span_columns
#print axioms Ramification.Dedekind.Ordering.diagonal

-- Ramification.Embedding
#print axioms Ramification.Dedekind.embedding
#print axioms Ramification.Dedekind.embedding_tmul
#print axioms Ramification.Dedekind.range_embedding
#print axioms Ramification.Dedekind.transitive_of_orbit

-- Ramification.Breaks
#print axioms Ramification.Dedekind.smithOrder
#print axioms Ramification.Dedekind.Breaks
#print axioms Ramification.Dedekind.Ordering.smithOrder_eq
#print axioms Ramification.Dedekind.Ordering.exists_breaks
#print axioms Ramification.Dedekind.Ordering.dvd_of_le
#print axioms Ramification.Dedekind.Breaks.level
#print axioms Ramification.Dedekind.Breaks.pos
#print axioms Ramification.Dedekind.Breaks.first
#print axioms Ramification.Dedekind.Breaks.dvd
#print axioms Ramification.Dedekind.Breaks.last
#print axioms Ramification.Dedekind.Breaks.radix_pos
#print axioms Ramification.Dedekind.Breaks.product

-- Ramification.Formula
#print axioms Ramification.Dedekind.Formula
#print axioms Ramification.Dedekind.Formula.orders
#print axioms Ramification.Dedekind.Formula.rank
#print axioms Ramification.Dedekind.Ordering.formula
#print axioms Ramification.Dedekind.embedding_formula
#print axioms Ramification.Dedekind.Formula.injective

-- Ramification.Complete
#print axioms Ramification.Dedekind.complete_finite
#print axioms Ramification.Dedekind.finite_local
#print axioms Ramification.Dedekind.integralClosure_dvr

-- Ramification.Galois
#print axioms Ramification.Dedekind.integralEmbeddings
#print axioms Ramification.Dedekind.orbit
#print axioms Ramification.Dedekind.integralEmbeddings_injective
#print axioms Ramification.Dedekind.card_embeddings
#print axioms Ramification.Dedekind.rank_factorization
#print axioms Ramification.Dedekind.embedding_injective
#print axioms Ramification.Dedekind.rank_factorization_complete

namespace RamificationPlan

open Ramification.Dedekind Finset

/-- Repeating the modulus 2 changes the orders to 0, 0, 2, 2.
The two initial zero orders contribute a constant factor of two. -/
theorem repeated_level :
    (∑ j ∈ range 4, (X : ℕ[X]) ^ jump (fun r ↦ if r < 3 then 2 else 4) 3 j) =
      2 * (1 + X ^ 2) := by
  norm_num [jump, sum_range_succ]
  ring

#print axioms repeated_level

end RamificationPlan

-- Curves.FiniteSupport
#print axioms Curves.exists_section_of_finite_support
#print axioms Curves.flasque_of_finite_support
#print axioms Curves.closed_of_finite_support
#print axioms Curves.finite_globalSections_of_finite_support
#print axioms Curves.stalkModule
#print axioms Curves.globalSectionsEquivStalks
#print axioms Curves.finrank_stalk
#print axioms Curves.finite_stalk_of_finite_support
#print axioms Curves.length_stalk_ne_top
#print axioms Curves.subsingleton_cohomology_succ_of_finite_support
#print axioms Curves.eulerCharBelow_succ_of_finite_support
#print axioms Curves.eulerCharBelow_of_finite_support
#print axioms Curves.eulerCharBelow_eq_finsum_length
#print axioms Curves.eulerCharBelow_sub_eq_cokernel_length

namespace RamificationPlan

open AlgebraicGeometry
universe u

/-- A single support point contributes its full residue degree and stalk length. -/
theorem one_point (k : Type u) [Field k] {X : Scheme.{u}} [X.Over (Spec (.of k))]
    [X.IsCurveOver k] (T : X.Modules) [T.IsQuasicoherent] [T.IsFiniteType] (P : X)
    (h : {x : X | Nontrivial (T.presheaf.stalk x)} = {P}) :
    Scheme.Modules.eulerCharBelow k X T 2 = (Module.finrank k (X.residueField P) : ℤ) *
      (Module.length (X.presheaf.stalk P) (T.presheaf.stalk P)).toNat := by
  classical
  have hf : {x : X | Nontrivial (T.presheaf.stalk x)}.Finite := h.symm ▸ Set.finite_singleton P
  have hp : hf.toFinset = {P} := by
    ext x
    rw [Set.Finite.mem_toFinset, h, Finset.mem_singleton, Set.mem_singleton_iff]
  rw [Curves.eulerCharBelow_of_finite_support T k hf, hp, Finset.sum_singleton]

#print axioms one_point

end RamificationPlan

-- Curves.BundleRank
#print axioms Curves.rank_dual
#print axioms Curves.finrank_stalk_eq_rank
#print axioms Curves.rank_eq_finrank_sections

-- Curves.GenericCokernel
#print axioms Curves.stalkMap_germ
#print axioms Curves.stalkMap_injective
#print axioms Curves.stalkMap_surjective_of_epi
#print axioms Curves.cokernel_stalk_zero
#print axioms Curves.generic_bijective

-- Curves.Trace
#print axioms Curves.Cover.functions
#print axioms Curves.Cover.Separable
#print axioms Curves.Cover.fieldTrace
#print axioms Curves.Cover.finiteExtension
#print axioms Curves.Cover.exists_trace
#print axioms Curves.Cover.trace
#print axioms Curves.Cover.trace_app

-- Curves.Pairing
#print axioms Curves.Cover.pairing
#print axioms Curves.Cover.pairing_app
#print axioms Curves.Cover.pairing_injective
#print axioms Curves.Cover.pairing_mono

-- Curves.TraceFormula
#print axioms Curves.eulerCharBelow_pushforward_of_isAffineHom
#print axioms Curves.Cover.bundle
#print axioms Curves.Cover.bundle_rank
#print axioms Curves.Cover.pairing_generic_bijective
#print axioms Curves.Cover.pairing_generic_cokernel
#print axioms Curves.Cover.valuation_stalk
#print axioms Curves.Cover.normal
#print axioms Curves.Cover.flat
#print axioms Curves.Cover.pairing_finite_support
#print axioms Curves.Cover.trace_length
#print axioms Curves.Cover.trace_length_over

-- Curves.TraceDual
#print axioms Curves.Different.codifferent
#print axioms Curves.Different.integralPart
#print axioms Curves.Different.quotient
#print axioms Curves.Different.toDual
#print axioms Curves.Different.toDual_apply
#print axioms Curves.Different.toDual_bijective
#print axioms Curves.Different.dualEquiv
#print axioms Curves.Different.map_integralPart
#print axioms Curves.Different.traceCokernelEquiv

-- Curves.Different
#print axioms Curves.Different.exponent
#print axioms Curves.Different.finite_extension
#print axioms Curves.Different.different_eq_pow
#print axioms Curves.Different.quotientEquiv
#print axioms Curves.Different.quotient_length
#print axioms Curves.Different.quotient_length_base
#print axioms Curves.Different.traceCokernel_length

-- Curves.TraceProduct
#print axioms Curves.Different.traceCokernel
#print axioms Curves.Different.traceCokernelCongr
#print axioms Curves.Different.trace_single
#print axioms Curves.Different.map_trace_range
#print axioms Curves.Different.traceCokernelPi
#print axioms Curves.Different.traceCokernel_length_sum
#print axioms Curves.Different.traceCokernelPiEquiv
#print axioms Curves.Different.traceCokernelPi_length
#print axioms Curves.Different.weighted_traceCokernelPi_length

-- Curves.TraceBaseChange
#print axioms Curves.Different.cokernelBaseChange
#print axioms Curves.Different.traceForm_baseChange
#print axioms Curves.Different.traceCokernelBaseChange
#print axioms Curves.Different.traceCokernel_length_baseChange
#print axioms Curves.Different.traceCokernel_length_completion
#print axioms Curves.Different.traceCokernelCompletion
#print axioms Curves.Different.traceCokernel_length_of_split

-- Curves.SemilocalTrace
#print axioms Curves.Different.semilocal_traceCokernel_length

-- Curves.LocalLattice
#print axioms Curves.exists_localLatticeMap
#print axioms Curves.exists_localLatticeEquiv

-- Curves.DualStalk
#print axioms Curves.exists_stalkDual

-- Curves.CokernelStalk
#print axioms Curves.ker_stalkMap_cokernel
#print axioms Curves.cokernelStalkEquiv

-- Curves.StalkTrace
#print axioms Curves.Cover.localAction
#print axioms Curves.Cover.exists_functionsStalkEquiv
#print axioms Curves.Cover.pairing_stalk
#print axioms Curves.Cover.nonempty_traceCokernelEquiv

-- Curves.DifferentFormula
#print axioms Curves.Different.branchSum
#print axioms Curves.Different.length_eq_branchSum
#print axioms Curves.Cover.differentAt
#print axioms Curves.Cover.trace_stalk_length
#print axioms Curves.Cover.differentAt_finite_support
#print axioms Curves.Cover.euler_sub_eq_different
#print axioms Curves.Cover.euler_le_dual

-- Curves.BranchLocalization
#print axioms Curves.inertiaDeg_localization
#print axioms Curves.exists_branchLocalization
#print axioms Curves.tower_of_localization
#print axioms Curves.localPrimesEquiv

-- Curves.CoverBranches
#print axioms Curves.Cover.onClosed
#print axioms Curves.Cover.closedFiberEquiv
#print axioms Curves.Cover.finite_closedFiber
#print axioms Curves.Cover.exists_branchEquiv
#print axioms Curves.Cover.branch_eq_of_localization

-- Curves.SourceDifferent
#print axioms Curves.Different.branchExponent
#print axioms Curves.Different.completed_exponent
#print axioms Curves.Different.branchSum_eq
#print axioms Curves.Cover.differentExponent
#print axioms Curves.Cover.differentExponent_eq_of_localization
#print axioms Curves.Cover.differentAt_eq_fiber
#print axioms Curves.Cover.differentExponent_finite_support
#print axioms Curves.Cover.euler_sub_eq_source_different

-- Curves.DualLength and Curves.DualStalk
#print axioms Curves.cokernel_comparison
#print axioms Curves.dual_injective_length
#print axioms Curves.dualMorphism
#print axioms Curves.exists_dualMorphism_stalk

-- Curves.DualEuler
#print axioms Curves.app_injective_of_mono
#print axioms Curves.mono_of_stalkMap_injective
#print axioms Curves.dualMorphism_stalk_length
#print axioms Curves.euler_add_dual_of_mono

-- Curves.Subbundle and Curves.GraphBundle
#print axioms Curves.dedekind_of_affine
#print axioms Curves.locallyFree_of_mono
#print axioms Curves.mono_of_iso_on_open
#print axioms Curves.common_bundle

-- Curves.RiemannRoch and Curves.RiemannHurwitz
#print axioms Curves.euler_add_dual
#print axioms Curves.Cover.riemannHurwitz
#print axioms Curves.Cover.euler_le_degree_mul

-- Ramification.EmbeddingTrace
#print axioms Ramification.Dedekind.trace_sum
#print axioms Ramification.Dedekind.integral_trace_sum
#print axioms Ramification.Dedekind.embeddingMatrix
#print axioms Ramification.Dedekind.embeddingMatrix_apply
#print axioms Ramification.Dedekind.trace_gram
#print axioms Ramification.Dedekind.discr_eq_det_sq

-- Ramification.EmbeddingLength
#print axioms Ramification.Dedekind.local_degree
#print axioms Ramification.Dedekind.embedding_length_of_trace
#print axioms Ramification.Dedekind.upperAlgebra
#print axioms Ramification.Dedekind.upper_integral
#print axioms Ramification.Dedekind.relativeIndex
#print axioms Ramification.Dedekind.relativeIndex_pos
#print axioms Ramification.Dedekind.ramificationIdx_eq_mul_relativeIndex
#print axioms Ramification.Dedekind.differentOrder
#print axioms Ramification.Dedekind.embedding_length

-- Ramification.EmbeddingSlope
#print axioms Ramification.DVR.hasDerivAt_loss_of_twice_length
#print axioms Ramification.Dedekind.hasDerivAt_embedding_loss
#print axioms Ramification.Dedekind.hasDerivAt_normalized_loss
#print axioms Ramification.Dedekind.normalized_loss_eq_zero_iff
#print axioms Ramification.Dedekind.differentOrder_eq
#print axioms Ramification.Dedekind.embedding_slope_complete

-- Ramification.BranchLoss
#print axioms Ramification.Dedekind.separableLoss
#print axioms Ramification.Dedekind.separableLoss_spec
#print axioms Ramification.Dedekind.branchLoss
#print axioms Ramification.Dedekind.branchLoss_spec

-- Ramification.EmbeddingBaseChange
#print axioms Ramification.DVR.hilbertPolynomial_map_equiv
#print axioms Ramification.Dedekind.scaledLoss_embedding_baseChange

-- Ramification.Intrinsic
#print axioms Ramification.DVR.scaledLoss_tensor_id
#print axioms Ramification.Dedekind.relativeIndex_tower
#print axioms Ramification.Dedekind.normalized_loss_extension
#print axioms Ramification.Dedekind.separableLoss_eq
#print axioms Ramification.Dedekind.separableLoss_eq_tensor_id

-- Ramification.Separable
#print axioms Ramification.Curve.separableLocalLoss
#print axioms Ramification.Curve.separableLocalLoss_eq_of_localization
#print axioms Ramification.Curve.separableLocalLoss_spec
#print axioms Ramification.Curve.support_separableLocalLoss
#print axioms Ramification.Curve.finite_support_separableLocalLoss
#print axioms Ramification.Curve.separableLoss
#print axioms Ramification.Curve.separableLoss_eq_sum
#print axioms Ramification.Curve.hasDerivAt_separableLoss_different
#print axioms Ramification.Curve.hasDerivAt_separableLoss
#print axioms Ramification.Curve.riemannHurwitz_separable

-- Ramification.Torsion (truncated lengths)
#print axioms Ramification.DVR.length_truncation
#print axioms Ramification.DVR.sum_min_succ

-- Ramification.Parameter
#print axioms Ramification.Normalization.exists_parameter
#print axioms Ramification.Normalization.exists_conductor
#print axioms Ramification.Normalization.parameter_mem

-- Ramification.ParameterRank
#print axioms Ramification.Normalization.residue_degree_one
#print axioms Ramification.Normalization.dimension
#print axioms Ramification.Normalization.map_parameter_ideal
#print axioms Ramification.Normalization.parameter_torsionFree
#print axioms Ramification.Normalization.parameter_finite
#print axioms Ramification.Normalization.parameter_rank

-- Ramification.Normalization
#print axioms Ramification.Normalization.Parameter
#print axioms Ramification.Normalization.truncated
#print axioms Ramification.Normalization.tail
#print axioms Ramification.Normalization.Parameter.ofUniformizer
#print axioms Ramification.Normalization.Parameter.algebra
#print axioms Ramification.Normalization.Parameter.tower
#print axioms Ramification.Normalization.Parameter.lattice
#print axioms Ramification.Normalization.Parameter.torsion
#print axioms Ramification.Normalization.Parameter.truncated_eq
#print axioms Ramification.Normalization.Parameter.finite
#print axioms Ramification.Normalization.Parameter.free_rank
#print axioms Ramification.Normalization.Parameter.tail_eq
#print axioms Ramification.Normalization.Parameter.multiplicity_eq

-- Ramification.NormalizationLoss
#print axioms Ramification.Normalization.Parameter.polynomial
#print axioms Ramification.Normalization.Parameter.polynomial_eq
#print axioms Ramification.Normalization.Parameter.loss
#print axioms Ramification.Normalization.Parameter.loss_eq
#print axioms Ramification.Normalization.Parameter.hasDerivAt_loss
#print axioms Ramification.Normalization.Parameter.weighted_slope
#print axioms Ramification.Normalization.Parameter.loss_eq_zero_iff
#print axioms Ramification.Normalization.loss
#print axioms Ramification.Normalization.loss_eq
#print axioms Ramification.Normalization.hasDerivAt_loss
#print axioms Ramification.Normalization.weighted_slope
#print axioms Ramification.Normalization.loss_eq_zero_iff

-- Ramification.NormalizationBaseChange
#print axioms Ramification.Normalization.Parameter.extension
#print axioms Ramification.Normalization.Parameter.baseChange
#print axioms Ramification.Normalization.Parameter.baseChange_injective
#print axioms Ramification.Normalization.Parameter.loss_baseChange
#print axioms Ramification.Normalization.Parameter.loss_tensor

-- Curves.Modification
#print axioms Curves.Modification.quotient
#print axioms Curves.Modification.nontrivial_iff
#print axioms Curves.Modification.finite_support
#print axioms Curves.Modification.delta
#print axioms Curves.Modification.finite_stalk
#print axioms Curves.Modification.delta_eq_zero_iff
#print axioms Curves.Modification.delta_finite_support
#print axioms Curves.Modification.euler_sub_eq_sum_delta

-- Curves.SingletonStalk
#print axioms Curves.Modification.directImage
#print axioms Curves.Modification.germMap
#print axioms Curves.Modification.germMap_germ
#print axioms Curves.Modification.exists_preimage_le
#print axioms Curves.Modification.germMap_bijective
#print axioms Curves.Modification.quotientStalkEquiv

-- Curves.LocalDelta
#print axioms Curves.Modification.stalkTower
#print axioms Curves.Modification.localDelta
#print axioms Curves.Modification.localEquiv
#print axioms Curves.Modification.delta_eq_localDelta
#print axioms Curves.Modification.finite_localQuotient
#print axioms Curves.Modification.finite_stalkMap
#print axioms Curves.Modification.closedEquiv
#print axioms Curves.Modification.localDelta_finite_support
#print axioms Curves.Modification.euler_sub_eq_sum_localDelta

-- Curves.CompletedQuotient
#print axioms Curves.Modification.completedMap
#print axioms Curves.Modification.completionEquiv
#print axioms Curves.Modification.completionEquiv_map
#print axioms Curves.Modification.completedMap_injective
#print axioms Curves.Modification.complete_finite_length
#print axioms Curves.Modification.quotientCompletionEquiv
#print axioms Curves.Modification.completedImage
#print axioms Curves.Modification.completedColengthEquiv

-- Curves.CompletedDelta
#print axioms Curves.Modification.residueEquiv
#print axioms Curves.Modification.completedStalk
#print axioms Curves.Modification.completedBase
#print axioms Curves.Modification.of_mem_completedBase
#print axioms Curves.Modification.completedDelta
#print axioms Curves.Modification.completed_spec
#print axioms Curves.Modification.completedDelta_finite_support
#print axioms Curves.Modification.euler_sub_eq_sum_completedDelta

-- Ramification.ModificationLoss
#print axioms Ramification.Normalization.pow_mem_of_dense
#print axioms Ramification.Curve.StalkPowers
#print axioms Ramification.Curve.completed_powers
#print axioms Ramification.Curve.normalizationLocalLoss
#print axioms Ramification.Curve.normalizationLocalLoss_spec
#print axioms Ramification.Curve.finite_support_normalizationLocalLoss
#print axioms Ramification.Curve.normalizationLoss
#print axioms Ramification.Curve.normalizationLoss_eq_sum
#print axioms Ramification.Curve.hasDerivAt_normalizationLoss
#print axioms Ramification.Curve.euler_sub_eq_sum_normalization_slope
#print axioms Ramification.Curve.normalization_slope_nonneg

-- Curves.PowerDescent
#print axioms Curves.HasPowers
#print axioms Curves.HasPowers.comap_injective
#print axioms Curves.HasPowers.fraction
#print axioms Curves.HasPowers.descend_integral
#print axioms Curves.HasPowers.integral
#print axioms Curves.HasPowers.normalization
#print axioms Curves.HasPowers.overring
#print axioms Curves.HasPowers.root_map
#print axioms Curves.HasPowers.pushout

-- Curves.PowerCharts
#print axioms Curves.HasPowers.stalk
#print axioms Curves.HasPowers.chart
#print axioms Curves.HasPowers.eq_of_app
#print axioms Curves.HasPowers.modification_app
#print axioms Curves.HasPowers.modification
#print axioms Curves.HasPowers.baseChange_app
#print axioms Curves.HasPowers.baseChange_homeomorph
#print axioms Curves.HasPowers.of_baseChange

-- Curves.ConstantExtension
#print axioms Curves.ConstantExtension.base
#print axioms Curves.ConstantExtension.projection
#print axioms Curves.ConstantExtension.over
#print axioms Curves.ConstantExtension.square
#print axioms Curves.ConstantExtension.integral
#print axioms Curves.ConstantExtension.proper
#print axioms Curves.ConstantExtension.dimension
#print axioms Curves.ConstantExtension.curve
#print axioms Curves.ConstantExtension.irreducible
#print axioms Curves.ConstantExtension.curve_of_reduced

-- Curves.ReducedExtension
#print axioms Curves.ConstantExtension.reduction_surjective
#print axioms Curves.ConstantExtension.reduction_curve
#print axioms Curves.ConstantExtension.reduction_powers

-- Curves.ReductionEuler
#print axioms Curves.ConstantExtension.euler_closed
#print axioms Curves.ConstantExtension.affine_cover

-- Curves.ConstantEuler
#print axioms Curves.ConstantExtension.euler
#print axioms Curves.ConstantExtension.euler_reduction

-- Ramification.NormalizationIdentity
#print axioms Ramification.Curve.NormalizationIdentity
#print axioms Ramification.Curve.normalizationIdentity_of_powers
#print axioms Ramification.Curve.CanonicalNormalizationIdentity
#print axioms Ramification.Curve.canonicalNormalizationIdentity_of_powers

-- Ramification.FactorLoss
#print axioms Ramification.Curve.factorLocalLoss
#print axioms Ramification.Curve.finite_support_factorLocalLoss
#print axioms Ramification.Curve.factorLoss
#print axioms Ramification.Curve.factorLoss_eq_add
#print axioms Ramification.Curve.riemannHurwitz_factors

-- Ramification.ConstantNormalization
#print axioms Ramification.Curve.constant_normalization
#print axioms Ramification.Curve.constant_normalization_reduced
#print axioms Ramification.Curve.frobenius_normalization
#print axioms Ramification.Curve.riemannHurwitz_twist

-- Curves.FieldNormalization
#print axioms Curves.Cover.fieldPoint
#print axioms Curves.Cover.fieldPoint_dominant
#print axioms Curves.Cover.fieldNormalization_dominant
#print axioms Curves.Cover.normalization_equiv
#print axioms Curves.Cover.extend_generic

-- Curves.IntermediateCurve
#print axioms Curves.Cover.lift_field
#print axioms Curves.Cover.IntermediateCurve
#print axioms Curves.Cover.exists_intermediateCurve

-- Curves.SeparableFactor
#print axioms Curves.Cover.SeparableFactor
#print axioms Curves.Cover.exists_separableFactor
#print axioms Curves.Cover.SeparableFactor.separable
#print axioms Curves.Cover.SeparableFactor.degree
#print axioms Curves.Cover.SeparableFactor.insepDegree
#print axioms Curves.Cover.SeparableFactor.purelyInseparable
#print axioms Curves.Cover.SeparableFactor.degree_pow

-- Ramification.Factorization
#print axioms Ramification.Curve.riemannHurwitz_of_twist_map

-- Relative powers and the intermediate field
#print axioms Curves.relativePowers
#print axioms Curves.degree_le_of_powers
#print axioms Curves.relativePowers_eq
#print axioms Curves.insepDegree_parameter
#print axioms Curves.finrank_relativePowers
#print axioms Curves.Cover.geometricallyReduced_functionField
#print axioms Curves.Cover.fieldRange_eq_relativePowers
#print axioms Curves.Cover.SeparableFactor.fieldRange

-- The normalization of a Frobenius twist
#print axioms Curves.Cover.reverseFrobenius
#print axioms Curves.Cover.exists_twist_map
#print axioms Curves.Cover.modification_of_field_iso
#print axioms Curves.Cover.pullback_powers
#print axioms Curves.Cover.twist_field_iso
#print axioms Curves.Cover.twist_modification
#print axioms Ramification.Curve.riemannHurwitz_factorLoss

-- The tensor loss on the completed branch and its global formula
#print axioms Curves.completion_le
#print axioms Curves.completionIntegersEquiv
#print axioms Curves.branchCompletionEquiv
#print axioms Ramification.Dedekind.index_transport
#print axioms Ramification.Dedekind.loss_tensor_eq
#print axioms Ramification.Dedekind.tensorLossWith
#print axioms Ramification.Dedekind.tensorLossWith_eq
#print axioms Ramification.Dedekind.tensorLoss
#print axioms Ramification.Dedekind.tensorLoss_eq
#print axioms Ramification.Dedekind.tensorLoss_eq_with
#print axioms Ramification.Curve.tensorAt
#print axioms Ramification.Curve.tensorAt_eq_factorLocalLoss
#print axioms Ramification.Curve.finite_support_tensorAt
#print axioms Ramification.Curve.tensorLoss
#print axioms Ramification.Curve.tensorLoss_eq_factorLoss
#print axioms Ramification.Curve.riemannHurwitz_tensorLoss

-- Comparison of regular models of the intermediate field
#print axioms Curves.Cover.IntermediateCurve.existsUnique_iso
#print axioms Curves.Cover.IntermediateCurve.iso
#print axioms Curves.Cover.IntermediateCurve.π_iso
#print axioms Curves.Cover.IntermediateCurve.iso_h
#print axioms Curves.Cover.IntermediateCurve.iso_over
#print axioms Curves.Cover.IntermediateCurve.iso_comp
#print axioms Curves.Cover.IntermediateCurve.iso_twist
#print axioms Curves.Cover.closedEquiv
#print axioms Curves.Cover.residue_degree_iso
#print axioms Curves.Cover.weighted_finsum_iso
#print axioms Curves.Modification.stalkAlg
#print axioms Curves.Modification.stalk_le
#print axioms Curves.Modification.completedPull
#print axioms Curves.Modification.completedBase_eq_range
#print axioms Curves.Modification.completedPull_comp
#print axioms Curves.Modification.completedIso
#print axioms Curves.Modification.completedBase_map
#print axioms Ramification.Normalization.Parameter.loss_apply
#print axioms Ramification.Normalization.truncated_iso
#print axioms Ramification.Normalization.tail_iso
#print axioms Ramification.Normalization.loss_iso
#print axioms Ramification.Curve.normalizationLocalLoss_iso
#print axioms Ramification.Curve.normalizationLoss_iso
#print axioms Ramification.Curve.tensorLoss_eq_iff_separable

-- Completed extensions and the intrinsic global loss
#print axioms Ramification.Dedekind.embedding_iso
#print axioms Ramification.Dedekind.integersIso
#print axioms Ramification.Dedekind.separableLoss_iso
#print axioms Curves.completionIntegersEquiv_of
#print axioms Curves.branchCompletionEquiv_of
#print axioms Curves.completion_ext
#print axioms Curves.fractionIso
#print axioms Curves.branchFieldIso
#print axioms Curves.Cover.branch_stalk_action
#print axioms Curves.Modification.completedIso_of
#print axioms Ramification.Dedekind.branchLoss_iso
#print axioms Ramification.Curve.separableLocalLoss_iso
#print axioms Ramification.Curve.separableLoss_iso
#print axioms Ramification.Curve.separableLoss_model
#print axioms Ramification.Curve.tensorLoss_model
#print axioms Ramification.Curve.IsTensorLoss
#print axioms Ramification.Curve.tensor_unique
#print axioms Ramification.Curve.IsGlobalLoss
#print axioms Ramification.Curve.global_unique
#print axioms Ramification.Curve.positive_of_inseparable
#print axioms Ramification.Curve.exists_global_formula
#print axioms Ramification.Curve.coverLoss
#print axioms Ramification.Curve.coverLoss_spec
#print axioms Ramification.Curve.theoremA
#print axioms Ramification.Curve.coverLoss_eq_separable
#print axioms Ramification.Curve.coverLoss_eq_tensor

#print axioms Ramification.deriv_loss_eq

-- AnalyticLoss, OddRecovery, GenusCongruence, SlopeLimits, ResidueRules, CoverResidue
#print axioms Ramification.DVR.scaledLoss_analytic
#print axioms Ramification.Dedekind.separableLoss_analytic
#print axioms Ramification.Dedekind.branchLoss_analytic
#print axioms Ramification.Curve.separableLocalLoss_analytic
#print axioms Ramification.Curve.separableLoss_analytic
#print axioms Ramification.Normalization.loss_analytic
#print axioms Ramification.Curve.normalizationLocalLoss_analytic
#print axioms Ramification.Curve.normalizationLoss_analytic
#print axioms Ramification.Curve.tensorLoss_analytic
#print axioms Ramification.Curve.coverLoss_analytic
#print axioms Ramification.SameHigherOdd
#print axioms Ramification.oddSlope
#print axioms Ramification.HasResidue
#print axioms Ramification.SameHigherOdd.sub_vanish
#print axioms Ramification.SameHigherOdd.slope_eq
#print axioms Ramification.SameHigherOdd.residue_eq
#print axioms Ramification.Curve.oddSlope_eq
#print axioms Ramification.Curve.residue_eq
#print axioms Ramification.genus_modEq
#print axioms Ramification.genus_modEq_pow
#print axioms Ramification.even_modulus
#print axioms Ramification.genus_recovery
#print axioms Ramification.genus_recovery_of_odd
#print axioms Ramification.deriv_loss_shift
#print axioms Ramification.tendsto_deriv_extreme
#print axioms Ramification.tendsto_deriv_min
#print axioms Ramification.tendsto_deriv_max
#print axioms Ramification.HasResidue.add
#print axioms Ramification.HasResidue.const_mul
#print axioms Ramification.HasResidue.scale
#print axioms Ramification.HasResidue.sum
#print axioms Ramification.residue_loss
#print axioms Ramification.DVR.residue_scaledLoss
#print axioms Ramification.DVR.exists_residue_scaledLoss
#print axioms Ramification.exists_residue_sum
#print axioms Ramification.Dedekind.separableLoss_residue
#print axioms Ramification.Dedekind.branchLoss_residue
#print axioms Ramification.Curve.separableLocalLoss_residue
#print axioms Ramification.Curve.separableLoss_residue
#print axioms Ramification.Normalization.loss_residue
#print axioms Ramification.Curve.normalizationLocalLoss_residue
#print axioms Ramification.Curve.normalizationLoss_residue
#print axioms Ramification.Curve.tensorLoss_residue
#print axioms Ramification.Curve.coverLoss_residue
#print axioms Ramification.Curve.coverResidue
#print axioms Ramification.Curve.coverResidue_spec
#print axioms Ramification.Curve.coverResidue_eq

-- ConductorResidue, NormalizationResidue, ResidueCongruence
#print axioms Ramification.DVR.Diagonal.exists_zero
#print axioms Ramification.DVR.Diagonal.residue
#print axioms Ramification.Normalization.conductor_exists
#print axioms Ramification.Normalization.conductorOrder
#print axioms Ramification.Normalization.conductorOrder_le
#print axioms Ramification.Normalization.conductorOrder_le_pow
#print axioms Ramification.Normalization.Parameter.conductorExponent
#print axioms Ramification.Normalization.Parameter.not_unit
#print axioms Ramification.Normalization.Parameter.residue
#print axioms Ramification.Normalization.residue_formula
#print axioms Ramification.Normalization.weighted_residue
#print axioms Ramification.Curve.localConductor
#print axioms Ramification.Curve.conductorSum
#print axioms Ramification.Curve.deltaSum
#print axioms Ramification.Curve.deltaSum_eq
#print axioms Ramification.Curve.normalizationLocalLoss_formula
#print axioms Ramification.Curve.normalizationLoss_formula
#print axioms Ramification.Curve.deltaSum_slope
#print axioms Ramification.Curve.tensorLoss_formula
#print axioms Ramification.Curve.conductor_remainder
#print axioms Ramification.Curve.deltaSum_twist
#print axioms Ramification.Curve.conductorResidue
#print axioms Ramification.Curve.rounding_zero_iff
#print axioms Ramification.Curve.conductorResidue_zero_iff
#print axioms Ramification.Curve.conductorResidue_eq
#print axioms Ramification.Curve.normalization_hasResidue
#print axioms Ramification.Curve.deltaSum_modEq

-- TraceInverse, DifferentResidue, SeparableResidue, SignedGenus, GenusDrop, CoverGenus, GenusRecovery
#print axioms Ramification.Dedekind.trace_orthogonality
#print axioms Ramification.Dedekind.scaled_trace_basis
#print axioms Ramification.Dedekind.integral_orthogonality
#print axioms Ramification.Dedekind.inverseColumn
#print axioms Ramification.Dedekind.embedding_column
#print axioms Ramification.Dedekind.inverseColumn_repr
#print axioms Ramification.Dedekind.single_mem_iff
#print axioms Ramification.Dedekind.smul_mem_iff
#print axioms Ramification.Dedekind.embedding_conductor
#print axioms Ramification.Dedekind.order_equiv
#print axioms Ramification.Dedekind.order_conjugate
#print axioms Ramification.Dedekind.different_conductor
#print axioms Ramification.Dedekind.embedding_full_rank
#print axioms Ramification.Dedekind.embedding_residue_zero
#print axioms Ramification.Dedekind.separableLoss_residue_zero
#print axioms Ramification.Dedekind.branchLoss_residue_zero
#print axioms Ramification.Curve.separableLocalLoss_residue_zero
#print axioms Ramification.Curve.separableLoss_residue_zero
#print axioms Ramification.Curve.coverResidue_separable
#print axioms Ramification.Curve.tensor_residue
#print axioms Ramification.Curve.tensor_residue_integer
#print axioms Ramification.signed_genus_modEq
#print axioms Ramification.signed_genus_recovery
#print axioms Ramification.signed_genus_of_odd
#print axioms Ramification.small_prime_divisibility
#print axioms Ramification.small_prime_genus_of_odd
#print axioms Curves.constants_of_dominant
#print axioms Curves.euler_of_constants
#print axioms Curves.euler_difference
#print axioms Ramification.Curve.deltaSum_genus
#print axioms Ramification.Curve.inseparable_of_degree
#print axioms Ramification.Curve.genusDrop
#print axioms Ramification.Curve.cover_genus_formula
#print axioms Ramification.Curve.coverResidue_genus
#print axioms Ramification.Curve.cover_genus_modEq
#print axioms Ramification.Curve.genusDrop_modEq
#print axioms Ramification.Curve.genusDrop_modEq_small

-- HeightTower, TateReduction, RelativeDivisibility, TateDegree, ProjectionNatural, ProjectionIso, FiniteAdjunction, Tate, TheoremBOne
#print axioms Curves.HasPowers.split
#print axioms Curves.Cover.FieldPowers
#print axioms Curves.Cover.FieldPowers.of_purelyInseparable
#print axioms Curves.Cover.FieldPowers.factor
#print axioms Curves.Cover.HeightOneCongruence
#print axioms Curves.Cover.HeightOneCongruence.iterate
#print axioms Curves.Cover.HeightOneCongruence.genus
#print axioms Curves.Cover.HeightOneCongruence.pure
#print axioms Curves.Cover.HeightOneCongruence.factor
#print axioms Curves.HeightOne.generates_field
#print axioms Curves.HeightOne.rational_comparison
#print axioms Curves.HeightOne.relative_multiple
#print axioms Curves.HeightOne.dual_multiple
#print axioms Curves.HeightOne.degree_dvd
#print axioms Curves.Cover.FieldPowers.stalk
#print axioms Curves.Cover.tate_arithmetic
#print axioms Curves.Cover.tate_degree
#print axioms Curves.Cover.tate_of_pushforward
#print axioms Curves.Projection.evaluation_swap
#print axioms Curves.Projection.evaluation_natural
#print axioms Curves.Projection.transpose
#print axioms Curves.Projection.transpose_natural
#print axioms Curves.Projection.dualIso
#print axioms Curves.Projection.dualIso_natural
#print axioms Curves.Projection.comparison
#print axioms Curves.Projection.comparison_hom
#print axioms Curves.Projection.comparison_natural
#print axioms Curves.Projection.comparison_right
#print axioms Curves.Projection.pullIso
#print axioms Curves.Projection.pullIso_natural
#print axioms Curves.Projection.hom
#print axioms Curves.Projection.hom_apply
#print axioms Curves.Projection.transpose_left
#print axioms Curves.Projection.hom_left
#print axioms Curves.Projection.pullIso_inv
#print axioms Curves.Projection.hom_right
#print axioms Curves.Projection.projection
#print axioms Curves.Projection.projection_natural
#print axioms Curves.Projection.reversed
#print axioms Curves.Projection.reversed_natural
#print axioms Curves.Projection.dualHom
#print axioms Curves.Projection.dualHom_apply
#print axioms Curves.Projection.dualHom_natural
#print axioms Curves.Projection.dualIso_of_adjunction
#print axioms Curves.Cover.heightOneCongruence
#print axioms Curves.Cover.tate_euler
#print axioms Curves.Cover.tate_genus
#print axioms Curves.Cover.tate_factor
#print axioms Ramification.Curve.theoremB_genus
#print axioms Ramification.Curve.theoremB_one
#print axioms Ramification.Dedekind.different_duality

-- OddQuotient, RecoverPower, FactorRecovery, DeltaRecovery, DeltaRange, QuadraticFactor, SmithFactor, LocalFactor, ProductPairing, DedekindSymmetry, SeparableSymmetry
#print axioms Ramification.oddQuotient
#print axioms Ramification.SameHigherOdd.quotient_eq
#print axioms Ramification.oddQuotient_add
#print axioms Ramification.oddQuotient_one
#print axioms Ramification.atExp
#print axioms Ramification.atExp_reverse
#print axioms Ramification.atExp_mul
#print axioms Ramification.atExp_injective
#print axioms Ramification.oddQuotient_formula
#print axioms Ramification.quotient_cross
#print axioms Ramification.coprime_cross_dvd
#print axioms Ramification.normalized_associated
#print axioms Ramification.numerator_eq
#print axioms Ramification.atExp_expand
#print axioms Ramification.reverse_expand
#print axioms Ramification.coprime_reverse_expand
#print axioms Ramification.SameHigherOdd.numerator
#print axioms Ramification.exponent_le_of_expand
#print axioms Ramification.recover_power
#print axioms Ramification.coeff_product_nonneg
#print axioms Ramification.coeff_product_pos
#print axioms Ramification.multiset_positive
#print axioms Ramification.IsDeltaFactor.leading_pos
#print axioms Ramification.IsDeltaFactor.constant_pos
#print axioms Ramification.factor_witness
#print axioms Ramification.factor_empty
#print axioms Ramification.factors_recover_power
#print axioms Ramification.reverse_twice
#print axioms Ramification.eval_one_reverse
#print axioms Ramification.IsDeltaFactor.reverse_nonunit
#print axioms Ramification.IsDeltaFactor.coprime
#print axioms Ramification.factor_prod_coprime
#print axioms Ramification.factor_prod_one
#print axioms Ramification.factors_unique
#print axioms Ramification.factors_recover
#print axioms Ramification.deltaValues
#print axioms Ramification.deltaValues_eq
#print axioms Ramification.GeometricFactors.expanded
#print axioms Ramification.GeometricFactors.quotient
#print axioms Ramification.GeometricFactors.limit
#print axioms Ramification.GeometricFactors.numerator
#print axioms Ramification.GeometricFactors.part_eq
#print axioms Ramification.GeometricFactors.recover
#print axioms Ramification.next_multiple
#print axioms Ramification.quadratic_not_dvd
#print axioms Ramification.delta_range
#print axioms Ramification.stable_range
#print axioms Ramification.prime_dvd_nontrivial_factor
#print axioms Ramification.quadratic_split
#print axioms Ramification.quadratic_dvd
#print axioms Ramification.negative_fraction
#print axioms Ramification.quadratic_equation
#print axioms Ramification.quadratic_no_root
#print axioms Ramification.smithFactor
#print axioms Ramification.smithFactor_coeff
#print axioms Ramification.smithFactor_degree
#print axioms Ramification.eval_map_nat_one
#print axioms Ramification.smithFactor_one
#print axioms Ramification.smithFactor_delta
#print axioms Ramification.quadratic_form
#print axioms Ramification.quadratic_data
#print axioms Ramification.quadratic_eval
#print axioms Ramification.quadratic_irreducible
#print axioms Ramification.linear_irreducible
#print axioms Ramification.smithFactor_oriented
#print axioms Ramification.linear_orientation
#print axioms Ramification.quadratic_orientation
#print axioms Ramification.ceil_degree
#print axioms Ramification.smithFactor_isDeltaFactor
#print axioms Ramification.DVR.Diagonal.hilbert_degree
#print axioms Ramification.DVR.Diagonal.hilbert_derivative
#print axioms Ramification.Normalization.Parameter.polynomial_one
#print axioms Ramification.Normalization.Parameter.polynomial_derivative
#print axioms Ramification.Normalization.Parameter.polynomial_degree
#print axioms Ramification.smithFactor_atExp
#print axioms Ramification.Normalization.Parameter.polynomial_positive
#print axioms Ramification.Normalization.Parameter.factor_loss
#print axioms Ramification.Normalization.Parameter.factor_delta
#print axioms Ramification.Normalization.Parameter.factor_geometric
#print axioms Ramification.Dedekind.column
#print axioms Ramification.Dedekind.pairing
#print axioms Ramification.Dedekind.pairing_column
#print axioms Ramification.Dedekind.mul_column
#print axioms Ramification.Dedekind.column_ext
#print axioms Ramification.Dedekind.product_pairing
#print axioms Ramification.Dedekind.generator_of_columns
#print axioms Ramification.Dedekind.imageBasis
#print axioms Ramification.Dedekind.imageBasis_apply
#print axioms Ramification.Dedekind.image_columns
#print axioms Ramification.Dedekind.image_conductor
#print axioms Ramification.Dedekind.image_generator
#print axioms Ramification.Dedekind.embedding_symmetry
#print axioms Ramification.Dedekind.embedding_functional
#print axioms Ramification.Dedekind.normalized_functional
#print axioms Ramification.Dedekind.separableLoss_functional
#print axioms Ramification.Dedekind.separableLoss_odd
#print axioms Ramification.Dedekind.branchLoss_odd
#print axioms Ramification.Dedekind.branchLoss_functional
#print axioms Ramification.Curve.separableLocalLoss_odd
#print axioms Ramification.Curve.separableLoss_odd
#print axioms Ramification.Curve.separableLoss_functional
#print axioms Ramification.Curve.tensor_sameOdd
#print axioms Ramification.Curve.tensor_quotient

-- BranchPolynomial, GlobalPolynomial, BranchDivisibility, SplitFactor, BranchProducts, BranchConditions, BranchRecovery
#print axioms Ramification.Curve.exists_localSmith
#print axioms Ramification.Curve.localSmith
#print axioms Ramification.Curve.localSmith_one
#print axioms Ramification.Curve.localSmith_derivative
#print axioms Ramification.Curve.localSmith_degree
#print axioms Ramification.Curve.localSmith_loss
#print axioms Ramification.Curve.localSmith_pos
#print axioms Ramification.Curve.normalizationPolynomial
#print axioms Ramification.Curve.normalizationPolynomial_one
#print axioms Ramification.Curve.normalizationPolynomial_degree
#print axioms Ramification.Curve.normalizationPolynomial_loss
#print axioms Ramification.Curve.normalizationPolynomial_residue
#print axioms Ramification.Curve.normalizationPolynomial_unique
#print axioms Ramification.Curve.tensor_rational
#print axioms Ramification.Curve.tensor_geometric
#print axioms Ramification.Curve.tensor_bivariate
#print axioms Ramification.Curve.tensor_recovery
#print axioms Ramification.Normalization.SameResidue
#print axioms Ramification.Normalization.local_of_powers
#print axioms Ramification.Normalization.residue_degree
#print axioms Ramification.Normalization.degree_dvd_quotient
#print axioms Ramification.Normalization.branchSubmodule
#print axioms Ramification.Normalization.degree_dvd_truncated
#print axioms Ramification.Normalization.degree_dvd_tail
#print axioms Ramification.Normalization.degree_dvd_delta
#print axioms Ramification.Normalization.degree_dvd_coefficient
#print axioms Ramification.Normalization.degree_dvd_polynomial
#print axioms Ramification.smithFactor_mul
#print axioms Ramification.Curve.Equiresidual
#print axioms Ramification.Curve.split_localSmith
#print axioms Ramification.Curve.branchDelta
#print axioms Ramification.Curve.branchDelta_eq
#print axioms Ramification.Curve.branchDelta_pos
#print axioms Ramification.Curve.split_factor
#print axioms Ramification.copies
#print axioms Ramification.copies_prod
#print axioms Ramification.copies_map
#print axioms Ramification.mem_copies
#print axioms Ramification.copies_congr
#print axioms Ramification.Curve.branchFactors
#print axioms Ramification.Curve.branchDeltas
#print axioms Ramification.Curve.branchFactors_prod
#print axioms Ramification.Curve.branch_mem_support
#print axioms Ramification.Curve.branchFactors_good
#print axioms Ramification.Curve.branchFactors_values
#print axioms Ramification.Curve.branchDeltas_pos
#print axioms Ramification.Curve.branchFactors_card
#print axioms Ramification.HasBranchData
#print axioms Ramification.HasBranchData.recover
#print axioms Ramification.HasBranchData.bivariate
#print axioms Ramification.Curve.tensor_branchData
#print axioms Ramification.Curve.branchDeltas_zero
#print axioms Ramification.Curve.tensor_branch_recover

-- FiniteObservations, FactorSequences, FiniteRecovery, ResiduePowers, StableBranches, BranchVanishing
#print axioms Ramification.oddSequence
#print axioms Ramification.oddSequence_eq
#print axioms Ramification.oddSequence_add
#print axioms Ramification.prefixKernel
#print axioms Ramification.finite_prefix
#print axioms Ramification.finite_odd_prefix
#print axioms Ramification.polynomialLoss
#print axioms Ramification.atExp_analytic_zero
#print axioms Ramification.polynomialLoss_analytic
#print axioms Ramification.polynomialLoss_mul
#print axioms Ramification.polynomialLoss_span
#print axioms Ramification.GeometricFactors.sequence_mem
#print axioms Ramification.smithCandidates
#print axioms Ramification.smithCandidates_finite
#print axioms Ramification.smithCandidates_mem
#print axioms Ramification.FiniteBranchData
#print axioms Ramification.finite_recovery
#print axioms Ramification.Curve.branchFactors_candidates
#print axioms Ramification.Curve.tensor_finiteBranchData
#print axioms Curves.span_powers
#print axioms Curves.residue_range_of_powers
#print axioms Curves.residue_lift_of_powers
#print axioms Curves.separable_completed_residue
#print axioms Ramification.Curve.equiresidual_of_separable
#print axioms Ramification.Curve.stable_same
#print axioms Ramification.Curve.stable_conductor
#print axioms Ramification.Curve.DeltaBound
#print axioms Ramification.Curve.deltaBound_iff
#print axioms Ramification.Curve.stable_conditions
#print axioms Ramification.Curve.stable_recovery_data
#print axioms Ramification.residue_zero_of_vanish
#print axioms Ramification.not_dvd_of_small
#print axioms Ramification.Curve.normalizationLoss_zero_of_empty
#print axioms Ramification.Curve.stable_residue_zero
#print axioms Ramification.Curve.stable_vanishing

-- DeltaIso, SmoothDelta, SmoothRecovery
#print axioms Curves.Modification.euler_eq_iff_isIso
#print axioms Curves.Modification.completedDelta_zero_iff_isIso
#print axioms Curves.Modification.isIso_iff_regular
#print axioms Curves.Modification.completedDelta_zero_iff_regular
#print axioms Curves.Modification.euler_eq_iff_regular
#print axioms Curves.ConstantExtension.smooth_iff_base
#print axioms Curves.ConstantExtension.regular_base_of_smooth
#print axioms Curves.ConstantExtension.smooth_of_smooth_iso
#print axioms Curves.ConstantExtension.smooth_iff_iso
#print axioms Curves.ConstantExtension.smooth_iff_completedDelta_zero
#print axioms Ramification.Curve.smooth_empty
#print axioms Ramification.Curve.empty_of_smooth
#print axioms Ramification.Curve.tensor_vanish_of_smooth
#print axioms Ramification.Curve.smooth_iff_tensor_vanish
#print axioms Ramification.Curve.smooth_tensor_recover

-- SmoothCover, StableModel, DeltaMultiset, GeometricDeltas, GeometricGenus, BranchSum, ExactGenus
#print axioms Ramification.Curve.coverResidue_zero_of_vanish
#print axioms Ramification.Curve.tensorLoss_vanish_of_smooth
#print axioms Ramification.Curve.coverLoss_vanish_of_smooth
#print axioms Ramification.Curve.coverResidue_zero_of_smooth
#print axioms Ramification.Curve.coverLoss_functional_of_smooth
#print axioms Ramification.Curve.StableModel
#print axioms Ramification.Curve.stableModel_spec
#print axioms Ramification.Curve.stableModel_smoothness
#print axioms Ramification.Curve.stableModel_data
#print axioms Ramification.Curve.stableModel_recovery
#print axioms Ramification.Curve.stableModel_finite
#print axioms Curves.Modification.deltas
#print axioms Curves.Modification.mem_deltas
#print axioms Curves.Modification.deltas_pos
#print axioms Curves.Modification.deltas_sum
#print axioms Curves.Modification.deltas_zero_iff_isIso
#print axioms Curves.Modification.deltas_zero_iff_regular
#print axioms Curves.normalizationDeltas
#print axioms Curves.normalizationDeltas_pos
#print axioms Curves.normalizationDeltas_zero
#print axioms Curves.normalizationDeltas_smooth
#print axioms Curves.geometricDeltas
#print axioms Curves.geometricDeltas_pos
#print axioms Curves.geometricDeltas_zero
#print axioms Curves.euler_over_algClosed
#print axioms Curves.normalizationGenus
#print axioms Curves.normalizationDeltas_genus
#print axioms Curves.geometricGenus
#print axioms Curves.genus_algClosure
#print axioms Curves.geometricDeltas_genus
#print axioms Curves.geometricDelta_le_genus
#print axioms Ramification.copies_sum
#print axioms Ramification.Curve.branchDeltas_sum
#print axioms Ramification.Curve.stableModel_sum
#print axioms Ramification.Curve.stableModel_degree
#print axioms Ramification.Curve.genusDrop_le
#print axioms Ramification.Curve.genus_lt_modulus
#print axioms Ramification.Curve.genusDrop_lt_modulus
#print axioms Ramification.Curve.genusDrop_recovery
#print axioms Ramification.Curve.stable_geometric_genus
#print axioms Ramification.Curve.geometricGenus_recovery

-- SmoothResidue, SmoothModification, AdjustConstants, FirstOrderLift, TangentDetection, AdjustedSmooth, SmoothTwist, ConductorSupport, StabilizationRange, SmoothModel, TwistRegularity, GenusSmoothness
#print axioms Curves.fieldStalk
#print axioms Curves.fieldStalk_comp
#print axioms Curves.essFiniteType_stalk
#print axioms Curves.smoothAt_iff
#print axioms Curves.smoothAt_of_separable
#print axioms Curves.smooth_of_closedPoints
#print axioms Curves.Modification.stalk_surjective_of_delta_zero
#print axioms Curves.Modification.stalk_iso_of_delta_zero
#print axioms Curves.Modification.smoothAt_of_delta_zero
#print axioms Curves.Modification.smooth_of_separable_support
#print axioms Curves.AdjustsConstants
#print axioms Curves.AdjustsConstants.pow_eq
#print axioms Curves.AdjustsConstants.pushout
#print axioms Curves.AdjustsConstants.isUnit_of_residue
#print axioms Curves.AdjustsConstants.localization
#print axioms Curves.AdjustsConstants.twist
#print axioms Curves.AdjustsConstants.coefficient_of_perfect
#print axioms Curves.AdjustsConstants.coefficient
#print axioms Curves.AdjustsConstants.lift
#print axioms Curves.AdjustsConstants.tangent_sq
#print axioms Curves.AdjustsConstants.lift_quotient
#print axioms Curves.AdjustsConstants.tangent_smul
#print axioms Curves.AdjustsConstants.tangent_tensor
#print axioms Curves.AdjustsConstants.tangent_derivation
#print axioms Curves.AdjustsConstants.differential_detects
#print axioms Curves.AdjustsConstants.residue_differential_detects
#print axioms Curves.AdjustsConstants.tensor_repr
#print axioms Curves.AdjustsConstants.regular_intersection
#print axioms Curves.AdjustsConstants.relation_tensor_zero
#print axioms Curves.AdjustsConstants.smooth_quotient
#print axioms Curves.AdjustsConstants.formallySmooth
#print axioms Curves.adjust_chart
#print axioms Curves.adjust_stalk
#print axioms Curves.smoothAt_twist
#print axioms Curves.smooth_of_regular_twist
#print axioms Curves.smooth_normalized_twist
#print axioms Ramification.Normalization.conductorOrder_zero
#print axioms Ramification.Curve.localConductor_zero
#print axioms Ramification.Curve.conductor_formula_of_support
#print axioms Ramification.Curve.stableBranches_of_support
#print axioms Ramification.Curve.conductor_support
#print axioms Ramification.power_gap
#print axioms Ramification.ConsecutivePowers
#print axioms Ramification.consecutive_powers_gap
#print axioms Ramification.stable_not_consecutive
#print axioms Ramification.stable_clog
#print axioms Ramification.stabilization_alternatives
#print axioms Ramification.Curve.smooth_genusDrop_zero
#print axioms Ramification.Curve.stableModel_of_smooth
#print axioms Ramification.Curve.finiteBranchData_of_smooth
#print axioms Ramification.Curve.branchData_of_smooth
#print axioms Ramification.Curve.recover_against_smooth
#print axioms Ramification.Curve.iterate_power
#print axioms Ramification.Curve.smooth_of_twist_regular
#print axioms Ramification.Curve.smooth_normalized_of_support
#print axioms Ramification.Curve.deltaSum_zero_iff
#print axioms Ramification.Curve.smooth_of_genusDrop_zero
#print axioms Ramification.Curve.smooth_iff_genusDrop_zero
#print axioms Ramification.Curve.degree_dvd_of_vanish
#print axioms Ramification.Curve.drop_bound_of_vanish
#print axioms Ramification.Curve.smooth_iff_vanish_of_drop
#print axioms Ramification.Curve.smooth_iff_vanish_of_genus

-- ConductorForm, ConductorDimension, ConductorEquality, ParameterForm, LiftPairing, GorensteinColength
#print axioms Ramification.Normalization.conductor_mem
#print axioms Ramification.Normalization.conductor_iff
#print axioms Ramification.Normalization.conductorForm_exists
#print axioms Ramification.Normalization.ConductorForm.mul
#print axioms Ramification.Normalization.ConductorForm.ker_mul
#print axioms Ramification.Normalization.finite_thickening
#print axioms Ramification.Normalization.conductor_dimension
#print axioms Ramification.Normalization.map_colength
#print axioms Ramification.Normalization.ConductorForm.map_le
#print axioms Ramification.Normalization.ConductorForm.map_dimension
#print axioms Ramification.Normalization.dual_colength
#print axioms Ramification.Normalization.conductor_bound
#print axioms Ramification.Normalization.ConductorForm.map_eq_iff
#print axioms Ramification.Normalization.ConductorForm.orthogonal_iff
#print axioms Ramification.Normalization.ConductorForm.extend_mul
#print axioms Ramification.Normalization.ParameterForm
#print axioms Ramification.Normalization.ConductorForm.nonzero_on_penultimate
#print axioms Ramification.Normalization.ConductorForm.parameter_dvd
#print axioms Ramification.Normalization.ConductorForm.parameter_form
#print axioms Ramification.Normalization.parameter_form_top
#print axioms Ramification.Normalization.exists_parameter_form
#print axioms Ramification.Normalization.scalar_form
#print axioms Ramification.Normalization.lift_form
#print axioms Ramification.Normalization.zero_of_basis
#print axioms Ramification.Normalization.productDual
#print axioms Ramification.Normalization.repr_constant
#print axioms Ramification.Normalization.matrix_injective
#print axioms Ramification.Normalization.product_bijective
#print axioms Ramification.Normalization.Parameter.gorenstein_of_form
#print axioms Ramification.Normalization.Parameter.gorenstein_of_colength
#print axioms Ramification.Normalization.Parameter.conductor_colength
#print axioms Ramification.Normalization.Parameter.colength_of_gorenstein
#print axioms Ramification.Normalization.Parameter.gorenstein_iff_colength

-- SelfAnnihilator, SelfDuality, ConductorQuotient, ChangeParameter, PerfectColength, StalkColength, PerfectProduct, PerfectParameter, PerfectImage
#print axioms Ramification.Normalization.ConductorQuotient.mul_mem
#print axioms Ramification.Normalization.ConductorQuotient.u
#print axioms Ramification.Normalization.ConductorQuotient.scaled
#print axioms Ramification.Normalization.ConductorQuotient.toIdeal
#print axioms Ramification.Normalization.ConductorQuotient.toIdeal_zero
#print axioms Ramification.Normalization.ConductorQuotient.equiv
#print axioms Ramification.Normalization.ConductorQuotient.mul_toIdeal
#print axioms Ramification.Normalization.ConductorQuotient.mem_range
#print axioms Ramification.Normalization.ConductorQuotient.self_annihilating
#print axioms Ramification.Normalization.ConductorQuotient.idealPart
#print axioms Ramification.Normalization.ConductorQuotient.ideal_dim
#print axioms Ramification.Normalization.ConductorQuotient.orderMap
#print axioms Ramification.Normalization.ConductorQuotient.orderMap_surjective
#print axioms Ramification.Normalization.ConductorQuotient.orderEquiv
#print axioms Ramification.Normalization.ConductorQuotient.finite_C
#print axioms Ramification.Normalization.ConductorQuotient.dim_C
#print axioms Ramification.Normalization.ConductorQuotient.perfect_duality
#print axioms Ramification.Normalization.ConductorQuotient.perfect_of_functional
#print axioms Ramification.Normalization.ConductorQuotient.colength_of_perfect
#print axioms Ramification.Normalization.ConductorQuotient.perfect_of_parameter_form
#print axioms Ramification.Normalization.ConductorQuotient.perfect_iff_colength
#print axioms Ramification.Normalization.ConductorQuotient.gorenstein_iff_perfect
#print axioms Ramification.Normalization.ParameterForm.divide
#print axioms Ramification.Normalization.ParameterForm.multiply
#print axioms Ramification.Normalization.ParameterForm.change
#print axioms Ramification.Normalization.ParameterForm.conductor_power
#print axioms Ramification.Normalization.ParameterForm.colength
#print axioms Ramification.Normalization.form_of_perfect
#print axioms Ramification.Normalization.colength_of_perfectParameter
#print axioms Ramification.Curve.conductor_of_perfectParameter
#print axioms Curves.PerfectProduct
#print axioms Curves.PerfectProduct.of_functional
#print axioms Curves.PerfectProduct.field
#print axioms Curves.PerfectProduct.congr
#print axioms Curves.PerfectProduct.baseChange
#print axioms Curves.PerfectProduct.tensor
#print axioms Curves.PerfectParameter
#print axioms Curves.PerfectParameter.of_equiv
#print axioms Curves.PerfectParameter.congr
#print axioms Curves.PerfectParameter.quotient_surjective
#print axioms Curves.PerfectParameter.quotientEquiv
#print axioms Curves.PerfectParameter.completion
#print axioms Curves.Modification.perfect_completedImage
#print axioms Curves.Modification.perfect_completedBase

-- StalkPushout, TwistParameter, TwistConductor, NaturalResidue, NaturalGenus, ConductorPowers, NormalizationSymmetry, GlobalSymmetry, CoverSymmetry
#print axioms Curves.HasPowers.localize
#print axioms Curves.HasPowers.germ_pushout
#print axioms Curves.ConstantExtension.constants_germ
#print axioms Curves.ConstantExtension.stalk_pushout
#print axioms Curves.ConstantExtension.stalkTensor
#print axioms Curves.PerfectParameter.dvr
#print axioms Curves.PerfectParameter.tensor_quotient
#print axioms Curves.PerfectParameter.tensor
#print axioms Curves.ConstantExtension.projection_closed
#print axioms Curves.ConstantExtension.perfect_stalk
#print axioms Ramification.Curve.twist_conductor
#print axioms Ramification.Curve.twist_remainder
#print axioms Ramification.Curve.twist_residue_zero
#print axioms Ramification.Curve.twist_tensor_residue
#print axioms Ramification.Curve.stable_twist
#print axioms Ramification.Curve.frobenius_powers
#print axioms Ramification.Curve.coverResidue_natural
#print axioms Ramification.Curve.naturalResidue
#print axioms Ramification.Curve.naturalResidue_eq
#print axioms Ramification.Curve.coverResidue_nonneg
#print axioms Ramification.Curve.naturalResidue_spec
#print axioms Ramification.Curve.naturalResidue_genus
#print axioms Ramification.Curve.naturalResidue_modEq
#print axioms Ramification.Curve.naturalResidue_dvd
#print axioms Ramification.Curve.naturalResidue_zero_dvd
#print axioms Ramification.Normalization.Parameter.power_iff
#print axioms Ramification.Normalization.Parameter.conductor_eq_iff
#print axioms Ramification.Normalization.Parameter.rounding_lt
#print axioms Ramification.Normalization.Parameter.conductor_step
#print axioms Ramification.Normalization.Parameter.twice_slope
#print axioms Ramification.Normalization.Parameter.functional
#print axioms Ramification.Normalization.Parameter.analytic
#print axioms Ramification.Normalization.Parameter.odd_iff
#print axioms Ramification.Normalization.Parameter.functional_iff
#print axioms Ramification.Curve.local_odd_iff
#print axioms Ramification.Curve.normalization_functional
#print axioms Ramification.Curve.normalization_odd_iff
#print axioms Ramification.Curve.normalization_functional_iff
#print axioms Ramification.Curve.tensor_odd_iff
#print axioms Ramification.Curve.cover_odd_iff
#print axioms Ramification.Curve.cover_functional_iff
#print axioms Ramification.Curve.coverResidue_pos_iff
#print axioms Ramification.Curve.naturalResidue_odd_iff
#print axioms Ramification.Curve.nonsmooth_of_positive_residue
#print axioms Curves.Cover.normalization_of_field_iso

-- ModificationBase, NormalizationComparison, DeltaAdditivity, ConstantTower, TowerDelta, GeometricDescent, GeometricStage, DeltaComparison, RadicialStage, GeometricDrop
#print axioms Curves.Modification.restrict_iso
#print axioms Curves.Modification.baseChange
#print axioms Curves.ConstantExtension.extendMap
#print axioms Curves.ConstantExtension.extendMap_square
#print axioms Curves.ConstantExtension.extendMap_modification
#print axioms Curves.Modification.field_iso
#print axioms Curves.Modification.normalization_iso
#print axioms Curves.Modification.euler_normalization
#print axioms Curves.Modification.deltas_sum_normalization
#print axioms Curves.Modification.deltas_comp
#print axioms Curves.Modification.delta_decomposition
#print axioms Curves.Modification.delta_le_normalization
#print axioms Curves.Modification.delta_eq_iff_regular
#print axioms Curves.ConstantExtension.integral_source
#print axioms Curves.ConstantExtension.tower_square
#print axioms Curves.ConstantExtension.towerIso
#print axioms Curves.ConstantExtension.towerMap
#print axioms Curves.ConstantExtension.towerMap_finite
#print axioms Curves.ConstantExtension.towerMap_modification
#print axioms Curves.ConstantExtension.integral_tower
#print axioms Curves.ConstantExtension.towerMap_sum
#print axioms Curves.ConstantExtension.tower_delta
#print axioms Curves.ConstantExtension.tower_delta_le
#print axioms Curves.ConstantExtension.tower_delta_eq_iff
#print axioms Curves.ConstantExtension.tower_delta_eq
#print axioms Curves.ConstantExtension.reduced_target
#print axioms Curves.ConstantExtension.integral_target
#print axioms Curves.ConstantExtension.integral_image
#print axioms Curves.ConstantExtension.geometric_image
#print axioms Curves.ConstantExtension.geometric_cover
#print axioms Curves.ConstantExtension.stage_comparison
#print axioms Curves.ConstantExtension.stage_genus
#print axioms Curves.ConstantExtension.stage_genus_comparison
#print axioms Curves.ConstantExtension.inverse_constants
#print axioms Curves.ConstantExtension.twist_comparison
#print axioms Curves.Modification.completedDelta_iso
#print axioms Curves.Modification.delta_completed
#print axioms Curves.Modification.delta_iso
#print axioms Curves.Modification.deltas_iso
#print axioms Curves.Modification.deltas_normalization
#print axioms Curves.HasPowers.residue
#print axioms Curves.HasPowers.universallyInjective
#print axioms Curves.ConstantExtension.towerMap_injective
#print axioms Curves.ConstantExtension.radicial_stage
#print axioms Curves.ConstantExtension.tower_deltas
#print axioms Ramification.Curve.genusDrop_comparison
#print axioms Ramification.Curve.geometricGenus_comparison
#print axioms Ramification.Curve.smooth_iff_vanish_of_total
#print axioms Ramification.Curve.smooth_iff_vanish_of_single
#print axioms Ramification.Curve.stableModel_geometric_sum

-- GeometricFiber, FiberCount, PowerPushout, LocalPushout, QuotientLength, BranchLength, TowerBranch, FiberSets, FiberSums, GeometricBranches
#print axioms Curves.ConstantExtension.embeddingPoint
#print axioms Curves.ConstantExtension.embeddingPoint_over
#print axioms Curves.ConstantExtension.embeddingPoint_fst
#print axioms Curves.ConstantExtension.embeddingPoint_injective
#print axioms Curves.ConstantExtension.embeddingPoint_surjective
#print axioms Curves.ConstantExtension.fiberPoint
#print axioms Curves.ConstantExtension.fiberPoint_bijective
#print axioms Curves.ConstantExtension.fiberEquiv
#print axioms Curves.ConstantExtension.fiber_card
#print axioms Curves.ConstantExtension.fiber_card_separable
#print axioms Curves.HasPowers.local_desc
#print axioms Curves.HasPowers.extend
#print axioms Curves.HasPowers.local_pushout
#print axioms Curves.Modification.factor_stalk
#print axioms Curves.Modification.stalk_ext
#print axioms Curves.Modification.pushout_of_local
#print axioms Curves.Modification.stalk_transport
#print axioms Curves.Modification.stalk_end
#print axioms Curves.Modification.stalk_lift
#print axioms Curves.Modification.stalk_pushout
#print axioms Curves.Modification.unit_range
#print axioms Curves.Modification.quotientBaseChange
#print axioms Curves.Modification.quotient_length
#print axioms Curves.Modification.quotient_length_le
#print axioms Curves.Modification.quotient_length_pushout
#print axioms Curves.Modification.branchLength
#print axioms Curves.Modification.branchLength_mono
#print axioms Curves.Modification.branchLength_finite
#print axioms Curves.Modification.completedDelta_length
#print axioms Curves.Modification.residue_degree_le
#print axioms Curves.Modification.branch_quotient_le
#print axioms Curves.Modification.branchLength_le
#print axioms Curves.ConstantExtension.towerProjection
#print axioms Curves.ConstantExtension.towerMap_square
#print axioms Curves.ConstantExtension.towerProjection_flat
#print axioms Curves.ConstantExtension.tower_length
#print axioms Curves.ConstantExtension.tower_branch_le
#print axioms Curves.ConstantExtension.finite_fiber
#print axioms Curves.ConstantExtension.pointsAbove
#print axioms Curves.ConstantExtension.mem_pointsAbove
#print axioms Curves.ConstantExtension.pointsAbove_card
#print axioms Curves.ConstantExtension.pointsAbove_disjoint
#print axioms Ramification.map_eq_singletons
#print axioms Ramification.replicate_sum
#print axioms Ramification.full_of_sum
#print axioms Ramification.sharp_fibers
#print axioms Ramification.copies_eq_of_sharp
#print axioms Ramification.Curve.deltaSum_deltas
#print axioms Ramification.Curve.branchDeltas_tower
#print axioms Ramification.Curve.branchDeltas_stage
#print axioms Ramification.Curve.branchDeltas_twist
#print axioms Ramification.Curve.stableModel_geometric

-- DeltaMonotone, StageBound, ResidueDegreePower, StabilizedRecovery, ConductorBound, ConductorParity, PointwiseSmoothness
#print axioms Curves.Modification.quotient_mono
#print axioms Curves.Modification.delta_le_comp
#print axioms Curves.Modification.normalization_factor
#print axioms Curves.Modification.delta_le_full
#print axioms Curves.Modification.delta_lt_of_normalization_bound
#print axioms Curves.ConstantExtension.exists_above
#print axioms Curves.ConstantExtension.tower_length_lt
#print axioms Curves.ConstantExtension.stage_length_lt
#print axioms Curves.HasPowers.residue_degree
#print axioms Ramification.Curve.SeparableSupport
#print axioms Ramification.Curve.stableModel_of_support
#print axioms Ramification.Curve.smoothness_of_support
#print axioms Ramification.Curve.recoveryData_of_support
#print axioms Ramification.Curve.separableSupport_of_smooth
#print axioms Ramification.Curve.geometric_tate_of_support
#print axioms Ramification.Curve.conductor_le_length
#print axioms Ramification.Curve.conductor_lt_geometric
#print axioms Ramification.Curve.conductor_length_power
#print axioms Ramification.Curve.conductor_even
#print axioms Ramification.Curve.conductor_multiple
#print axioms Ramification.Curve.regular_of_small_conductors
#print axioms Ramification.Curve.smooth_iff_vanish_of_pointwise
#print axioms Ramification.Curve.smooth_iff_vanish_of_odd_char
#print axioms Ramification.Curve.smooth_iff_vanish_of_half
#print axioms Ramification.Curve.theoremB_three_small_char
#print axioms Ramification.Curve.smooth_iff_vanish_in_recovery_range

-- TateDiagonal, TateMatrix, TateLattice, TateDegreeOne, TateFiltration, TateStep, TateSaturation, PowerOrder, OrderInclusion, TateOrder
#print axioms Curves.TateLocal.geom_char
#print axioms Curves.TateLocal.diagonal
#print axioms Curves.TateLocal.diagonal_dvd
#print axioms Curves.TateLocal.diagonal_scalar
#print axioms Curves.TateLocal.diagonal_nil
#print axioms Curves.TateLocal.diagonal_comparison
#print axioms Curves.TateLocal.tensor_char
#print axioms Curves.TateLocal.diagonal_sum
#print axioms Curves.TateLocal.powersMatrix
#print axioms Curves.TateLocal.diagonal_matrix
#print axioms Curves.TateLocal.det_square
#print axioms Curves.TateLocal.adjoin_of_power_basis
#print axioms Curves.TateLocal.det_powers
#print axioms Curves.TateLocal.span_powers_eq
#print axioms Curves.TateLocal.powers_col
#print axioms Curves.TateLocal.powers_det_ne
#print axioms Curves.TateLocal.powers_length
#print axioms Curves.TateLocal.powers_divisibility
#print axioms Curves.TateLocal.exists_power_basis
#print axioms Curves.TateLocal.degree_p_divisibility
#print axioms Curves.TateLocal.rank_of_denominator
#print axioms Curves.TateLocal.degree_of_powers
#print axioms Curves.TateLocal.divisibility_of_powers
#print axioms Curves.TateLocal.length_coefficients
#print axioms Curves.TateLocal.length_image
#print axioms Curves.TateLocal.powerLattice
#print axioms Curves.TateLocal.mem_powerLattice
#print axioms Curves.TateLocal.length_powerLattice
#print axioms Curves.TateLocal.dvd_add_length
#print axioms Curves.TateLocal.dvd_restrict_length
#print axioms Curves.TateLocal.common_denominator
#print axioms Curves.TateLocal.independent_of_denominator
#print axioms Curves.TateLocal.lattice_eq_adjoin
#print axioms Curves.TateLocal.tower_divisibility
#print axioms Curves.TateLocal.saturation
#print axioms Curves.TateLocal.le_saturation
#print axioms Curves.TateLocal.saturation_cancel
#print axioms Curves.TateLocal.saturation_dvd
#print axioms Curves.TateLocal.saturation_valuation
#print axioms Curves.TateLocal.saturation_local
#print axioms Curves.TateLocal.saturation_finite
#print axioms Curves.TateLocal.saturation_base_local
#print axioms Curves.TateLocal.saturation_dvr
#print axioms Curves.TateLocal.saturation_of_powers
#print axioms Curves.TateLocal.saturation_denominator
#print axioms Curves.TateLocal.PowerStep.le
#print axioms Curves.TateLocal.PowerStep.mem
#print axioms Curves.TateLocal.PowerStep.coeffs
#print axioms Curves.TateLocal.PowerStep.powers
#print axioms Curves.TateLocal.PowerStep.saturation_powers
#print axioms Curves.TateLocal.saturation_mono
#print axioms Curves.TateLocal.inside
#print axioms Curves.TateLocal.defect
#print axioms Curves.TateLocal.inside_denominator
#print axioms Curves.TateLocal.PowerStep.eval_sum
#print axioms Curves.TateLocal.PowerStep.inside_independent
#print axioms Curves.TateLocal.PowerStep.inside_power
#print axioms Curves.TateLocal.PowerStep.inside_adjoin
#print axioms Curves.TateLocal.denominator_mono
#print axioms Curves.TateLocal.PowerStep.intersection
#print axioms Curves.TateLocal.PowerStep.step_denominator
#print axioms Curves.TateLocal.PowerStep.defect_dvd
#print axioms Curves.TateLocal.saturation_bot

#print axioms Curves.Modification.maximalIdeal_pow_kills

-- ConstantInduction, ConstantOrder, ConstantProjection, ConstantDefect, FiniteConstants, DescendCoefficients, DescendLength, ResidueCancellation, LocalTate, TateTensor, TwistTate, ConductorTate, TheoremBThree
#print axioms Curves.TateLocal.defect_bot
#print axioms Curves.TateLocal.independent_powers
#print axioms Curves.TateLocal.adjoin_power_induction
#print axioms Curves.TateLocal.finite_constant_induction
#print axioms Curves.TateLocal.order
#print axioms Curves.TateLocal.order_span
#print axioms Curves.TateLocal.order_constant
#print axioms Curves.TateLocal.order_mono
#print axioms Curves.TateLocal.order_bot
#print axioms Curves.TateLocal.order_finite
#print axioms Curves.TateLocal.TensorEmbedding.lift
#print axioms Curves.TateLocal.TensorEmbedding.lift_mul
#print axioms Curves.TateLocal.TensorEmbedding.independent
#print axioms Curves.TateLocal.TensorEmbedding.lift_image
#print axioms Curves.TateLocal.TensorEmbedding.retract
#print axioms Curves.TateLocal.order_sup
#print axioms Curves.TateLocal.order_step
#print axioms Curves.TateLocal.order_intersection
#print axioms Curves.TateLocal.order_denominator
#print axioms Curves.TateLocal.finite_order_divisibility
#print axioms Curves.TateLocal.finite_constants
#print axioms Curves.TateLocal.finite_family
#print axioms Curves.TateLocal.mem_saturation_of_smul
#print axioms Curves.TateLocal.finite_family_saturation
#print axioms Curves.TateLocal.saturation_top
#print axioms Curves.TateLocal.coefficient_projection
#print axioms Curves.TateLocal.descend_sum
#print axioms Curves.TateLocal.sum_mem_saturation
#print axioms Curves.TateLocal.coefficientMap
#print axioms Curves.TateLocal.coefficientMap_apply
#print axioms Curves.TateLocal.coefficientMap_injective
#print axioms Curves.TateLocal.coefficientMap_surjective
#print axioms Curves.TateLocal.descended_finrank
#print axioms Curves.TateLocal.descended_length
#print axioms Curves.TateLocal.cancel_residue_degree
#print axioms Curves.TateLocal.common_separable_degree
#print axioms Curves.TateLocal.common_degree_powers
#print axioms Curves.TateLocal.residue_tower
#print axioms Curves.TateLocal.residue_pure
#print axioms Curves.TateLocal.residue_cancel
#print axioms Curves.TateLocal.lift_basis
#print axioms Curves.TateLocal.finite_comparison
#print axioms Curves.TateLocal.local_tate
#print axioms Curves.TateLocal.denominator_of_colength
#print axioms Curves.TateLocal.composite_powers
#print axioms Curves.TateLocal.tensor_pure
#print axioms Curves.TateLocal.tensor_range
#print axioms Curves.TateLocal.tensorEmbedding
#print axioms Curves.TateLocal.tensor_tate
#print axioms Curves.ConstantExtension.stalkTensor_right
#print axioms Curves.ConstantExtension.projection_powers
#print axioms Curves.ConstantExtension.constants_pure
#print axioms Curves.ConstantExtension.tensor_tower
#print axioms Curves.ConstantExtension.tate_branch
#print axioms Ramification.Curve.conductor_tate
#print axioms Ramification.Curve.conductor_modulus
#print axioms Ramification.Curve.regular_of_conductor_bound
#print axioms Ramification.Curve.branch_tate
#print axioms Ramification.Curve.theoremB_three

-- FiberAlgebra, FiberMultiplicity, WeightedBranch, ResidueWeights, WeightedConductor, SmallSupport, RecoveryOne
#print axioms Curves.ConstantExtension.fiber_local
#print axioms Curves.ConstantExtension.fiber_span
#print axioms Curves.ConstantExtension.exists_fiber_algebra
#print axioms Curves.ConstantExtension.surjective_of_fiber_span
#print axioms Curves.ConstantExtension.fiber_length_le
#print axioms Curves.ConstantExtension.fiberLength
#print axioms Curves.ConstantExtension.lift_fiber
#print axioms Curves.ConstantExtension.lift_closed
#print axioms Curves.ConstantExtension.lift_stalk
#print axioms Curves.ConstantExtension.exists_large_fiber
#print axioms Curves.Modification.quotient_length_pushout_eq
#print axioms Curves.Modification.branchLength_weighted
#print axioms Curves.ConstantExtension.towerProjection_square
#print axioms Curves.ConstantExtension.tower_weighted_length
#print axioms Curves.ConstantExtension.stage_weighted_length
#print axioms Curves.HasPowers.residue_sep_degree
#print axioms Curves.HasPowers.insep_degree_lower
#print axioms Ramification.Curve.weighted_conductor_eq
#print axioms Ramification.Curve.weighted_conductor_lt
#print axioms Ramification.Curve.separable_of_conductor_lower
#print axioms Ramification.Curve.support_of_small_delta
#print axioms Ramification.Curve.recovery_bound_one
#print axioms Ramification.Curve.support_one
#print axioms Ramification.Curve.stableModel_one
#print axioms Ramification.Curve.recoveryData_one
#print axioms Ramification.Curve.stableModel_bivariate
#print axioms Ramification.Curve.stableModel_small_genus
#print axioms Ramification.Curve.theoremB_two_one
#print axioms Ramification.Curve.finite_recovery_one
#print axioms Ramification.Curve.geometricGenus_small

-- PowerSpan, PowerClasses, PowerProjection, PowerProducts, PowerTower, PowerResidue, StalkDefect, StalkProducts, PowerTensor, StalkPowers, TwistDefect, TwistDenominator, GeometricLifts
#print axioms Curves.PowerSpan.powers
#print axioms Curves.PowerSpan.Lifts
#print axioms Curves.PowerSpan.pow_mem
#print axioms Curves.PowerSpan.mul_mem
#print axioms Curves.PowerSpan.map_mem
#print axioms Curves.PowerSpan.lift_mem
#print axioms Curves.PowerSpan.pow_mem_mul
#print axioms Curves.PowerSpan.Independent
#print axioms Curves.PowerSpan.independent_iff
#print axioms Curves.PowerSpan.Independent.dual
#print axioms Curves.PowerSpan.Independent.pow
#print axioms Curves.PowerSpan.defect
#print axioms Curves.PowerSpan.independent_map
#print axioms Curves.PowerSpan.classes
#print axioms Curves.PowerSpan.project
#print axioms Curves.PowerSpan.project_mem
#print axioms Curves.PowerSpan.project_smul
#print axioms Curves.PowerSpan.project_coeff
#print axioms Curves.PowerSpan.project_relation
#print axioms Curves.PowerSpan.coeff_mem
#print axioms Curves.PowerSpan.sum_products
#print axioms Curves.PowerSpan.independent_products
#print axioms Curves.PowerSpan.product_mem_range
#print axioms Curves.PowerSpan.card_le_defect
#print axioms Curves.PowerSpan.lower_bound
#print axioms Curves.PowerSpan.upper_bound
#print axioms Curves.PowerSpan.span_step
#print axioms Curves.PowerSpan.zero_iff
#print axioms Curves.PowerSpan.zero_comp
#print axioms Curves.PowerSpan.iterate_span
#print axioms Curves.PowerSpan.separable_of_span
#print axioms Curves.PowerSpan.sep_iff_span
#print axioms Curves.PowerSpan.degree_growth
#print axioms Curves.PowerSpan.residue_span
#print axioms Curves.PowerSpan.stalkAlg_comp
#print axioms Curves.PowerSpan.localDefect
#print axioms Curves.PowerSpan.residue_growth
#print axioms Curves.PowerSpan.nonsep_source
#print axioms Curves.PowerSpan.upper_step
#print axioms Curves.PowerSpan.zero_step
#print axioms Curves.PowerSpan.stalk_finite
#print axioms Curves.PowerSpan.stalk_free
#print axioms Curves.PowerSpan.stalk_rank
#print axioms Curves.PowerSpan.comp_range
#print axioms Curves.PowerSpan.lower_step
#print axioms Curves.PowerSpan.tensor_pure
#print axioms Curves.PowerSpan.tensor_range
#print axioms Curves.PowerSpan.tensor_lift
#print axioms Curves.PowerSpan.tensor_lifts
#print axioms Curves.PowerSpan.defect_range
#print axioms Curves.PowerSpan.constants_powers
#print axioms Curves.PowerSpan.stalk_transport
#print axioms Curves.PowerSpan.stalk_power
#print axioms Curves.PowerSpan.composite_power
#print axioms Curves.PowerSpan.composite_injective
#print axioms Curves.PowerSpan.projection_image
#print axioms Curves.PowerSpan.twist_range
#print axioms Curves.PowerSpan.twist_defect
#print axioms Curves.PowerSpan.stalk_range
#print axioms Curves.PowerSpan.twist_finite
#print axioms Curves.PowerSpan.twist_delta
#print axioms Curves.PowerSpan.twist_denominator
#print axioms Curves.PowerSpan.geometric_lifts
#print axioms Curves.PowerSpan.geometric_lifts_prime
#print axioms Curves.PowerSpan.geometric_defect
#print axioms Curves.PowerSpan.geometric_defect_prime

-- PowerFactor, DefectStep, DefectGrowth, Stabilization, Bivariate, TheoremBTwo, FiniteTheoremB
#print axioms Curves.Cover.fieldDegree
#print axioms Curves.Cover.fieldDegree_comp
#print axioms Curves.Cover.FieldPowers.degree_le
#print axioms Curves.Cover.FieldPowers.degree_le_prime
#print axioms Curves.Cover.FieldPowers.factor_degree
#print axioms Curves.PowerSpan.lower_positive
#print axioms Curves.PowerSpan.lower_zero
#print axioms Curves.PowerSpan.defect_lower
#print axioms Curves.PowerSpan.defect_upper
#print axioms Curves.PowerSpan.residue_step
#print axioms Ramification.Curve.defect_tate
#print axioms Ramification.Curve.defect_prime
#print axioms Ramification.Curve.defect_growth
#print axioms Ramification.Curve.conductor_growth
#print axioms Ramification.Curve.separable_at_support
#print axioms Ramification.Curve.stabilization
#print axioms Ramification.Curve.stableModel_bound
#print axioms Ramification.Curve.genusDrop_stable
#print axioms Ramification.Curve.geometricGenus_stable
#print axioms Ramification.Curve.stableModel_genus_bound
#print axioms Ramification.Curve.separablePart
#print axioms Ramification.Curve.normalizationPart
#print axioms Ramification.Curve.bivariateLoss
#print axioms Ramification.Curve.bivariate_diagonal
#print axioms Ramification.Curve.separablePart_eq
#print axioms Ramification.Curve.bivariate_separable
#print axioms Ramification.Curve.stableModel_part
#print axioms Ramification.Curve.canonical_stableModel
#print axioms Ramification.Curve.recovery_bound
#print axioms Ramification.Curve.recovery_data
#print axioms Ramification.Curve.theoremB_two
#print axioms Ramification.Curve.theoremB_bivariate
#print axioms Ramification.Curve.corollary_geometric_genus
#print axioms Ramification.Curve.IsRecoveryCutoff
#print axioms Ramification.Curve.exists_cutoff
#print axioms Ramification.Curve.recoveryCutoff
#print axioms Ramification.Curve.recoveryCutoff_spec
#print axioms Ramification.Curve.theoremB_finite

-- DVRBasis, TameCoefficient, TameInversion, TamePolynomial, LinearPolynomial, TameRecovery, SmithConstant, CoverPolynomial
#print axioms Curves.DVRBasis.approximation
#print axioms Curves.DVRBasis.span_eq_top
#print axioms Curves.DVRBasis.residue_span
#print axioms Curves.DVRBasis.span_products
#print axioms Curves.DVRBasis.basis
#print axioms Ramification.Tame.binomials
#print axioms Ramification.Tame.binomials_cons
#print axioms Ramification.Tame.binomials_constant
#print axioms Ramification.Tame.first_coeff
#print axioms Ramification.Tame.first_expand
#print axioms Ramification.Tame.first_count
#print axioms Ramification.Tame.least_common
#print axioms Ramification.Tame.cancel_binomial
#print axioms Ramification.Tame.invert
#print axioms Ramification.Tame.binomials_add
#print axioms Ramification.Tame.binomials_ones
#print axioms Ramification.Tame.indices
#print axioms Ramification.Tame.factor
#print axioms Ramification.Tame.polynomial
#print axioms Ramification.Tame.factor_clear
#print axioms Ramification.Tame.polynomial_clear
#print axioms Ramification.Tame.pad
#print axioms Ramification.Tame.unpad
#print axioms Ramification.Tame.clear_expand
#print axioms Ramification.Tame.separate
#print axioms Ramification.LinearPolynomial
#print axioms Ramification.atExp_limit
#print axioms Ramification.LinearPolynomial.add
#print axioms Ramification.LinearPolynomial.compare
#print axioms Ramification.LinearPolynomial.slope_le
#print axioms Ramification.LinearPolynomial.unique
#print axioms Ramification.Tame.polynomial_constant
#print axioms Ramification.Tame.expand_constant
#print axioms Ramification.Tame.Presentation
#print axioms Ramification.Tame.Presentation.global
#print axioms Ramification.Tame.recover_indices
#print axioms Ramification.Tame.recover
#print axioms Ramification.Normalization.Parameter.polynomial_constant
#print axioms Ramification.Normalization.Parameter.factor_constant
#print axioms Ramification.Curve.localSmith_constant
#print axioms Ramification.Curve.normalizationPolynomial_constant
#print axioms Ramification.Curve.normalization_linear
#print axioms Ramification.Curve.coverLoss_parts
#print axioms Ramification.Curve.exponent_pos
#print axioms Ramification.Curve.inseparable_polynomial
#print axioms Ramification.Curve.cover_polynomial
#print axioms Ramification.Curve.tame_presentation

-- BranchTameness, TameCover, ColumnBasis, SharpColumns, TameColumns, TameBlocks, TameEmbedding, TameBranch, TameLocalLoss, TameIndices, TamePart, TameComparison
#print axioms Curves.Different.TameBranch
#print axioms Curves.Different.branchIndex_pos
#print axioms Curves.Different.tameBranch_iff
#print axioms Curves.Different.TameBranch.not_dvd
#print axioms Curves.Different.TameBranch.ramified_iff
#print axioms Curves.Cover.ramificationIndex
#print axioms Curves.Cover.TameAt
#print axioms Curves.Cover.IsTame
#print axioms Curves.Cover.ramificationIndex_pos
#print axioms Curves.Cover.tameAt_iff
#print axioms Curves.Cover.tameAt_not_dvd
#print axioms Curves.Cover.tameAt_ramified
#print axioms Ramification.DVR.scaled_det
#print axioms Ramification.DVR.scaled_unit
#print axioms Ramification.DVR.divided_basis
#print axioms Ramification.DVR.hilbert_of_columns
#print axioms Ramification.DVR.hilbert_of_sharp_divisibility
#print axioms Ramification.DVR.det_valuation
#print axioms Ramification.DVR.hilbert_of_twice_length
#print axioms Ramification.DVR.twice_sum_fin
#print axioms Ramification.DVR.twice_sum_blocks
#print axioms Ramification.DVR.sum_blocks
#print axioms Ramification.Dedekind.enat_index_cancel
#print axioms Ramification.Dedekind.uniformizer_order
#print axioms Ramification.Dedekind.uniformizer_dvd
#print axioms Ramification.Dedekind.column_divides
#print axioms Ramification.Dedekind.residue_basis
#print axioms Ramification.Dedekind.embedding_blocks
#print axioms Ramification.Tame.factor_eval
#print axioms Ramification.Tame.factor_pos
#print axioms Ramification.Tame.block_eval
#print axioms Ramification.Tame.block_one
#print axioms Ramification.Tame.block_rank
#print axioms Ramification.Tame.block_loss
#print axioms Ramification.Dedekind.tame_embedding
#print axioms Ramification.Dedekind.index_of_map_pow
#print axioms Ramification.Dedekind.tame_separable
#print axioms Ramification.Dedekind.branch_tame
#print axioms Ramification.Curve.tame_local_loss
#print axioms Ramification.count_copies
#print axioms Ramification.Curve.separableIndices
#print axioms Ramification.Curve.count_separableIndices
#print axioms Ramification.Curve.mem_separableIndices
#print axioms Ramification.Curve.indices_tame
#print axioms Ramification.Curve.separableIndices_loss
#print axioms Ramification.Curve.HasTameIndices
#print axioms Ramification.Curve.tame_of_separable
#print axioms Ramification.Curve.tame_of_factor
#print axioms Ramification.Curve.tame_part
#print axioms Ramification.Curve.presentation_of_tame
#print axioms Ramification.Curve.tame_indices_unique
#print axioms Ramification.Curve.HasInseparablePolynomial
#print axioms Ramification.Curve.presentation_with_linear
#print axioms Ramification.Curve.tame_compare
#print axioms Ramification.Curve.theoremC_of_geometric
#print axioms Ramification.Curve.tame_bivariate
#print axioms Ramification.Curve.tame_counts

-- GenericFiltration, GenericLayer, GenericInjection, NormalizedModule, LayerLattice, LayerSmith, LayerConstant, LayerLoss, LayerTerm, ModuleLayer, StalkLayer, TwistLayers, LayerCorrection, IntermediateEuler, GeneralLoss, TheoremC
#print axioms Curves.GenericFiltration.prime_eq
#print axioms Curves.GenericFiltration.radical_eq
#print axioms Curves.GenericFiltration.depth
#print axioms Curves.GenericFiltration.depth_spec
#print axioms Curves.GenericFiltration.contracted
#print axioms Curves.GenericFiltration.contracted_zero
#print axioms Curves.GenericFiltration.contracted_last
#print axioms Curves.GenericFiltration.contracted_anti
#print axioms Curves.GenericFiltration.contracted_mul
#print axioms Curves.GenericFiltration.contracted_one
#print axioms Curves.GenericFiltration.next
#print axioms Curves.GenericFiltration.finite_piece
#print axioms Curves.GenericFiltration.annihilates
#print axioms Curves.GenericFiltration.regular_of_power
#print axioms Curves.GenericFiltration.injective_of_regular
#print axioms Curves.GenericFiltration.contracted_one_eq
#print axioms Curves.ConstantExtension.generic_injective
#print axioms Curves.NormalizedModule.image
#print axioms Curves.NormalizedModule.generates
#print axioms Curves.NormalizedModule.finite
#print axioms Curves.NormalizedModule.free
#print axioms Curves.NormalizedModule.sourceSpan
#print axioms Curves.NormalizedModule.stable
#print axioms Curves.NormalizedModule.span_source
#print axioms Ramification.Normalization.Layer.conductor_smul
#print axioms Ramification.Normalization.Layer.towerB
#print axioms Ramification.Normalization.Layer.towerK
#print axioms Ramification.Normalization.Layer.lattice
#print axioms Ramification.Normalization.Layer.torsion
#print axioms Ramification.Normalization.Layer.free_rank
#print axioms Ramification.Normalization.Layer.truncated
#print axioms Ramification.Normalization.Layer.tail
#print axioms Ramification.Normalization.Layer.truncated_eq
#print axioms Ramification.Normalization.Layer.tail_eq
#print axioms Ramification.Normalization.Layer.polynomial
#print axioms Ramification.Normalization.Layer.coeff_eq
#print axioms Ramification.Normalization.Layer.polynomial_eq
#print axioms Ramification.Normalization.Layer.polynomial_one
#print axioms Ramification.DVR.Diagonal.exists_zero_of_not_le
#print axioms Ramification.Normalization.Layer.lattice_not_le
#print axioms Ramification.Normalization.Layer.polynomial_constant
#print axioms Ramification.Normalization.Layer.polynomial_one_pos
#print axioms Ramification.Normalization.Layer.factor_constant
#print axioms Ramification.Normalization.Layer.polynomial_derivative
#print axioms Ramification.Normalization.Layer.loss
#print axioms Ramification.Normalization.Layer.loss_apply
#print axioms Ramification.Normalization.Layer.loss_eq
#print axioms Ramification.Normalization.Layer.factor_loss
#print axioms Ramification.Normalization.Layer.weighted
#print axioms Ramification.Normalization.Layer.weighted_slope
#print axioms Ramification.LayerTerm.empty
#print axioms Ramification.LayerTerm.sum
#print axioms Ramification.LayerTerm.linear
#print axioms Ramification.LayerTerm.loss_zero
#print axioms Ramification.Normalization.Layer.factor_pos
#print axioms Ramification.Normalization.Layer.term
#print axioms Ramification.Normalization.Layer.term_eq
#print axioms Ramification.Normalization.Layer.full
#print axioms Ramification.Normalization.Layer.loss_of_full
#print axioms Ramification.Normalization.Layer.term_of_full
#print axioms Ramification.Normalization.moduleLayer
#print axioms Ramification.Normalization.moduleTerm
#print axioms Ramification.Normalization.moduleTerm_eq
#print axioms Ramification.Normalization.moduleTerm_of_full
#print axioms Ramification.Curve.stalkLayer
#print axioms Ramification.Curve.completedBase_full
#print axioms Ramification.Curve.stalkLayer_zero
#print axioms Ramification.Curve.globalLayer
#print axioms Ramification.Curve.globalLayer_loss
#print axioms Ramification.Curve.filtrationTerm
#print axioms Ramification.Curve.filtrationTerm_slope
#print axioms Ramification.Curve.filtrationTerm_loss
#print axioms Ramification.Curve.base_noetherian
#print axioms Ramification.Curve.filtration_end
#print axioms Ramification.Curve.filtration_start
#print axioms Ramification.Curve.constantLayers
#print axioms Ramification.Curve.twistLayers
#print axioms Ramification.Curve.twistLayers_linear
#print axioms Ramification.Curve.twistLayers_slope
#print axioms Ramification.LayerTerm.corrected
#print axioms Ramification.LayerTerm.corrected_zero
#print axioms Ramification.LayerTerm.corrected_slope
#print axioms Ramification.LayerTerm.corrected_linear
#print axioms Ramification.LayerTerm.corrected_sub
#print axioms Ramification.LayerTerm.corrected_polynomial
#print axioms Ramification.Curve.intermediateEuler
#print axioms Ramification.Curve.separablePart_slope
#print axioms Ramification.Curve.intermediateEuler_eq
#print axioms Ramification.Curve.insepExponent
#print axioms Ramification.Curve.insepExponent_spec
#print axioms Ramification.Curve.insepExponent_eq
#print axioms Ramification.Curve.insepExponent_pos
#print axioms Ramification.Curve.eulerDifference
#print axioms Ramification.Curve.inseparableLoss
#print axioms Ramification.Curve.generalLoss
#print axioms Ramification.Curve.inseparableLoss_separable
#print axioms Ramification.Curve.inseparableLoss_eq
#print axioms Ramification.Curve.inseparableLoss_slope
#print axioms Ramification.Curve.inseparableLoss_polynomial
#print axioms Ramification.Curve.general_riemannHurwitz
#print axioms Ramification.Curve.generalBivariate
#print axioms Ramification.Curve.generalBivariate_diagonal
#print axioms Ramification.Curve.generalLoss_separable
#print axioms Ramification.Curve.general_presentation
#print axioms Ramification.Curve.theoremC
#print axioms Ramification.Curve.theoremC_bivariate

-- PolynomialSlope, EmbeddingLimit, SeparableLimit, GeneralPolynomial, GeneralIndependence, GeneralResidue, GeneralCongruence
#print axioms Ramification.atExp_analytic
#print axioms Ramification.atExp_deriv
#print axioms Ramification.LinearPolynomial.formula
#print axioms Ramification.LinearPolynomial.analytic
#print axioms Ramification.LinearPolynomial.slope_limit
#print axioms Ramification.ZeroSlopeLimit
#print axioms Ramification.ZeroSlopeLimit.scale
#print axioms Ramification.DVR.Diagonal.zeroSlopeLimit
#print axioms Ramification.Dedekind.embedding_zeroSlopeLimit
#print axioms Ramification.Dedekind.separableLoss_zeroSlopeLimit
#print axioms Ramification.Dedekind.branchLoss_zeroSlopeLimit
#print axioms Ramification.Curve.separableLocalLoss_zeroSlopeLimit
#print axioms Ramification.Curve.separableLoss_zeroSlopeLimit
#print axioms Ramification.Curve.separablePart_properties
#print axioms Ramification.Curve.inseparableLoss_analytic
#print axioms Ramification.Curve.generalLoss_analytic
#print axioms Ramification.Curve.sourceTerm
#print axioms Ramification.Curve.linearCorrection
#print axioms Ramification.Curve.insepExponent_zero
#print axioms Ramification.Curve.inseparableLoss_source
#print axioms Ramification.Curve.general_polynomial
#print axioms Ramification.Curve.general_log_formula
#print axioms Ramification.Curve.general_slope_limit
#print axioms Ramification.Curve.general_sameOdd
#print axioms Ramification.Curve.general_correction_zero
#print axioms Ramification.Curve.same_exponent
#print axioms Ramification.Curve.inseparableLoss_sub
#print axioms Ramification.Curve.general_independence
#print axioms Ramification.LinearPolynomial.reverse
#print axioms Ramification.LinearPolynomial.opposite_limit
#print axioms Ramification.LinearPolynomial.residue
#print axioms Ramification.Curve.generalResidue
#print axioms Ramification.Curve.generalResidue_spec
#print axioms Ramification.Curve.generalResidue_eq
#print axioms Ramification.euler_modEq
#print axioms Ramification.Curve.tate_eulerDifference
#print axioms Ramification.Curve.corrected_residue
#print axioms Ramification.Curve.general_congruence
#print axioms Ramification.Curve.general_congruence_of_degree

-- ReducedPiece, RankOneLayer, ReducedLayer, NormalizationTarget, ReducedComparison, LossAgreement
#print axioms Curves.GenericFiltration.depth_one
#print axioms Curves.GenericFiltration.next_zero
#print axioms Curves.GenericFiltration.pieceZero
#print axioms Curves.NormalizedModule.scalarExtension
#print axioms Curves.NormalizedModule.torsion_zero
#print axioms Curves.NormalizedModule.rankOneEquiv
#print axioms Curves.NormalizedModule.rankOne_image
#print axioms Ramification.Normalization.Layer.map_lattice
#print axioms Ramification.Normalization.Layer.polynomial_rankOne
#print axioms Ramification.Normalization.Layer.loss_rankOne
#print axioms Ramification.Normalization.Layer.weighted_rankOne
#print axioms Ramification.Normalization.source_rankOne
#print axioms Ramification.Normalization.moduleTerm_rankOne
#print axioms Ramification.Curve.stalkLayer_reduced
#print axioms Ramification.Curve.globalLayer_reduced
#print axioms Ramification.Curve.filtrationTerm_reduced
#print axioms Ramification.Curve.filtrationTerm_colength
#print axioms Ramification.Curve.completedBase_post
#print axioms Ramification.Curve.powers_post
#print axioms Ramification.Curve.normalizationLocalLoss_post
#print axioms Ramification.Curve.normalizationLoss_post
#print axioms Ramification.Curve.normalizationLoss_models
#print axioms Ramification.Curve.constantLayers_reduced
#print axioms Ramification.Curve.constantLayers_colength
#print axioms Ramification.Curve.constantLayers_correction
#print axioms Ramification.Curve.twistLayers_reduced
#print axioms Ramification.Curve.twistLayers_correction
#print axioms Ramification.Curve.inseparableLoss_agrees
#print axioms Ramification.Curve.generalLoss_agrees
#print axioms Ramification.Curve.generalBivariate_agrees
#print axioms Ramification.Curve.linearCorrection_agrees
#print axioms Ramification.Curve.generalResidue_agrees

-- ReductionLift, TwistLift, GenericLength, ParameterField, ParameterPushout, ParameterImage, TensorLength, GenericPushout, TwistLength, TwistFactorization
#print axioms Curves.Cover.reductionLift
#print axioms Curves.Cover.reductionLift_comp
#print axioms Curves.Cover.reductionLift_finite
#print axioms Curves.Cover.reductionLift_surjective
#print axioms Curves.Cover.lift_modification
#print axioms Curves.Cover.lift_modification_unique
#print axioms Curves.Cover.reductionLift_over
#print axioms Curves.Cover.normalized_lift
#print axioms Curves.Cover.twist_surjective
#print axioms Curves.Cover.twist_map_unique
#print axioms Curves.Cover.exists_twist_lift
#print axioms Curves.GenericLength.length_over_quotient
#print axioms Curves.GenericLength.length_eq_of_rank
#print axioms Curves.GenericLength.length_eq_degree
#print axioms Curves.Cover.generic_surjective
#print axioms Curves.Cover.normalized_generic_surjective
#print axioms Curves.GenericLength.field_of_powers
#print axioms Curves.GenericLength.parameter_reduced
#print axioms Curves.GenericLength.parameter_field
#print axioms Curves.GenericLength.power_degree
#print axioms Curves.GenericLength.power_mem_parameter
#print axioms Curves.GenericLength.pushout_rank
#print axioms Curves.GenericLength.parameterMap
#print axioms Curves.GenericLength.parameter_left
#print axioms Curves.GenericLength.parameter_right
#print axioms Curves.GenericLength.parameter_pushout
#print axioms Curves.GenericLength.parameter_rank
#print axioms Curves.GenericLength.parameter_equiv
#print axioms Curves.GenericLength.parameter_apply
#print axioms Curves.GenericLength.parameter_mem
#print axioms Curves.GenericLength.parameter_generators
#print axioms Curves.GenericLength.parameter_degree
#print axioms Curves.GenericLength.length_of_composite
#print axioms Curves.GenericLength.tensor_length
#print axioms Curves.ConstantExtension.generic_map
#print axioms Curves.ConstantExtension.generic_scalar
#print axioms Curves.ConstantExtension.generic_constants
#print axioms Curves.ConstantExtension.generic_pushout
#print axioms Curves.Cover.twist_constants
#print axioms Curves.Cover.twist_powers
#print axioms Curves.Cover.twist_length
#print axioms Curves.Cover.twist_lift_unique
#print axioms Curves.Cover.twist_factorization

-- FiltrationLength, PieceRank, TwistRank
#print axioms Curves.GenericFiltration.generic_contracted
#print axioms Curves.GenericFiltration.generic_last
#print axioms Curves.GenericFiltration.length_step
#print axioms Curves.GenericFiltration.sum_piece_length
#print axioms Curves.GenericFiltration.generic_length
#print axioms Curves.GenericFiltration.maximal_annihilates
#print axioms Curves.GenericFiltration.fibreModule
#print axioms Curves.GenericFiltration.fibreTower
#print axioms Curves.GenericFiltration.pieceRank
#print axioms Curves.GenericFiltration.fibre_finite
#print axioms Curves.GenericFiltration.length_fibre
#print axioms Curves.GenericFiltration.sum_pieceRank
#print axioms Curves.GenericFiltration.strict_generic
#print axioms Curves.GenericFiltration.pieceRank_pos
#print axioms Curves.GenericFiltration.depth_pos
#print axioms Curves.GenericFiltration.depth_le_sum
#print axioms Curves.GenericFiltration.depth_le_length
#print axioms Curves.Cover.bundle_rank_sum
#print axioms Curves.Cover.twist_rank

-- ContractIdeal, SheafFiltration, IdealLayer, IdealStalk, LayerStalk
#print axioms Curves.GenericFiltration.sections
#print axioms Curves.GenericFiltration.sections_eq
#print axioms Curves.GenericFiltration.sections_basic
#print axioms Curves.GenericFiltration.contract
#print axioms Curves.GenericFiltration.stalk_contract
#print axioms Curves.GenericFiltration.filtration
#print axioms Curves.GenericFiltration.filtration_stalk
#print axioms Curves.GenericFiltration.filtration_zero
#print axioms Curves.GenericFiltration.filtration_anti
#print axioms Curves.GenericFiltration.filtration_mul
#print axioms Curves.GenericFiltration.filtration_one
#print axioms Curves.GenericFiltration.filtration_strict
#print axioms Curves.GenericFiltration.filtration_last
#print axioms Curves.GenericFiltration.idealInclusion
#print axioms Curves.GenericFiltration.idealInclusion_ι
#print axioms Curves.GenericFiltration.ideal_finite
#print axioms Curves.GenericFiltration.quotient_coherent
#print axioms Curves.GenericFiltration.layer_coherent
#print axioms Curves.GenericFiltration.idealGerm
#print axioms Curves.GenericFiltration.idealGerm_apply
#print axioms Curves.GenericFiltration.idealGerm_injective
#print axioms Curves.GenericFiltration.idealGerm_range
#print axioms Curves.GenericFiltration.idealStalk
#print axioms Curves.GenericFiltration.idealGerm_inclusion
#print axioms Curves.GenericFiltration.filtrationStalk
#print axioms Curves.GenericFiltration.filtrationStalk_val
#print axioms Curves.GenericFiltration.map_inclusion_range
#print axioms Curves.GenericFiltration.layerStalk
#print axioms Curves.GenericFiltration.layer_annihilated
#print axioms Curves.GenericFiltration.layer_generic_length

-- LayerDescent, ConstantCohomology, FiltrationEuler, ConstantLayers
#print axioms Curves.GenericFiltration.annihilator_of_stalk
#print axioms Curves.GenericFiltration.descent_of_stalk
#print axioms Curves.GenericFiltration.layer_descent
#print axioms Curves.GenericFiltration.layerIso
#print axioms Curves.GenericFiltration.reducedLayer_coherent
#print axioms Curves.ConstantExtension.finite_parameter
#print axioms Curves.ConstantExtension.lineIso
#print axioms Curves.ConstantExtension.lineIso_over
#print axioms Curves.ConstantExtension.finite_parameter_base
#print axioms Curves.ConstantExtension.finite_cohomology
#print axioms Curves.GenericFiltration.euler_zero
#print axioms Curves.GenericFiltration.euler_layer
#print axioms Curves.GenericFiltration.euler_step
#print axioms Curves.GenericFiltration.euler_partial
#print axioms Curves.GenericFiltration.euler_sum
#print axioms Curves.ConstantExtension.finite_ideal_cohomology
#print axioms Curves.ConstantExtension.finite_layer_cohomology
#print axioms Curves.ConstantExtension.finite_reduced_cohomology
#print axioms Curves.ConstantExtension.filtration_vanishes
#print axioms Curves.ConstantExtension.euler_layers

-- LayerRegular, SingletonModule, ReducedStalk, ReducedRank
#print axioms Curves.GenericFiltration.unit_toGeneric
#print axioms Curves.GenericFiltration.mul_mem_contracted
#print axioms Curves.GenericFiltration.piece_smul_zero
#print axioms Curves.GenericFiltration.piece_regular
#print axioms Curves.GenericFiltration.layer_regular
#print axioms Curves.Modification.moduleGerm
#print axioms Curves.Modification.moduleGerm_germ
#print axioms Curves.Modification.directStalk_scalar
#print axioms Curves.Modification.moduleGerm_bijective
#print axioms Curves.Modification.directStalk
#print axioms Curves.GenericFiltration.stalk_inverse
#print axioms Curves.GenericFiltration.stalkEquiv
#print axioms Curves.GenericFiltration.reducedStalk
#print axioms Curves.GenericFiltration.reduced_regular
#print axioms Curves.GenericFiltration.reduced_torsionFree
#print axioms Curves.GenericFiltration.reduced_length
#print axioms Curves.GenericFiltration.reduced_finite
#print axioms Curves.GenericFiltration.layerRank_eq
#print axioms Curves.GenericFiltration.layerRank_pos
#print axioms Curves.GenericFiltration.sum_layerRank
#print axioms Curves.projective_sections

-- GenericRestriction, TorsionQuotient, TorsionBundle, TorsionStalk
#print axioms Curves.TorsionFreeQuotient.restriction
#print axioms Curves.TorsionFreeQuotient.generic_fraction
#print axioms Curves.TorsionFreeQuotient.generic_affine
#print axioms Curves.TorsionFreeQuotient.restriction_zero_iff
#print axioms Curves.TorsionFreeQuotient.target_quasicoherent
#print axioms Curves.TorsionFreeQuotient.quotient_quasicoherent
#print axioms Curves.TorsionFreeQuotient.projection_surjective
#print axioms Curves.TorsionFreeQuotient.projection_zero_iff
#print axioms Curves.TorsionFreeQuotient.sections_regular
#print axioms Curves.TorsionFreeQuotient.sections_torsionFree
#print axioms Curves.TorsionFreeQuotient.locallyFree
#print axioms Curves.TorsionFreeQuotient.bundle
#print axioms Curves.TorsionFreeQuotient.projection_stalk_surjective
#print axioms Curves.TorsionFreeQuotient.projection_stalk_torsion
#print axioms Curves.TorsionFreeQuotient.projection_kernel
#print axioms Curves.TorsionFreeQuotient.bundleStalk
#print axioms Curves.TorsionFreeQuotient.bundleStalk_projection
#print axioms Curves.TorsionFreeQuotient.genericEquiv
#print axioms Curves.TorsionFreeQuotient.bundle_rank

-- PullbackStalk, HullStalk, HullRank
#print axioms Curves.pullGerm
#print axioms Curves.pullGerm_germ
#print axioms Curves.pullSections_base
#print axioms Curves.pullTower
#print axioms Curves.pullGerm_base_affine
#print axioms Curves.pullGerm_base
#print axioms Curves.pullStalkEquiv
#print axioms Curves.pullStalkEquiv_apply
#print axioms Curves.NormalizedModule.map_torsion
#print axioms Curves.NormalizedModule.transport
#print axioms Curves.NormalizedModule.transport_mk
#print axioms Curves.NormalizedModule.hullStalk
#print axioms Curves.NormalizedModule.hullStalk_image
#print axioms Curves.NormalizedModule.finite_stalk
#print axioms Curves.NormalizedModule.generic_base_rank
#print axioms Curves.NormalizedModule.pull_rank
#print axioms Curves.NormalizedModule.normalized_rank
#print axioms Curves.NormalizedModule.normalized_layer_rank

-- HullMap, TorsionMono, GenericModification, NormalizationMono, CokernelEuler, DirectEuler, HullEuler
#print axioms Curves.NormalizedModule.imageLinear
#print axioms Curves.NormalizedModule.imageLinear_apply
#print axioms Curves.NormalizedModule.normalize
#print axioms Curves.NormalizedModule.normalize_apply
#print axioms Curves.NormalizedModule.normalize_image
#print axioms Curves.NormalizedModule.directHull
#print axioms Curves.NormalizedModule.directHull_comp
#print axioms Curves.NormalizedModule.defectEquiv
#print axioms Curves.regular_sections
#print axioms Curves.torsionFree_germ
#print axioms Curves.torsionFree_generic
#print axioms Curves.mono_of_generic
#print axioms Curves.NormalizedModule.generic_stalk_iso
#print axioms Curves.NormalizedModule.base_bijective
#print axioms Curves.NormalizedModule.pullGerm_bijective
#print axioms Curves.NormalizedModule.projection_bijective
#print axioms Curves.NormalizedModule.normalize_bijective
#print axioms Curves.NormalizedModule.normalize_mono
#print axioms Curves.NormalizedModule.defect_generic_zero
#print axioms Curves.cokernel_support
#print axioms Curves.euler_cokernel_of_finite
#print axioms Curves.euler_sub_eq_colength
#print axioms Curves.direct_cohomology
#print axioms Curves.direct_vanish
#print axioms Curves.direct_euler
#print axioms Curves.NormalizedModule.direct_coherent
#print axioms Curves.NormalizedModule.defect_support
#print axioms Curves.NormalizedModule.finite_defect
#print axioms Curves.NormalizedModule.colength
#print axioms Curves.NormalizedModule.colength_support
#print axioms Curves.NormalizedModule.euler_normalize

-- CompletionScalar, HullLift, HullChange, CokernelChange, HullCompletion, CompletedHullStalk
#print axioms Curves.Modification.completion_mul
#print axioms Curves.Modification.smul_of_eq_map
#print axioms Curves.Modification.completionEquiv_smul
#print axioms Curves.Modification.completed_lift
#print axioms Curves.Modification.completed_pushout
#print axioms Curves.NormalizedModule.hull_ext
#print axioms Curves.NormalizedModule.lift
#print axioms Curves.NormalizedModule.lift_image
#print axioms Curves.NormalizedModule.lift_unique
#print axioms Curves.NormalizedModule.lift_imageLinear
#print axioms Curves.NormalizedModule.transition
#print axioms Curves.NormalizedModule.transition_image
#print axioms Curves.NormalizedModule.backward
#print axioms Curves.NormalizedModule.backward_image
#print axioms Curves.NormalizedModule.backward_transition
#print axioms Curves.NormalizedModule.transition_baseChange
#print axioms Curves.Modification.cokernelChange
#print axioms Curves.Modification.cokernel_baseChange
#print axioms Curves.Modification.restrict_baseChange
#print axioms Curves.Modification.finiteLengthTensor
#print axioms Curves.Modification.completedCokernel
#print axioms Curves.NormalizedModule.span_completed
#print axioms Curves.NormalizedModule.completedTransition
#print axioms Curves.NormalizedModule.extendedRange_eq
#print axioms Curves.NormalizedModule.completedTransition_baseChange
#print axioms Curves.NormalizedModule.defectCompletionEquiv
#print axioms Curves.NormalizedModule.stalkDefectEquiv
#print axioms Curves.NormalizedModule.completedDefectEquiv
#print axioms Curves.NormalizedModule.finite_completedDefect
#print axioms Curves.NormalizedModule.colength_completed
#print axioms Curves.NormalizedModule.euler_completed

-- HullDescent, BundleSum, DirectDegree, LayerColength, LayerEuler, LayerBundle, LayerDegree
#print axioms Curves.NormalizedModule.descend
#print axioms Curves.NormalizedModule.descend_image
#print axioms Curves.NormalizedModule.ascend
#print axioms Curves.NormalizedModule.ascend_image
#print axioms Curves.NormalizedModule.descendEquiv
#print axioms Curves.NormalizedModule.descendEquiv_image
#print axioms Curves.NormalizedModule.descend_range
#print axioms Curves.NormalizedModule.descend_span
#print axioms Curves.NormalizedModule.descend_sourceSpan
#print axioms Curves.NormalizedModule.descendQuotient
#print axioms Curves.BundleSum.partialSum
#print axioms Curves.BundleSum.partial_rank
#print axioms Curves.BundleSum.total
#print axioms Curves.BundleSum.degree
#print axioms Curves.BundleSum.euler
#print axioms Curves.Cover.directFixed
#print axioms Curves.Cover.directFixed_euler
#print axioms Curves.Cover.directFixed_degree
#print axioms Curves.Cover.degree_difference
#print axioms Curves.Cover.degree_difference_layers
#print axioms Ramification.LayerTerm.colength_zero
#print axioms Ramification.Normalization.moduleTerm_colength
#print axioms Ramification.Curve.stalkLayer_colength
#print axioms Ramification.Curve.stalkLayer_colength_zero
#print axioms Ramification.Curve.globalLayer_colength
#print axioms Ramification.Curve.pieceDefectEquiv
#print axioms Ramification.Curve.stalkLayer_completed
#print axioms Ramification.Curve.normalizedLayer
#print axioms Ramification.Curve.globalLayer_euler
#print axioms Ramification.Curve.filtrationTerm_euler
#print axioms Ramification.Curve.fixedLayer
#print axioms Ramification.Curve.layerBundle
#print axioms Ramification.Curve.layerBundle_euler
#print axioms Ramification.Curve.layerBundle_colength
#print axioms Ramification.Curve.layerBundle_rank
#print axioms Ramification.Curve.extensionTerm
#print axioms Ramification.Curve.extensionTerm_colength
#print axioms Ramification.Curve.layerDegree
#print axioms Ramification.Curve.layerDegree_eq
#print axioms Ramification.Curve.extensionTerm_corrected

-- TwistDegree, GeneralDegree
#print axioms Ramification.Curve.twistCorrection
#print axioms Ramification.Curve.RealizesDegree
#print axioms Ramification.Curve.realizes_twistCorrection
#print axioms Ramification.Curve.RealizesDegree.eq
#print axioms Ramification.Curve.unique_degree
#print axioms Ramification.Curve.linearCorrection_separable
#print axioms Ramification.Curve.linearCorrection_twist
#print axioms Ramification.Curve.linearCorrection_realized
#print axioms Ramification.Curve.linearCorrection_iff
#print axioms Ramification.Curve.generalLoss_degree

-- TopExterior, ExteriorLength, ExteriorSections, ExteriorStalk, ExteriorEuler, FreeRestriction, DeterminantDegree, DeterminantLine, ReducedTwistMap, LayerDeterminant, ReducedDegree
#print axioms Curves.TopExterior.wedge_basis
#print axioms Curves.TopExterior.coord
#print axioms Curves.TopExterior.coord_wedge
#print axioms Curves.TopExterior.coord_symm
#print axioms Curves.TopExterior.coord_map
#print axioms Curves.TopExterior.map_comparison
#print axioms Curves.TopExterior.det_ne
#print axioms Curves.TopExterior.map_injective_of_basis
#print axioms Curves.TopExterior.length_of_basis
#print axioms Curves.TopExterior.injective_length
#print axioms Curves.Exterior.unit_bijective
#print axioms Curves.Exterior.sectionIso
#print axioms Curves.Exterior.sectionEquiv
#print axioms Curves.Exterior.section_map_wedge
#print axioms Curves.Exterior.sections
#print axioms Curves.Exterior.powerMap
#print axioms Curves.Exterior.section_map
#print axioms Curves.Exterior.stalkEquiv
#print axioms Curves.Exterior.stalkEquiv_germ
#print axioms Curves.Exterior.stalkEquiv_wedge
#print axioms Curves.Exterior.stalk_sections
#print axioms Curves.Exterior.stalk_naturality
#print axioms Curves.Exterior.topBundle
#print axioms Curves.Exterior.topBundle_rank
#print axioms Curves.Exterior.top_stalk
#print axioms Curves.Exterior.top_mono
#print axioms Curves.Exterior.euler_difference
#print axioms Curves.restrictFreeIso
#print axioms Curves.determinant_difference
#print axioms Curves.common_free
#print axioms Curves.determinant_free
#print axioms Curves.determinant_degree
#print axioms Curves.differenceLine
#print axioms Curves.differenceLine_class
#print axioms Curves.differenceLine_degree
#print axioms Curves.determinantLine
#print axioms Curves.determinantLine_degree
#print axioms Curves.Cover.field_iso_of_degree_one
#print axioms Curves.Cover.modification_of_degree_one
#print axioms Curves.Cover.generic_length_one
#print axioms Curves.Cover.reduced_twist_modification
#print axioms Curves.Cover.reduced_twist_spec
#print axioms Ramification.Curve.layerLine
#print axioms Ramification.Curve.layerLine_degree
#print axioms Ramification.Curve.layerLine_euler
#print axioms Ramification.Curve.determinantLoss
#print axioms Ramification.Curve.determinantLoss_eq
#print axioms Ramification.Curve.determinantLoss_slope
#print axioms Ramification.Curve.reduced_loss_eq
#print axioms Ramification.Curve.reduced_tensor
#print axioms Ramification.Curve.reduced_correction
#print axioms Ramification.Curve.reduced_inseparableLoss
#print axioms Ramification.Curve.inseparableLoss_factor_slope

-- TheoremSixOne
#print axioms Ramification.Curve.FactorPrescription
#print axioms Ramification.Curve.factorPrescription_iff
#print axioms Ramification.Curve.IntrinsicLoss
#print axioms Ramification.Curve.intrinsicLoss_iff
#print axioms Ramification.Curve.ReducedAgreement
#print axioms Ramification.Curve.theoremSixOne

-- CenteredZeros, DedekindZeros, TanhSigns, LogCosh, GeometricLog, BlockSigns, BlockSum, BlockPolynomial, WeightedRank
#print axioms Ramification.RationalPeriod
#print axioms Ramification.period_of_pow
#print axioms Ramification.RationalPeriod.re_zero
#print axioms Ramification.centered_polynomial
#print axioms Ramification.centered_zero_iff
#print axioms Ramification.centered_zero_period
#print axioms Ramification.Dedekind.SimpleOrSeparable
#print axioms Ramification.Dedekind.generator
#print axioms Ramification.Dedekind.Formula.period
#print axioms Ramification.Dedekind.embedding_period
#print axioms Ramification.Dedekind.weighted_rank_zeros
#print axioms Ramification.EvenSigns.smooth_tanh
#print axioms Ramification.EvenSigns.deriv_tanh
#print axioms Ramification.EvenSigns.tanh_even
#print axioms Ramification.EvenSigns.tanh_one
#print axioms Ramification.EvenSigns.tanh_recurrence
#print axioms Ramification.EvenSigns.odd_term
#print axioms Ramification.EvenSigns.tanh_sign
#print axioms Ramification.EvenSigns.logCosh
#print axioms Ramification.EvenSigns.logCosh_deriv
#print axioms Ramification.EvenSigns.logCosh_sign
#print axioms Ramification.EvenSigns.geometric
#print axioms Ramification.EvenSigns.block
#print axioms Ramification.EvenSigns.geometric_pos
#print axioms Ramification.EvenSigns.smooth_block
#print axioms Ramification.EvenSigns.geometric_double
#print axioms Ramification.EvenSigns.block_double
#print axioms Ramification.EvenSigns.block_two
#print axioms Ramification.EvenSigns.smooth_scaled
#print axioms Ramification.EvenSigns.scaled_deriv
#print axioms Ramification.EvenSigns.doubling_deriv
#print axioms Ramification.EvenSigns.two_sign
#print axioms Ramification.EvenSigns.block_sign
#print axioms Ramification.EvenSigns.scaled_sign
#print axioms Ramification.EvenSigns.geometric_zero
#print axioms Ramification.EvenSigns.scale_zero
#print axioms Ramification.EvenSigns.one_zero
#print axioms Ramification.EvenSigns.strict_or_zero
#print axioms Ramification.EvenSigns.sum_sign
#print axioms Ramification.EvenSigns.eval_block
#print axioms Ramification.EvenSigns.weighted_product
#print axioms Ramification.EvenSigns.positive_rank
#print axioms Ramification.EvenSigns.loss_sum
#print axioms Ramification.EvenSigns.loss_sign
#print axioms Ramification.Dedekind.embedding_sign
#print axioms Ramification.Dedekind.embedding_odd
#print axioms Ramification.Dedekind.WeightedRankStatement
#print axioms Ramification.Dedekind.weighted_rank
#print axioms Ramification.Dedekind.theoremTwoSix

-- JumpRecovery, CountRecovery, LowerIndex, LowerOrders, GroupRecovery
#print axioms Ramification.Dedekind.jump_strict
#print axioms Ramification.Dedekind.jump_injective
#print axioms Ramification.Dedekind.Ordering.monotone
#print axioms Ramification.Dedekind.Ordering.jump_eq
#print axioms Ramification.Dedekind.count_eq_of_orders
#print axioms Ramification.Dedekind.sum_coeff_lt
#print axioms Ramification.Dedekind.sorted_lt
#print axioms Ramification.Dedekind.Formula.order_lt
#print axioms Ramification.Dedekind.Formula.card_eq
#print axioms Ramification.Dedekind.Formula.order_eq
#print axioms Ramification.Dedekind.Formula.count_eq
#print axioms Ramification.Dedekind.index_of_fibers
#print axioms Ramification.Dedekind.orbit_reduction
#print axioms Ramification.Dedekind.orbit_count
#print axioms Ramification.Dedekind.orbit_card
#print axioms Ramification.Dedekind.count_precomp
#print axioms Ramification.Dedekind.lowerOrder
#print axioms Ramification.Dedekind.rankPolynomial
#print axioms Ramification.Dedekind.total_generator
#print axioms Ramification.Dedekind.count_order
#print axioms Ramification.Dedekind.rankPolynomial_eval_one
#print axioms Ramification.Dedekind.lowerOrder_eq_div
#print axioms Ramification.Dedekind.recover_lowerOrder
#print axioms Ramification.Dedekind.recover_simple
#print axioms Ramification.Dedekind.recover_total
#print axioms Ramification.Dedekind.corollaryTwoSeven

-- Jets, Moments, ShiftedSum, FiniteQuotient, FiniteModulus
#print axioms Ramification.SameJet
#print axioms Ramification.SameJet.mul
#print axioms Ramification.SameJet.exp
#print axioms Ramification.oddExponent
#print axioms Ramification.analytic_oddExponent
#print axioms Ramification.oddExponent_jet
#print axioms Ramification.oddQuotient_jet
#print axioms Ramification.moments_test
#print axioms Ramification.expSum
#print axioms Ramification.expSum_deriv
#print axioms Ramification.expSum_iter
#print axioms Ramification.expSum_zero
#print axioms Ramification.expSum_analytic
#print axioms Ramification.expSum_eq
#print axioms Ramification.shiftedSum
#print axioms Ramification.shiftedSum_eq
#print axioms Ramification.shiftedSum_compare
#print axioms Ramification.analytic_atExp_mul
#print axioms Ramification.shiftedSum_cross
#print axioms Ramification.analytic_oddQuotient
#print axioms Ramification.sameHigherOdd_of_quotient
#print axioms Ramification.PresentsOdd
#print axioms Ramification.PresentsOdd.cancel
#print axioms Ramification.finite_odd_recovery
#print axioms Ramification.Curve.conductorSum_le
#print axioms Ramification.Curve.normalization_presents
#print axioms Ramification.Curve.cover_presents
#print axioms Ramification.Curve.cover_finite_odd
#print axioms Ramification.Curve.corollaryFourThree

-- EvenFactors, CircleFactors, CircleLoss, CircleBranch, CircleCover, EvenData, EvenSeparation, EvenRecovery, CorollaryFiveFour and compatibility aliases
#print axioms Ramification.symmetricProduct
#print axioms Ramification.symmetric_expand
#print axioms Ramification.symmetric_witness
#print axioms Ramification.symmetric_cancel
#print axioms Ramification.symmetric_recover
#print axioms Ramification.CircleRoots
#print axioms Ramification.CircleRoots.mul
#print axioms Ramification.aeval_reverse_zero
#print axioms Ramification.CircleRoots.reverse
#print axioms Ramification.circle_reverse
#print axioms Ramification.circle_coprime
#print axioms Ramification.CircleRoots.expand
#print axioms Ramification.CircleRoots.constant
#print axioms Ramification.CircleLoss
#print axioms Ramification.CircleLoss.common
#print axioms Ramification.CircleLoss.add
#print axioms Ramification.circle_zero
#print axioms Ramification.Dedekind.circle_smith
#print axioms Ramification.Dedekind.circle_embedding
#print axioms Ramification.Dedekind.CompleteSimple
#print axioms Ramification.Dedekind.circle_separable
#print axioms Ramification.Dedekind.SimpleBranch
#print axioms Ramification.Dedekind.circle_branch
#print axioms Ramification.CircleLoss.nat_mul
#print axioms Ramification.circle_weighted_sum
#print axioms Ramification.Curve.SimpleAt
#print axioms Ramification.Curve.circle_local
#print axioms Ramification.Curve.circle_separable
#print axioms Ramification.Curve.SimpleFactor
#print axioms Ramification.Curve.circle_part
#print axioms Ramification.SameEven
#print axioms Ramification.evenSum
#print axioms Ramification.evenSum_deriv
#print axioms Ramification.SameEven.sum_eq
#print axioms Ramification.symmetric_linear
#print axioms Ramification.polynomial_zero
#print axioms Ramification.SameEven.polynomial
#print axioms Ramification.symmetric_mul
#print axioms Ramification.symmetric_one
#print axioms Ramification.symmetric_separate
#print axioms Ramification.GeometricFactors.product
#print axioms Ramification.GeometricFactors.even_part
#print axioms Ramification.GeometricFactors.zero
#print axioms Ramification.linear_even_odd
#print axioms Ramification.circle_linear_eq
#print axioms Ramification.GeometricFactors.even_recover
#print axioms Ramification.HasBranchData.even
#print axioms Ramification.Curve.even_branch_data
#print axioms Ramification.Curve.circle_remainder
#print axioms Ramification.Curve.coverLoss_of_even
#print axioms Ramification.Curve.corollaryFiveFour
#print axioms Ramification.Curve.corollaryFiveThree
#print axioms Ramification.Curve.corollaryFiveTwo

-- PrincipalUnits, ArtinSchreier, SingleBreak, InversePole, PoleParameter, PoleDegree, PoleConjugates, PoleLoss
#print axioms Curves.PrincipalUnits.sum_unit
#print axioms Curves.PrincipalUnits.power_order
#print axioms Curves.PrincipalUnits.residue_one
#print axioms Curves.PrincipalUnits.ratio_order
#print axioms Curves.PrincipalUnits.difference_order
#print axioms Curves.ArtinSchreier.monic
#print axioms Curves.ArtinSchreier.separable
#print axioms TauCeti.ArtinSchreier.splits
#print axioms Curves.ArtinSchreier.degree_le
#print axioms TauCeti.ArtinSchreier.isGalois
#print axioms Ramification.Dedekind.count_single
#print axioms Ramification.Dedekind.count_full
#print axioms Ramification.Dedekind.smith_single
#print axioms Ramification.Dedekind.Formula.single
#print axioms Ramification.Dedekind.single_loss
#print axioms Ramification.ArtinSchreier.InverseRoot
#print axioms Ramification.ArtinSchreier.InverseRoot.ne_zero
#print axioms Ramification.ArtinSchreier.InverseRoot.difference
#print axioms Ramification.ArtinSchreier.InverseRoot.unit
#print axioms Ramification.ArtinSchreier.InverseRoot.order
#print axioms Ramification.ArtinSchreier.InverseRoot.distance
#print axioms Ramification.ArtinSchreier.inverse_exponent
#print axioms Ramification.ArtinSchreier.parameter_order
#print axioms Ramification.ArtinSchreier.parameter_exists
#print axioms Ramification.ArtinSchreier.residue_exponent
#print axioms Ramification.ArtinSchreier.parameter_distance
#print axioms Ramification.ArtinSchreier.index_dvd
#print axioms Ramification.ArtinSchreier.pole_degree
#print axioms Ramification.ArtinSchreier.pole_order
#print axioms Ramification.ArtinSchreier.pole_generator
#print axioms Ramification.ArtinSchreier.pole_parameter
#print axioms Ramification.ArtinSchreier.InverseRoot.map
#print axioms Ramification.ArtinSchreier.conjugate_ne
#print axioms Ramification.ArtinSchreier.pole_conjugates
#print axioms Ramification.ArtinSchreier.self_index
#print axioms Ramification.ArtinSchreier.inverse_loss
#print axioms Ramification.ArtinSchreier.inverse_equation
#print axioms Ramification.ArtinSchreier.inverse_integral
#print axioms Ramification.ArtinSchreier.pole_inverse
#print axioms Ramification.ArtinSchreier.pole_galois
#print axioms Ramification.ArtinSchreier.lemmaFourSixOne

-- CuspOrders, CuspSpan, UniformizerBasis, CuspDiagonal, CuspPolynomial, CuspLoss, MatchingFactors
#print axioms Curves.Cusp.order
#print axioms Curves.Cusp.Admissible
#print axioms Curves.Cusp.order_eq
#print axioms Curves.Cusp.mod_add
#print axioms Curves.Cusp.admissible_order
#print axioms Curves.Cusp.Admissible.add
#print axioms Curves.Cusp.Admissible.decompose
#print axioms Curves.Cusp.ring
#print axioms Curves.Cusp.lattice
#print axioms Curves.Cusp.monomial_mem
#print axioms Curves.Cusp.admissible_mem
#print axioms Curves.Cusp.stabilize
#print axioms Curves.Cusp.lattice_eq
#print axioms Curves.Cusp.diagonal_span
#print axioms Curves.DVRBasis.span_powers
#print axioms Curves.DVRBasis.powers_span
#print axioms Curves.DVRBasis.powers_basis
#print axioms Curves.DVRBasis.residue_surjective_of_rank_one
#print axioms Curves.DVRBasis.powers_of_rank_one
#print axioms Ramification.DVR.diagonal_span
#print axioms Ramification.Cusp.ambient
#print axioms Ramification.Cusp.diagonal
#print axioms Ramification.Cusp.colength
#print axioms Ramification.Cusp.finite
#print axioms Ramification.Cusp.sum_mod
#print axioms Ramification.Cusp.algebra
#print axioms Ramification.Cusp.parameter
#print axioms Ramification.Cusp.finite_algebra
#print axioms Ramification.Cusp.polynomial
#print axioms Ramification.Cusp.polynomial_eval
#print axioms Ramification.Cusp.factor
#print axioms Ramification.Cusp.algebra_eq
#print axioms Ramification.Cusp.intrinsic
#print axioms Ramification.Cusp.completed
#print axioms Ramification.Cusp.expand_mem
#print axioms Ramification.Cusp.eval_intrinsic
#print axioms Ramification.Cusp.powers
#print axioms Ramification.Cusp.lemmaFourSixTwo
#print axioms Ramification.Cusp.pole_prime_to_char
#print axioms Ramification.Cusp.matching

-- ModelDegrees, LineCover, RadicalDegree, PoleAtInfinity, RadicalTower, CuspDelta, SharpCoordinates, SharpTower, SharpFields, SharpModels
#print axioms Curves.Cover.baseEquiv
#print axioms Curves.Cover.extensionEquiv
#print axioms Curves.Cover.model_degree
#print axioms Curves.Cover.model_sep_degree
#print axioms Curves.Cover.model_insep_degree
#print axioms Curves.Cover.parameter_transcendental
#print axioms Curves.Cover.lineModel_regular
#print axioms Curves.Cover.lineEquiv
#print axioms Curves.Cover.line_pullback
#print axioms Curves.Cover.line_degrees
#print axioms Curves.Cover.line_cover_properties
#print axioms Curves.Radical.integral
#print axioms Curves.Radical.pure
#print axioms Curves.Radical.exact_height
#print axioms Curves.Radical.minpoly_eq
#print axioms Curves.Radical.irreducible
#print axioms Curves.Infinity.degree_pow
#print axioms Curves.Infinity.dominant_add
#print axioms Curves.Infinity.not_power
#print axioms Curves.Infinity.not_artin_schreier
#print axioms Curves.Infinity.irreducible
#print axioms Curves.Radical.persists
#print axioms Curves.Radical.pure_top
#print axioms Curves.Radical.degree
#print axioms Curves.Radical.degrees
#print axioms Curves.Radical.root_data
#print axioms Ramification.Cusp.geometric_reflect
#print axioms Ramification.Cusp.cuspLoss
#print axioms Ramification.Cusp.cusp_factor
#print axioms Ramification.Cusp.functional
#print axioms Ramification.Cusp.odd
#print axioms Ramification.Cusp.delta
#print axioms Ramification.Sharp.coordinate_transcendental
#print axioms Ramification.Sharp.coordinate_generates
#print axioms Ramification.Sharp.coordinate_equiv
#print axioms Ramification.Sharp.degree_radicand
#print axioms Ramification.Sharp.radicand_not_power
#print axioms Ramification.Sharp.artin_field
#print axioms Ramification.Sharp.two_pole_degree
#print axioms Ramification.Sharp.parameter_not_power
#print axioms Ramification.Sharp.radical_field
#print axioms Ramification.Sharp.tower_generators
#print axioms Ramification.Sharp.First
#print axioms Ramification.Sharp.Second
#print axioms Ramification.Sharp.first_coordinates
#print axioms Ramification.Sharp.frobenius_lift
#print axioms Ramification.Sharp.second_coordinates
#print axioms Ramification.Sharp.first_source
#print axioms Ramification.Sharp.second_source
#print axioms Ramification.Sharp.Source.properties
#print axioms Ramification.Sharp.Source.degrees

-- RationalGenerators, RationalPresentation, PrimeConstants, LineGenus, GenericIntegral, SharpGenerators, SharpPresentation, SharpPoles, SharpGenus, SharpCurveGenus, SharpRegular, SharpIntegral, SharpFirst
#print axioms Curves.rational_mem
#print axioms Curves.rational_generators
#print axioms Curves.rational_presentation
#print axioms Curves.prime_constants
#print axioms Curves.Cover.line_genus
#print axioms Curves.integral_descent
#print axioms Curves.integral_base_change
#print axioms Curves.generic_dominant
#print axioms Curves.generic_integral
#print axioms Curves.geometrically_integral
#print axioms Ramification.Sharp.first_generators
#print axioms Ramification.Sharp.second_generators
#print axioms Ramification.Sharp.first_presentation
#print axioms Ramification.Sharp.second_presentation
#print axioms Ramification.Sharp.first_radical
#print axioms Ramification.Sharp.second_galois
#print axioms Ramification.Sharp.origin
#print axioms Ramification.Sharp.origin_ne_infty
#print axioms Ramification.Sharp.origin_degree
#print axioms Ramification.Sharp.rhs
#print axioms Ramification.Sharp.infinity_order
#print axioms Ramification.Sharp.origin_order
#print axioms Ramification.Sharp.regular_elsewhere
#print axioms Ramification.Sharp.prime_to_order
#print axioms Ramification.Sharp.exact_constants
#print axioms Ramification.Sharp.field_genus
#print axioms Ramification.Sharp.second_invariants
#print axioms Ramification.Sharp.second_genus
#print axioms Ramification.Sharp.Source.projective
#print axioms Ramification.Sharp.Source.second_constants
#print axioms Ramification.Sharp.Source.second_arithmetic_genus
#print axioms Ramification.Sharp.second_curve
#print axioms Ramification.Sharp.separating_artin
#print axioms Ramification.Sharp.second_domain
#print axioms Ramification.Sharp.Source.geometric
#print axioms Ramification.Sharp.Source.second_geometric
#print axioms Ramification.Sharp.radical_outside
#print axioms Ramification.Sharp.first_constants
#print axioms Ramification.Sharp.first_separating
#print axioms Ramification.Sharp.first_domain
#print axioms Ramification.Sharp.Source.first_geometric

-- CompositumGenerators, NormalizationFieldGenus, GeometricFieldGenus, PowerGenerators, PowerGenus, LineRegular, SharpParametrization, SharpExtension, SharpSmooth, SharpDeltas, SharpPowers, SharpPowerGenus, SharpTwists, SharpArithmetic, SharpPair
#print axioms Curves.compositum_generators
#print axioms Curves.compositum_pair
#print axioms Curves.compositum_transcendental
#print axioms Curves.regular_genus_of_constants
#print axioms Curves.regular_genus
#print axioms Curves.normalization_field_genus
#print axioms Curves.exists_compositum
#print axioms Curves.geometric_field_genus
#print axioms Curves.geometric_genus_model
#print axioms Curves.smooth_iff_geometric_genus
#print axioms Curves.relativePowers_map
#print axioms Curves.relativePowers_generators
#print axioms Curves.relativePowers_pair
#print axioms Curves.Cover.SeparableFactor.power_equiv
#print axioms Curves.Cover.SeparableFactor.power_genus
#print axioms Curves.Cover.line_regular
#print axioms Ramification.Sharp.parametrization
#print axioms Ramification.Sharp.rational_first
#print axioms Ramification.Sharp.first_extended
#print axioms Ramification.Sharp.first_closed
#print axioms Ramification.Sharp.second_extended
#print axioms Ramification.Sharp.Source.first_geometric_genus
#print axioms Ramification.Sharp.Source.second_geometric_genus
#print axioms Ramification.Sharp.Source.second_smooth
#print axioms Ramification.Sharp.Source.first_delta_sum
#print axioms Ramification.Sharp.Source.second_deltas
#print axioms Ramification.Sharp.distinct_geometric_genera
#print axioms Ramification.Sharp.first_power_field
#print axioms Ramification.Sharp.first_power_genus
#print axioms Ramification.Sharp.Source.first_twist_genus
#print axioms Ramification.Sharp.Source.first_drop
#print axioms Ramification.Sharp.Source.first_twist_smooth
#print axioms Ramification.Sharp.Source.second_drop
#print axioms Ramification.Sharp.Source.second_twist_smooth
#print axioms Ramification.Sharp.Source.second_twist_genus
#print axioms Ramification.Sharp.first_y_transcendental
#print axioms Ramification.Sharp.squarefree_radical
#print axioms Ramification.Sharp.radical_gcd
#print axioms Ramification.Sharp.first_field_genus
#print axioms Ramification.Sharp.Source.first_arithmetic_genus
#print axioms Ramification.Sharp.Source.first_total
#print axioms Ramification.Sharp.Source.first_singular
#print axioms Ramification.Sharp.Source.first_drop_exact
#print axioms Ramification.Sharp.equal_arithmetic
#print axioms Ramification.Sharp.genus_pair

-- ArtinFactor, ArtinLine, BranchBounds, DifferentSupport, SharpArtin, PoleBound, PoleBranch
#print axioms Curves.Cover.artin_generator
#print axioms Curves.Cover.SeparableFactor.artin_root
#print axioms Curves.Cover.SeparableFactor.artin_presentation
#print axioms Curves.Cover.line_obstruction
#print axioms Curves.Cover.line_artin_root
#print axioms Curves.completion_local
#print axioms Curves.completion_index
#print axioms Curves.completion_order
#print axioms Curves.completion_degree_le
#print axioms Curves.completion_artin
#print axioms Curves.Cover.weighted_support
#print axioms Ramification.Sharp.ArtinPresentation
#print axioms Ramification.Sharp.Source.artin
#print axioms Ramification.Sharp.Source.first_artin
#print axioms Ramification.Sharp.Source.second_root
#print axioms Ramification.Sharp.Source.second_artin
#print axioms Ramification.ArtinSchreier.degree_forced
#print axioms Ramification.ArtinSchreier.obstruction
#print axioms Ramification.ArtinSchreier.pole_simple
#print axioms Ramification.ArtinSchreier.bounded_loss
#print axioms Ramification.ArtinSchreier.branch_loss

-- PlacePoint, RationalStalk, StalkRoots, PolePoint, SharpBranch, LineLossSum, SharpSeparable, SharpComparison, SharpParameter, SharpCharts
#print axioms Curves.curvePlaces
#print axioms Curves.placePoint
#print axioms Curves.placePoint_injective
#print axioms Curves.placePoint_place
#print axioms Curves.placePoint_inverse
#print axioms Curves.modelPoint
#print axioms Curves.modelPoint_injective
#print axioms Curves.modelPoint_inverse
#print axioms Curves.coprime_fraction
#print axioms Curves.local_divide
#print axioms Curves.local_coprime_powers
#print axioms Curves.rational_stalk
#print axioms Curves.rational_stalk_inv
#print axioms Curves.PowerSpan.regular_root
#print axioms Curves.PowerSpan.stalk_power_mem
#print axioms Curves.PowerSpan.regular_power_mem
#print axioms Ramification.Curve.block_functional
#print axioms Ramification.Curve.block_different
#print axioms Ramification.Curve.pole_point
#print axioms Ramification.Curve.above_pole
#print axioms Ramification.Sharp.PoleFactor
#print axioms Ramification.Sharp.Source.pole_factor
#print axioms Ramification.Sharp.Source.first_infty
#print axioms Ramification.Sharp.Source.second_infty
#print axioms Ramification.Sharp.Source.second_origin
#print axioms Ramification.Curve.line_genus_zero
#print axioms Ramification.Curve.line_different
#print axioms Ramification.Curve.line_loss_sum
#print axioms Ramification.Sharp.Source.inseparable
#print axioms Ramification.Sharp.Source.first_separable
#print axioms Ramification.Sharp.Source.second_separable
#print axioms Ramification.Sharp.Source.second_normalization
#print axioms Ramification.Sharp.Source.second_loss
#print axioms Ramification.Sharp.Source.second_formula
#print axioms Ramification.Sharp.separable_gap
#print axioms Ramification.Sharp.equal_loss_iff
#print axioms Ramification.Sharp.lift_parameter
#print axioms Ramification.Sharp.Source.parameter
#print axioms Ramification.Sharp.recover_inverse
#print axioms Ramification.Sharp.infinity_identity
#print axioms Ramification.Sharp.finite_powers
#print axioms Ramification.Sharp.infinity_mem
#print axioms Ramification.Sharp.chart_support

-- PointPlace, RationalZero, StalkSupport, CuspRecognition, SharpSupport, SharpCusp, SharpEquality, PropositionFourSeven
#print axioms Curves.closedPoint_height
#print axioms Curves.pointPlace
#print axioms Curves.placePoint_pointPlace
#print axioms Curves.pointPlace_degree
#print axioms Curves.closedPoint_charts
#print axioms Curves.pointPlace_order
#print axioms Curves.pointPlace_positive
#print axioms Curves.pointPlace_uniformizer
#print axioms Curves.rationalZero
#print axioms Curves.rationalZero_degree
#print axioms Curves.rationalZero_order
#print axioms Curves.rationalZero_unique
#print axioms Curves.Modification.completed_uniformizer
#print axioms Curves.Modification.stalk_local
#print axioms Curves.Modification.completed_power
#print axioms Curves.Modification.completed_residue
#print axioms Curves.Modification.completedDelta_of_surjective
#print axioms Ramification.Cusp.eq_of_colength
#print axioms Ramification.Cusp.parameter_loss
#print axioms Ramification.Cusp.parameter_delta
#print axioms Ramification.Cusp.recognize
#print axioms Ramification.Cusp.recognized_loss
#print axioms Ramification.Sharp.rational_support
#print axioms Ramification.Sharp.support_eq
#print axioms Ramification.Sharp.delta_at
#print axioms Ramification.Sharp.deltas_at
#print axioms Ramification.Sharp.loss_at
#print axioms Ramification.Sharp.cusp_local
#print axioms Ramification.Sharp.positive_drop
#print axioms Ramification.Sharp.cusp_point
#print axioms Ramification.Sharp.cusp_summary
#print axioms Ramification.Sharp.cusp_twist
#print axioms Ramification.Sharp.Source.first_stable
#print axioms Ramification.Sharp.Source.first_deltas
#print axioms Ramification.Sharp.Source.first_normalization
#print axioms Ramification.Sharp.equal_loss
#print axioms Ramification.Sharp.Source.first_formula
#print axioms Ramification.Sharp.sharp_modulus
#print axioms Ramification.Sharp.sharp_binary
#print axioms Ramification.Sharp.sharp_smoothness
#print axioms Ramification.Sharp.sharp_genus
#print axioms Ramification.Sharp.propositionFourSeven

-- SharpWitness
#print axioms Ramification.Sharp.monomial_image
#print axioms Ramification.Sharp.SingleCusp
#print axioms Ramification.Sharp.single_cusp_of_support
#print axioms Ramification.Sharp.Source.cusp_witness
#print axioms Ramification.Sharp.variable_not_power
#print axioms Ramification.Sharp.rational_examples

-- DegreeDescent, PerfectPowers, QuadraticChart, ConstantMod, SquareResidue, PowerImage, PointOrders, FourPoles, FourLocus, FourGenus, FourModels, FourExtension, FourIntegral, FourSquares, FourTwist, FourLoss, FourChart, FourFinite, FourSplit, FourLength, FourOrders, FourUniformizer, FourDefect
#print axioms Curves.common_field
#print axioms Curves.degree_domain
#print axioms Curves.degree_geometric
#print axioms Curves.common_coordinate
#print axioms Curves.common_constant
#print axioms Curves.perfect_power_genus
#print axioms Curves.quadratic_span
#print axioms Curves.DivisionClosed
#print axioms Curves.divisionClosed_range
#print axioms Curves.contains_rational
#print axioms Curves.inverse_nonunit
#print axioms Curves.contains_artin
#print axioms Curves.constantMod
#print axioms Curves.mem_constantMod
#print axioms Curves.constantMod_mem
#print axioms Curves.constantMod_division
#print axioms Curves.constantMod_maximal
#print axioms Curves.constantMod_degree
#print axioms Curves.integral_square
#print axioms Curves.integral_coefficients
#print axioms Curves.residue_constant
#print axioms Curves.square_constant
#print axioms Curves.residue_nonsquare
#print axioms Curves.PowerImage
#print axioms Curves.PowerImage.mem
#print axioms Curves.PowerImage.pow_mem
#print axioms Curves.twist_power_image
#print axioms Curves.PowerImage.constant_square
#print axioms Curves.point_regular
#print axioms Curves.point_parameter
#print axioms Curves.order_parameter
#print axioms Curves.point_power
#print axioms Curves.point_unit
#print axioms Ramification.Four.point
#print axioms Ramification.Four.term
#print axioms Ramification.Four.rhs
#print axioms Ramification.Four.point_ne
#print axioms Ramification.Four.term_order
#print axioms Ramification.Four.term_infty
#print axioms Ramification.Four.term_regular
#print axioms Ramification.Four.add_regular
#print axioms Ramification.Four.coordinate_regular
#print axioms Ramification.Four.rhs_infty
#print axioms Ramification.Four.rhs_degree
#print axioms Ramification.Four.rhs_point
#print axioms Ramification.Four.rhs_regular
#print axioms Ramification.Four.poles
#print axioms Ramification.Four.poles_card
#print axioms Ramification.Four.poles_degree
#print axioms Ramification.Four.poles_order
#print axioms Ramification.Four.constants
#print axioms Ramification.Four.genus_eq
#print axioms Ramification.Four.product
#print axioms Ramification.Four.radicand
#print axioms Ramification.Four.product_ne
#print axioms Ramification.Four.product_degree
#print axioms Ramification.Four.radicand_degree
#print axioms Ramification.Four.nonsquare
#print axioms Ramification.Four.Equations
#print axioms Ramification.Four.models
#print axioms Ramification.Four.extend
#print axioms Ramification.Four.rhs_extend
#print axioms Ramification.Four.product_extend
#print axioms Ramification.Four.radicand_extend
#print axioms Ramification.Four.generators_extend
#print axioms Ramification.Four.equations_extend
#print axioms Ramification.Four.artin_subfield
#print axioms Ramification.Four.artin_degree
#print axioms Ramification.Four.radical_degree
#print axioms Ramification.Four.degree
#print axioms Ramification.Four.geometric
#print axioms Ramification.Four.product_square
#print axioms Ramification.Four.coordinate_square
#print axioms Ramification.Four.relative_squares
#print axioms Ramification.Four.square_genus
#print axioms Ramification.Four.geometric_genus
#print axioms Ramification.Four.twist_genus
#print axioms Ramification.Four.twist_smooth
#print axioms Ramification.Four.presentation
#print axioms Ramification.Four.pole
#print axioms Ramification.Four.unitLoss
#print axioms Ramification.Four.unitLoss_eq
#print axioms Ramification.Four.pole_points
#print axioms Ramification.Four.pole_sum
#print axioms Ramification.Four.separable_sum
#print axioms Ramification.Four.separable_support
#print axioms Ramification.Four.evalProduct
#print axioms Ramification.Four.product_map
#print axioms Ramification.Four.product_unit
#print axioms Ramification.Four.rhs_map
#print axioms Ramification.Four.regular_artin
#print axioms Ramification.Four.finite_chart
#print axioms Ramification.Four.other_unit
#print axioms Ramification.Four.recover_t
#print axioms Ramification.Four.recover_cube
#print axioms Ramification.Four.split_root
#print axioms Ramification.Four.product_at
#print axioms Ramification.Four.value
#print axioms Ramification.Four.value_extend
#print axioms Ramification.Four.split_value
#print axioms Ramification.Four.value_mod
#print axioms Ramification.Four.split_chart
#print axioms Ramification.Four.split_parameter
#print axioms Ramification.Four.constant_proper
#print axioms Ramification.Four.cusp_bound
#print axioms Ramification.Four.surjective_of_zero
#print axioms Ramification.Four.cusp_delta
#print axioms Ramification.Four.cusp_loss
#print axioms Ramification.Four.pole_orders
#print axioms Ramification.Four.at_point
#print axioms Ramification.Four.product_inverse
#print axioms Ramification.Four.correction
#print axioms Ramification.Four.correction_regular
#print axioms Ramification.Four.infinity_parameter
#print axioms Ramification.Four.pole_degree
#print axioms Ramification.Four.infinity_square
#print axioms Ramification.Four.all_of_uniformizer
#print axioms Ramification.Four.inverse_relation
#print axioms Ramification.Four.pole_cube
#print axioms Ramification.Four.local_radicand
#print axioms Ramification.Four.local_product
#print axioms Ramification.Four.product_constant
#print axioms Ramification.Four.missing_parameter
#print axioms Ramification.Four.missing_split

-- PointFiber, ModelFiber, FourLocal, FourBranches, FourTable, FourCount, FourFiber, FourData, FourMarks, FourStable, TheoremFourEight
#print axioms Curves.pointPlaceEquiv
#print axioms Curves.rational_fiber
#print axioms Curves.modelPoint_surjective
#print axioms Curves.model_fiber
#print axioms Ramification.Four.local_coordinate
#print axioms Ramification.Four.local_difference
#print axioms Ramification.Four.local_unit
#print axioms Ramification.Four.local_order
#print axioms Ramification.Four.local_nonunit
#print axioms Ramification.Four.CuspData
#print axioms Ramification.Four.ordinary
#print axioms Ramification.Four.infinity_branch
#print axioms Ramification.Four.split_branch
#print axioms Ramification.Four.ramified_branch
#print axioms Ramification.Four.delta_of_parameter
#print axioms Ramification.Four.table
#print axioms Ramification.Four.marked_iff
#print axioms Ramification.Four.supported
#print axioms Ramification.Four.marked_count
#print axioms Ramification.Four.support_card
#print axioms Ramification.Four.deltas
#print axioms Ramification.Four.normal_sum
#print axioms Ramification.Four.fiber
#print axioms Ramification.Four.mem_fiber
#print axioms Ramification.Four.fiberLoss
#print axioms Ramification.Four.profile
#print axioms Ramification.Four.sep_fiber
#print axioms Ramification.Four.normal_fiber
#print axioms Ramification.Four.fiber_eq
#print axioms Ramification.Four.radical_generator
#print axioms Ramification.Four.data
#print axioms Ramification.Four.product_value
#print axioms Ramification.Four.plus_constant
#print axioms Ramification.Four.marks
#print axioms Ramification.Four.HasProfile
#print axioms Ramification.Four.stable
#print axioms Ramification.Four.arithmetic
#print axioms Ramification.Four.loss
#print axioms Ramification.Four.Member
#print axioms Ramification.Four.member
#print axioms Ramification.Four.family
#print axioms Ramification.Four.theoremFourEight

-- BinaryRank, TheoremTwoTen
#print axioms Ramification.scaledCentered
#print axioms Ramification.scaledCentered_deriv
#print axioms Ramification.negative_exp
#print axioms Ramification.binary_sum
#print axioms Ramification.binary_zeros
#print axioms Ramification.Normalization.Parameter.sorted
#print axioms Ramification.Normalization.Parameter.smith_sum
#print axioms Ramification.Normalization.Parameter.defect_size
#print axioms Ramification.Normalization.Parameter.smith_pairs
#print axioms Ramification.Normalization.Parameter.scaled_derivative
#print axioms Ramification.Normalization.Parameter.scaled_even_iff
#print axioms Ramification.Normalization.Parameter.scaled_zeros
#print axioms Ramification.Normalization.Parameter.theoremTwoTen

-- CenteredPolynomial, TheoremFourTwo
#print axioms Ramification.centeredPolynomial
#print axioms Ramification.centeredPolynomial_entire
#print axioms Ramification.centeredPolynomial_real
#print axioms Ramification.centeredPolynomial_deriv
#print axioms Ramification.centeredPolynomial_even
#print axioms Ramification.centeredPolynomial_symmetry
#print axioms Ramification.Curve.theoremFourTwo

-- RadicialLine, LineConstants, CoordinateDegree, CoordinateMap, RadicalFiber, PureLinear, ChangeConstants, ExampleSixFive
#print axioms Curves.ConstantExtension.lineOver
#print axioms Curves.ConstantExtension.spec_ext
#print axioms Curves.ConstantExtension.reducedLine
#print axioms Curves.ConstantExtension.factor_power
#print axioms Curves.ConstantExtension.line_curve
#print axioms Curves.ConstantExtension.line_euler
#print axioms Curves.ConstantExtension.extended_euler
#print axioms Curves.ConstantExtension.regular_reduced_twist
#print axioms Curves.ConstantExtension.line_tower
#print axioms Curves.Cover.variable_degree
#print axioms Curves.Cover.coordinate_degree
#print axioms Curves.Cover.coordinate_pure
#print axioms Curves.Cover.coordinate_map
#print axioms Curves.Cover.pure_coordinate
#print axioms Curves.Cover.power_coordinate
#print axioms Curves.Radical.translate
#print axioms Curves.Radical.radicalFiber
#print axioms Ramification.Curve.degree_one
#print axioms Ramification.Curve.layers_zero
#print axioms Ramification.Curve.pure_linear
#print axioms Ramification.Constants.PureDegree
#print axioms Ramification.Constants.pure_degree
#print axioms Ramification.Constants.Pair
#print axioms Ramification.Constants.pair
#print axioms Ramification.Constants.distinct
#print axioms Ramification.Constants.Thickening
#print axioms Ramification.Constants.thickening
#print axioms Ramification.Constants.ReducedLine
#print axioms Ramification.Constants.reduced_twist
#print axioms Ramification.Constants.exampleSixFive

-- PositiveSmith, TameEven
#print axioms Ramification.Normalization.Parameter.polynomial_coeff_pos
#print axioms Ramification.Curve.localSmith_coeff_pos
#print axioms Ramification.Curve.branchFactors_positive
#print axioms Ramification.Tame.polynomial_one
#print axioms Ramification.Tame.Presentation.even
#print axioms Ramification.Curve.generalLoss_zero_of_tame
#print axioms Ramification.Curve.even_presentation
#print axioms Ramification.Curve.theoremC_even

-- ReconstructionLog, ReconstructionFactors, ReconstructionSum, ReconstructionJet, ReconstructionMatrix, ReconstructionSolve, ReconstructionData, TheoremBLinear
#print axioms Ramification.Reconstruction.realPoly
#print axioms Ramification.Reconstruction.point
#print axioms Ramification.Reconstruction.eval_point
#print axioms Ramification.Reconstruction.positive
#print axioms Ramification.Reconstruction.analytic
#print axioms Ramification.Reconstruction.slope
#print axioms Ramification.Reconstruction.log_identity
#print axioms Ramification.Reconstruction.den
#print axioms Ramification.Reconstruction.num
#print axioms Ramification.Reconstruction.log_deriv
#print axioms Ramification.Reconstruction.cleared
#print axioms Ramification.Reconstruction.den_degree
#print axioms Ramification.Reconstruction.num_degree
#print axioms Ramification.Reconstruction.coprime_den
#print axioms Ramification.Reconstruction.coprime_num
#print axioms Ramification.Reconstruction.bound
#print axioms Ramification.Reconstruction.numerator
#print axioms Ramification.Reconstruction.numerator_degree
#print axioms Ramification.Reconstruction.numerator_eval
#print axioms Ramification.Reconstruction.isolate
#print axioms Ramification.Reconstruction.along
#print axioms Ramification.Reconstruction.along_eq
#print axioms Ramification.Reconstruction.along_analytic
#print axioms Ramification.Reconstruction.detect
#print axioms Ramification.Reconstruction.combination
#print axioms Ramification.Reconstruction.combination_analytic
#print axioms Ramification.Reconstruction.combination_iter
#print axioms Ramification.Reconstruction.combination_odd
#print axioms Ramification.Reconstruction.combination_clear
#print axioms Ramification.Reconstruction.kernel_zero
#print axioms Ramification.Reconstruction.raw
#print axioms Ramification.Reconstruction.mem_raw
#print axioms Ramification.Reconstruction.candidates
#print axioms Ramification.Reconstruction.mem_candidates
#print axioms Ramification.Reconstruction.matrix
#print axioms Ramification.Reconstruction.data
#print axioms Ramification.Reconstruction.apply_matrix
#print axioms Ramification.Reconstruction.injective
#print axioms Ramification.Reconstruction.full_column_rank
#print axioms Ramification.Reconstruction.gram_unit
#print axioms Ramification.Reconstruction.solve
#print axioms Ramification.Reconstruction.solve_apply
#print axioms Ramification.Reconstruction.counts
#print axioms Ramification.Reconstruction.decode
#print axioms Ramification.Reconstruction.sum_counts
#print axioms Ramification.Reconstruction.decode_apply
#print axioms Ramification.Reconstruction.product_odd
#print axioms Ramification.Reconstruction.equations
#print axioms Ramification.Reconstruction.reconstruct
#print axioms Ramification.Curve.branchFactors_mem_candidates
#print axioms Ramification.Curve.stable_candidates
#print axioms Ramification.Curve.theoremB_linear

-- ExampleFiveThree, EightMatrix, EightCompletion, EightRoots, EightMarked, EightDeltas, EightModel, EightTwist, EightCover, EightLoss, EightRecovery, ExampleFiveTwo
#print axioms Ramification.Five.cuspRank
#print axioms Ramification.Five.poleRank
#print axioms Ramification.Five.collision
#print axioms Ramification.Five.center_zeros
#print axioms Ramification.Five.exampleFiveThree
#print axioms Ramification.Five.zero_lines
#print axioms Ramification.Five.cubic_powers
#print axioms Ramification.Five.cubic_rank
#print axioms Ramification.Five.quintic_rank
#print axioms Ramification.Five.pole_rank
#print axioms Ramification.Five.wave
#print axioms Ramification.Five.weight
#print axioms Ramification.Five.ell
#print axioms Ramification.Five.wave_deriv
#print axioms Ramification.Five.weight_pos
#print axioms Ramification.Five.ell_analytic
#print axioms Ramification.Five.recursion
#print axioms Ramification.Five.column
#print axioms Ramification.Five.columns
#print axioms Ramification.Five.solve_matrix
#print axioms Ramification.Five.squares
#print axioms Ramification.Five.dense_le
#print axioms Ramification.Five.square_le
#print axioms Ramification.Five.marked_delta
#print axioms Ramification.Five.Q
#print axioms Ramification.Five.rad
#print axioms Ramification.Five.q_degree
#print axioms Ramification.Five.q_ne
#print axioms Ramification.Five.rad_degree
#print axioms Ramification.Five.roots
#print axioms Ramification.Five.index_one
#print axioms Ramification.Five.rational
#print axioms Ramification.Five.local_eq
#print axioms Ramification.Five.marked
#print axioms Ramification.Five.infinity
#print axioms Ramification.Five.ordinary
#print axioms Ramification.Five.deltas
#print axioms Ramification.Five.nonsquare
#print axioms Ramification.Five.model
#print axioms Ramification.Five.degree
#print axioms Ramification.Five.geometric
#print axioms Ramification.Five.quadratic
#print axioms Ramification.Five.geometric_table
#print axioms Ramification.Five.pureDegree
#print axioms Ramification.Five.compose
#print axioms Ramification.Five.cover
#print axioms Ramification.Five.linear_factor
#print axioms Ramification.Five.linear_loss
#print axioms Ramification.Five.product_loss
#print axioms Ramification.Five.mix
#print axioms Ramification.Five.collect
#print axioms Ramification.Five.loss_mix
#print axioms Ramification.Five.observations
#print axioms Ramification.Five.mix_deriv
#print axioms Ramification.Five.mix_solution
#print axioms Ramification.Five.recover
#print axioms Ramification.Five.reconstruction
#print axioms Ramification.Five.loss
#print axioms Ramification.Five.Realization
#print axioms Ramification.Five.realize
#print axioms Ramification.Five.exampleFiveTwo
