/-
Copyright (c) 2026 The Surfaces contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Surfaces contributors
-/
module

public import Surfaces.Eff.AbsoluteSmooth
public import Surfaces.Eff.ChartDerivative
import Mathlib.Algebra.Algebra.ZMod
import Mathlib.FieldTheory.Finite.Basic
import TauCeti.RingTheory.Kaehler.Conormal
import TauCeti.RingTheory.DiscreteValuationRing.IntegrallyClosed
import TauCeti.RingTheory.RegularLocalRing.Basic
import TauCeti.RingTheory.RegularLocalRing.ProjectiveDimension

/-! # Detection of singular primes by absolute derivatives -/

public section

open IsLocalRing KaehlerDifferential TensorProduct

namespace Surfaces.Eff

namespace DoublePoint

variable {R : Type*} [CommRing R]

private theorem test_projective {M : Type*} [AddCommGroup M] [Module R M]
    [Module.Projective R M] (I : Ideal R) (m : M) (h : ∀ l : M →ₗ[R] R, l m ∈ I) :
    m ∈ I • (⊤ : Submodule R M) := by
  obtain ⟨N, _, _, _, i, s, eq⟩ := Module.Projective.iff_split.mp
    (inferInstance : Module.Projective R M)
  let b := Module.Free.chooseBasis R N
  have rep : s (Finsupp.linearCombination R b (b.repr (i m))) = m := by
    rw [b.linearCombination_repr]
    exact LinearMap.congr_fun eq m
  rw [← rep, Finsupp.linearCombination_apply, Finsupp.sum, map_sum]
  apply Submodule.sum_mem
  intro j _
  rw [map_smul]
  exact Submodule.smul_mem_smul (h (b.coord j ∘ₗ i)) (Submodule.mem_top : s (b j) ∈ ⊤)

variable (F : Type*) [Field F] [PerfectField F] [Algebra F R]

omit [PerfectField F] in
private theorem differential_mem [Algebra.FormallySmooth F R] {f : R} {I : Ideal R}
    (h : jacobian f ≤ I) : D F R f ∈ I • (⊤ : Submodule R Ω[R⁄F]) := by
  apply test_projective
  intro l
  exact h (derivative_mem f ((l.compDer (D F R)).restrictScalars ℤ))

private theorem linear_part {S : Type*} [CommRing S] [IsLocalRing S] [Algebra F S]
    {a : S} (ha : a ∈ maximalIdeal S)
    (zero : (1 : ResidueField S) ⊗ₜ[S] D F S a = 0) : a ∈ maximalIdeal S ^ 2 := by
  let L := ResidueField S
  have inj := kerCotangentToTensor_injective_of_formallySmooth (R := F)
    (show Function.Surjective (algebraMap S L) from residue_surjective)
  let I := RingHom.ker (algebraMap S L)
  have eq : I = maximalIdeal S := ker_residue
  let b : I := ⟨a, eq.symm ▸ ha⟩
  have z : I.toCotangent b = 0 := by
    apply inj
    rw [kerCotangentToTensor_toCotangent, map_zero]
    exact zero
  rw [← eq]
  exact (Ideal.toCotangent_eq_zero I b).mp z

/-- Absolute derivatives vanishing at Q force f to have order at least two there. -/
theorem square_at_prime [Algebra.FormallySmooth F R] (Q : Ideal R) [Q.IsPrime]
    {f : R} (h : jacobian f ≤ Q) :
    algebraMap R (Localization.AtPrime Q) f ∈ maximalIdeal (Localization.AtPrime Q) ^ 2 := by
  let B := Localization.AtPrime Q
  let L := ResidueField B
  apply linear_part F
  · exact (IsLocalization.AtPrime.to_map_mem_maximal_iff B Q f).mpr (h (equation_mem f))
  rw [← map_D F F R B]
  let l := (TensorProduct.mk B L Ω[B⁄F] 1).restrictScalars R ∘ₗ
    KaehlerDifferential.map F F R B
  change l (D F R f) = 0
  apply LinearMap.mem_ker.mp
  refine (show Q • (⊤ : Submodule R Ω[R⁄F]) ≤ LinearMap.ker l from ?_)
    (differential_mem F h)
  apply Submodule.smul_le.mpr
  intro r hr y _
  rw [LinearMap.mem_ker, map_smul]
  have zero : algebraMap R L r = 0 := by
    rw [IsScalarTower.algebraMap_apply R B L, ResidueField.algebraMap_eq, residue_eq_zero_iff]
    exact (IsLocalization.AtPrime.to_map_mem_maximal_iff B Q r).mpr hr
  rw [← algebraMap_smul L r, zero, zero_smul]

private theorem regular_small {A : Type*} [CommRing A] [IsDomain A] [IsIntegrallyClosed A]
    [IsNoetherianRing A] (dim : ringKrullDim A = 2) (P : Ideal A) [P.IsPrime]
    (ne : ¬ P.IsMaximal) : IsRegularLocalRing (Localization.AtPrime P) := by
  obtain ⟨M, hm, le⟩ := Ideal.exists_le_maximal P Ideal.IsPrime.ne_top'
  have lt := le.lt_of_ne (show P ≠ M from fun e ↦ ne (e.symm ▸ hm))
  have add := Ideal.height_add_one_le_of_lt_of_isPrime lt
  have bound : M.height ≤ 2 := by
    apply WithBot.coe_le_coe.mp
    rw [WithBot.coe_ofNat]
    exact (Ideal.height_le_ringKrullDim_of_isPrime (I := M)).trans dim.le
  have small : P.height ≤ 1 := by
    apply (ENat.add_le_add_iff_right (k := 1) (by simp)).mp
    rw [one_add_one_eq_two]
    exact add.trans bound
  have := IsLocalization.AtPrime.isPrincipalIdealRing_of_height_le_one small
    (Localization.AtPrime P)
  exact IsRegularLocalRing.of_isRegularRing_of_isLocalRing _

private theorem regular_slice {f : R} [IsNoetherianRing R]
    [IsDomain (R ⧸ Ideal.span {f})] [IsIntegrallyClosed (R ⧸ Ideal.span {f})]
    (dim : ringKrullDim (R ⧸ Ideal.span {f}) = 2) (Q : Ideal R) [Q.IsPrime]
    (ne : ¬ Q.IsMaximal) (hf : f ∈ Q) :
    IsRegularLocalRing (Localization.AtPrime Q ⧸
      Ideal.span {algebraMap R (Localization.AtPrime Q) f}) := by
  let I := Ideal.span {f}
  let P := Q.map (Ideal.Quotient.mk I)
  have le : I ≤ Q := (Ideal.span_singleton_le_iff_mem _).mpr hf
  have : P.IsPrime := Ideal.map_isPrime_of_surjective Ideal.Quotient.mk_surjective
    (by rw [Ideal.mk_ker]; exact le)
  have eq : P.comap (Ideal.Quotient.mk I) = Q := Ideal.comap_map_mk le
  have nm : ¬ P.IsMaximal := by
    intro m
    apply ne
    rw [← eq]
    exact Ideal.comap_isMaximal_of_surjective _ Ideal.Quotient.mk_surjective
  have := regular_small dim P nm
  let B := Localization.AtPrime Q
  have loc : IsLocalization P.primeCompl (B ⧸ I.map (algebraMap R B)) := by
    have ec : (P.comap (Ideal.Quotient.mk I)).primeCompl = Q.primeCompl := by
      ext a
      simp only [Ideal.mem_primeCompl_iff, eq]
    rw [← P.map_primeCompl_comap_of_surjective _ Ideal.Quotient.mk_surjective, ec]
    exact (inferInstance : IsLocalization (Algebra.algebraMapSubmonoid (R ⧸ I) Q.primeCompl)
      (B ⧸ I.map (algebraMap R B)))
  have e : I.map (algebraMap R B) = Ideal.span {algebraMap R B f} := by
    rw [show I = Ideal.span {f} from rfl, Ideal.map_span, Set.image_singleton]
  exact IsRegularLocalRing.of_ringEquiv
    ((IsLocalization.algEquiv P.primeCompl _ (Localization.AtPrime P)).toRingEquiv.symm.trans
      (Ideal.quotientEquivAlgOfEq R e).toRingEquiv)

variable [IsRegularLocalRing R] {f : R}
    [IsDomain (R ⧸ Ideal.span {f})] [IsIntegrallyClosed (R ⧸ Ideal.span {f})]

theorem jacobian_radical [Algebra.FormallySmooth F R] (nz : f ≠ 0)
    (dim : ringKrullDim (R ⧸ Ideal.span {f}) = 2) :
    maximalIdeal R ≤ (jacobian f).radical := by
  rw [Ideal.radical_eq_sInf]
  apply le_sInf
  intro Q h
  obtain ⟨le, prime⟩ := h
  by_cases m : Q.IsMaximal
  · exact (eq_maximalIdeal m).symm.le
  have hf := le (equation_mem f)
  have reg := regular_slice dim Q m hf
  have nz' := IsLocalization.to_map_ne_zero_of_mem_nonZeroDivisors
    (Localization.AtPrime Q) Q.primeCompl_le_nonZeroDivisors (mem_nonZeroDivisors_of_ne_zero nz)
  exact False.elim (((TauCeti.IsRegularLocalRing.quotient_span_singleton_iff
    ((IsLocalization.AtPrime.to_map_mem_maximal_iff _ Q f).mpr hf) nz').mp reg)
    (square_at_prime F Q le))

/-- For a two-dimensional normal hypersurface over a field of positive characteristic,
the absolute Jacobian contains a power of the maximal ideal. -/
theorem jacobian_power (k : Type*) [Field k] [Algebra k R] [Algebra.EssFiniteType k R]
    (p : ℕ) [Fact p.Prime] [CharP k p] (nz : f ≠ 0)
    (dim : ringKrullDim (R ⧸ Ideal.span {f}) = 2) :
    ∃ N : ℕ, maximalIdeal R ^ N ≤ jacobian f := by
  let _ := ZMod.algebra k p
  let _ := ((algebraMap k R).comp (algebraMap (ZMod p) k)).toAlgebra
  have : IsScalarTower (ZMod p) k R := .of_algebraMap_eq fun _ ↦ rfl
  have := absolute_smooth (ZMod p) k R
  exact Ideal.exists_pow_le_of_le_radical_of_fg (jacobian_radical (ZMod p) nz dim)
    (maximalIdeal R).fg_of_isNoetherianRing

/-- Uniform bound on the length of any fixed-parameter tail from this singularity. -/
theorem bounded_tail (k : Type*) [Field k] [Algebra k R] [Algebra.EssFiniteType k R]
    (p : ℕ) [Fact p.Prime] [CharP k p] (nz : f ≠ 0)
    (dim : ringKrullDim (R ⧸ Ideal.span {f}) = 2) :
    ∃ N : ℕ, ∀ x ∈ maximalIdeal R, ∀ n, Tail x f n → n < N := by
  obtain ⟨N, bound⟩ := jacobian_power k p nz dim
  exact ⟨N, fun x hx _ t ↦ t.length_lt (bound (Ideal.pow_mem_pow hx N))⟩

end DoublePoint

end Surfaces.Eff
