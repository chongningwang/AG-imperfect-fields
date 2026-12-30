/-
Copyright (c) 2026 The Surfaces contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Surfaces contributors
-/
module

/- Portions adapted under Apache 2.0 from Mathlib (copyright 2024 Andrew Yang)
and TauCeti (copyright 2026 The Tau Ceti contributors). -/
public import TauCeti.RingTheory.RegularLocalRing.Smooth
import TauCeti.RingTheory.LocalRing.MaximalIdeal.Square
import TauCeti.RingTheory.Smooth.Jacobian
import TauCeti.RingTheory.EssentialFiniteness
import TauCeti.RingTheory.Kaehler.Conormal
public import TauCeti.RingTheory.Smooth.Field
import Mathlib.RingTheory.Noetherian.Orzech

/-! # Formal smoothness with arbitrarily many absolute differentials

Adapt the local criteria in Mathlib's RingTheory/Smooth/Local and TauCeti's
RingTheory/Smooth/Jacobian and RegularLocalRing/Smooth. Only the source
of the conormal map needs to be finite.
-/

public section

open IsLocalRing TensorProduct KaehlerDifferential

namespace Surfaces.Eff

namespace DoublePoint

theorem split_projective {R M N : Type*} [CommRing R] [IsLocalRing R] [IsNoetherianRing R]
    [AddCommGroup M] [AddCommGroup N] [Module R M] [Module R N]
    [Module.Finite R M] [Module.Projective R N] (f : M →ₗ[R] N)
    (inj : Function.Injective (f.lTensor (ResidueField R))) :
    ∃ g, g ∘ₗ f = LinearMap.id := by
  let k := ResidueField R
  let m := maximalIdeal R
  obtain ⟨r, hr⟩ := (f.baseChange k).exists_leftInverse_of_injective
    (LinearMap.ker_eq_bot.mpr inj)
  let q := (m • (⊤ : Submodule R M)).mkQ
  let e : (k ⊗[R] M) ≃ₗ[R] M ⧸ (m • (⊤ : Submodule R M)) :=
    quotTensorEquivQuotSMul M m
  let l := e.toLinearMap ∘ₗ r.restrictScalars R ∘ₗ TensorProduct.mk R k N 1
  obtain ⟨g, hg⟩ := Module.projective_lifting_property q l (Submodule.mkQ_surjective _)
  have eq : q ∘ₗ (g ∘ₗ f) = q := by
    rw [← LinearMap.comp_assoc, hg]
    ext x
    change e (r (1 ⊗ₜ[R] f x)) = q x
    rw [← LinearMap.baseChange_tmul, ← LinearMap.comp_apply, hr, LinearMap.id_apply]
    exact quotTensorEquivQuotSMul_mk_one_tmul m x
  have le : m ≤ Ring.jacobson R := by
    rw [← Ideal.jacobson_bot, jacobson_eq_maximalIdeal _ bot_ne_top]
  have surj := LinearMap.surjective_of_surjective_comp_mkQ (g ∘ₗ f) m le
    (eq.symm ▸ (show Function.Surjective q from Submodule.mkQ_surjective _))
  let u := LinearEquiv.ofBijective (g ∘ₗ f)
    ⟨IsNoetherian.injective_of_surjective_endomorphism _ surj, surj⟩
  exact ⟨u.symm.toLinearMap ∘ₗ g, LinearMap.ext fun x ↦ u.symm_apply_apply x⟩

variable {K S : Type*} [CommRing K] [CommRing S] [Algebra K S] [IsLocalRing S]
    [IsNoetherianRing S]

private theorem smooth_extension (P : Algebra.Extension K S)
    [Algebra.FormallySmooth K P.Ring] (fg : P.ker.FG)
    (inj : Function.Injective (P.cotangentComplex.lTensor (ResidueField S))) :
    Algebra.FormallySmooth K S := by
  have : Module.Finite P.Ring P.Cotangent :=
    have : Module.Finite P.Ring P.ker := .of_fg fg
    .of_surjective _ Algebra.Extension.Cotangent.mk_surjective
  have : Module.Finite S P.Cotangent := Module.Finite.of_restrictScalars_finite P.Ring _ _
  exact P.formallySmooth_iff_split_injection.mpr (split_projective _ inj)


variable {P : Type*} [CommRing P] [Algebra K P] [Algebra P S] [IsScalarTower K P S]

private theorem smooth_criterion [Algebra.FormallySmooth K P]
    (hs : Function.Surjective (algebraMap P S)) (fg : (RingHom.ker (algebraMap P S)).FG)
    (inj : Function.Injective (cotangentComplexBaseChange K S P (ResidueField S))) :
    Algebra.FormallySmooth K S := by
  let E : Algebra.Extension K S := { Ring := P, σ := _, algebraMap_σ := Function.surjInv_eq hs }
  apply smooth_extension E fg
  have equiv : Function.Injective (E.cotangentComplex.lTensor (ResidueField S)) ↔
      Function.Injective (cotangentComplexBaseChange K S P (ResidueField S)) := by
    rw [E.cotangentComplexBaseChange_eq_lTensor_cotangentComplex (ResidueField S)]
    refine .trans ?_ ((AlgebraTensorModule.cancelBaseChange E.Ring S _ _
      Ω[E.Ring⁄K]).comp_injective _).symm
    exact (((AlgebraTensorModule.cancelBaseChange E.Ring S _ _ E.ker).symm ≪≫ₗ
      E.cotangentEquiv.baseChange (A := _)).injective_comp _).symm
  exact equiv.mpr inj

private theorem smooth_parameters [IsLocalRing P]
    [Algebra.FormallySmooth K P]
    [Algebra.FormallySmooth K (ResidueField S)]
    (hsurj : Function.Surjective (algebraMap P S)) {τ : Type*} [Fintype τ] {g : τ → P}
    (hker : RingHom.ker (algebraMap P S) = Ideal.span (Set.range g))
    (hg : ∀ c : τ → P, ∑ t, c t * g t ∈ maximalIdeal P ^ 2 → ∀ t, c t ∈ maximalIdeal P) :
    Algebra.FormallySmooth K S := by
  classical
  set κ := ResidueField S
  have hκsurj : Function.Surjective (algebraMap P κ) := by
    rw [IsScalarTower.algebraMap_eq P S κ]
    exact residue_surjective.comp hsurj
  have hJ : RingHom.ker (algebraMap P κ) = maximalIdeal P :=
    IsLocalRing.eq_maximalIdeal (RingHom.ker_isMaximal_of_surjective _ hκsurj)
  have hinj := kerCotangentToTensor_injective_of_formallySmooth (R := K) hκsurj
  refine smooth_criterion (K := K) hsurj
    (hker ▸ Submodule.fg_span (Set.finite_range g)) ?_
  set N := RingHom.ker (algebraMap P S)
  let v : τ → N := fun t ↦ ⟨g t, hker ▸ Ideal.subset_span ⟨t, rfl⟩⟩
  have hvN : Submodule.span P (Set.range v) = ⊤ := by
    refine Submodule.map_injective_of_injective N.injective_subtype ?_
    rw [Submodule.map_span, Submodule.map_subtype_top, ← Set.range_comp]
    exact hker.symm
  have hv : Submodule.span κ (Set.range fun t ↦ (1 : κ) ⊗ₜ[P] v t) = ⊤ := by
    rw [← Submodule.baseChange_top, ← hvN, Submodule.baseChange_span, ← Set.range_comp]
    simp [Function.comp_def, TensorProduct.mk_apply]
  refine LinearMap.injective_of_linearIndependent hv ?_
  rw [Fintype.linearIndependent_iff]
  intro c hc t
  choose c' hc' using fun t ↦ hκsurj (c t)
  have hgJ (t : τ) : g t ∈ RingHom.ker (algebraMap P κ) := by
    rw [IsScalarTower.algebraMap_eq P S κ, RingHom.mem_ker, RingHom.comp_apply,
      (RingHom.mem_ker.mp (v t).property), map_zero]
  have h0 : kerCotangentToTensor K P κ
      ((RingHom.ker (algebraMap P κ)).toCotangent (∑ t, c' t • ⟨g t, hgJ t⟩)) = 0 := by
    rw [← hc]
    simp only [map_sum, map_smul, kerCotangentToTensor_toCotangent, Function.comp_apply, ← hc']
    refine Finset.sum_congr rfl fun t _ ↦ ?_
    rw [cotangentComplexBaseChange_tmul, one_smul, kerToTensor_apply, algebraMap_smul]
  rw [← map_zero (kerCotangentToTensor K P κ)] at h0
  have hmem := (Ideal.toCotangent_eq_zero _ _).mp (hinj h0)
  simp only [Submodule.coe_sum, Submodule.coe_smul, smul_eq_mul, hJ] at hmem
  rw [← hc', ← RingHom.mem_ker, hJ]
  exact hg c' hmem t

section Quotient

variable {R P S : Type*} [CommRing R] [CommRing P] [CommRing S] [Algebra R P] [Algebra P S]
  [Algebra R S] [IsScalarTower R P S]

theorem smooth_quotient [IsRegularLocalRing P]
    [IsRegularLocalRing S] [Algebra.FormallySmooth R P]
    [Algebra.FormallySmooth R (ResidueField S)] (hsurj : Function.Surjective (algebraMap P S)) :
    Algebra.FormallySmooth R S := by
  classical
  -- `S ≅ P ⧸ I` is regular, so `I` is generated by part of a minimal generating family of `𝔪_P`.
  let I := RingHom.ker (algebraMap P S)
  have : IsRegularLocalRing (P ⧸ I) :=
    .of_ringEquiv (RingHom.quotientKerEquivOfSurjective hsurj).symm
  obtain ⟨size, count, gen, -, hspan, hrank, hI⟩ := Ideal.exists_regularSystem_of_quotient I
  let τ := {i : Fin size // (i : ℕ) < count}
  refine smooth_parameters hsurj (g := fun t : τ ↦ gen t) ?_
    fun c hc t ↦ ?_
  · refine hI.trans (congrArg Ideal.span ?_)
    ext
    simp [τ]
  -- Extend `c` by zero to all the generators of `𝔪_P`.
  let c' : Fin size → P := fun i ↦ if h : (i : ℕ) < count then c ⟨i, h⟩ else 0
  have hc' : ∑ i, c' i * gen i = ∑ t : τ, c t * gen t := by
    rw [← Fintype.sum_subtype_add_sum_subtype (fun i : Fin size ↦ (i : ℕ) < count)]
    refine (add_eq_left.mpr (Finset.sum_eq_zero fun i _ ↦ by simp [c', i.property])).trans ?_
    exact Finset.sum_congr rfl fun i _ ↦ by simp [c', i.property]
  simpa [c', t.property] using
    TauCeti.IsLocalRing.mem_maximalIdeal_of_sum_mul_mem_sq hspan hrank (c := c') (hc' ▸ hc) t.val


end Quotient

/-- Absolute formal smoothness of a regular local ring essentially of finite type
over a field, allowing an arbitrary imperfection degree. -/
theorem absolute_smooth (F k S : Type*) [Field F] [PerfectField F] [Field k]
    [CommRing S] [Algebra F k] [Algebra k S] [Algebra F S] [IsScalarTower F k S]
    [Algebra.EssFiniteType k S] [IsRegularLocalRing S] : Algebra.FormallySmooth F S := by
  -- `S` is the localization of a finite type subalgebra `T` at the prime `q = 𝔪_S ∩ T`.
  let T := Algebra.EssFiniteType.subalgebra k S
  let q := (maximalIdeal S).comap (algebraMap T S)
  have := Algebra.EssFiniteType.isLocalization_atPrime_subalgebra k S
  -- `T` is a quotient of a polynomial ring `Q`; localize `Q` at the prime `q'` above `q`.
  obtain ⟨n, φ, hφ⟩ := Algebra.FiniteType.iff_quotient_mvPolynomial''.mp
    (inferInstance : Algebra.FiniteType k T)
  let Q := MvPolynomial (Fin n) k
  let q' := q.comap φ
  let P := Localization.AtPrime q'
  have hq : q'.primeCompl.map φ.toRingHom = q.primeCompl :=
    Ideal.map_primeCompl_comap_of_surjective (f := φ.toRingHom) hφ q
  have : IsLocalization (q'.primeCompl.map φ.toRingHom) S := hq ▸ inferInstance
  let ψ : P →+* S := IsLocalization.map S φ.toRingHom q'.primeCompl.le_comap_map
  let := ψ.toAlgebra
  have hψ : (algebraMap P S).comp (algebraMap Q P) = (algebraMap T S).comp φ.toRingHom :=
    IsLocalization.map_comp _
  have : IsScalarTower k P S := .of_algebraMap_eq fun a ↦ by
    simpa [IsScalarTower.algebraMap_apply k Q P] using
      (RingHom.congr_fun hψ (algebraMap k Q a)).symm
  have hsurj : Function.Surjective (algebraMap P S) :=
    IsLocalization.map_surjective_of_surjective _ _ _ hφ
  have : Algebra.FormallySmooth k P := .comp k Q P
  have : Algebra.FormallySmooth F P := .comp F k P
  have : IsScalarTower F P S := .to₁₃₄ F k P S
  exact smooth_quotient hsurj

end DoublePoint

end Surfaces.Eff
