/-
Copyright (c) 2026 The Tau Ceti and Curves contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors, The Ramification contributors
-/
module

public import Curves.TangentDetection
public import TauCeti.RingTheory.RegularLocalRing.Smooth
public import TauCeti.RingTheory.LocalRing.MaximalIdeal.Square
public import TauCeti.RingTheory.EssentialFiniteness
public import Mathlib.RingTheory.LocalRing.Module

/-! # Regular local algebras with adjustable constants are formally smooth -/

@[expose] public section

open IsLocalRing TensorProduct KaehlerDifferential

universe u

namespace Curves.AdjustsConstants

variable {k P S : Type u} [Field k] [CommRing P] [CommRing S] [Algebra k S]

theorem tensor_repr {L M : Type*} [CommRing L] [Algebra P L]
    [AddCommGroup M] [Module P M] (hs : Function.Surjective (algebraMap P L))
    (z : L ⊗[P] M) : ∃ x : M, z = (1 : L) ⊗ₜ[P] x := by
  induction z using TensorProduct.inductionOn with
  | tmul a m =>
    obtain ⟨r, rfl⟩ := hs a
    exact ⟨r • m, by rw [← smul_tmul, Algebra.smul_def, mul_one]⟩
  | add x y hx hy =>
    obtain ⟨a, rfl⟩ := hx
    obtain ⟨b, rfl⟩ := hy
    exact ⟨a + b, (tmul_add _ _ _).symm⟩

theorem regular_intersection [IsRegularLocalRing P] (I : Ideal P)
    [IsRegularLocalRing (P ⧸ I)] {x : P} (hx : x ∈ I) (hm : x ∈ maximalIdeal P ^ 2) :
    x ∈ maximalIdeal P * I := by
  classical
  obtain ⟨n, r, g, -, hspan, hrank, hI⟩ := Ideal.exists_regularSystem_of_quotient I
  have hi : I = Ideal.span (Set.range fun i : {i : Fin n // i.val < r} ↦ g i.val) :=
    hI.trans (congrArg Ideal.span (by ext; simp))
  rw [hi, Ideal.mem_span_range_iff_exists_fun] at hx
  obtain ⟨c, hc⟩ := hx
  let a : Fin n → P := fun i ↦ if h : (i : ℕ) < r then c ⟨i, h⟩ else 0
  have he : ∑ i, a i * g i = x := by
    rw [← Fintype.sum_subtype_add_sum_subtype (fun i : Fin n ↦ (i : ℕ) < r)]
    rw [Finset.sum_eq_zero (s := Finset.univ (α := {i : Fin n // ¬i.val < r}))
      (fun i _ ↦ by simp [a, i.property]), add_zero]
    refine Eq.trans (Finset.sum_congr rfl ?_) hc
    intro i _
    simp [a, i.property]
  have ha := TauCeti.IsLocalRing.mem_maximalIdeal_of_sum_mul_mem_sq hspan hrank
    (c := a) (he.symm ▸ hm)
  rw [← hc]
  apply Ideal.sum_mem
  intro i _
  exact Ideal.mul_mem_mul (by simpa [a, i.property] using ha i.val)
    (by rw [hi]; exact Ideal.subset_span ⟨i, rfl⟩)

variable [Algebra k P] [Algebra P S] [IsScalarTower k P S]

theorem relation_tensor_zero [IsRegularLocalRing P] [IsRegularLocalRing S]
    (hs : Function.Surjective (algebraMap P S))
    (x : RingHom.ker (algebraMap P S)) (hx : x.val ∈ maximalIdeal P ^ 2) :
    (1 : ResidueField S) ⊗ₜ[P] x = 0 := by
  let I := RingHom.ker (algebraMap P S)
  have : IsRegularLocalRing (P ⧸ I) :=
    .of_ringEquiv (RingHom.quotientKerEquivOfSurjective hs).symm
  have hm := regular_intersection I x.property hx
  have hmem : x ∈ maximalIdeal P • (⊤ : Submodule P I) := by
    have ht : x.val ∈ (maximalIdeal P • (⊤ : Submodule P I)).map I.subtype := by
      rw [Submodule.map_smul'', Submodule.map_subtype_top]
      exact hm
    obtain ⟨y, hy, he⟩ := ht
    exact (Subtype.ext he : y = x) ▸ hy
  have hu : Function.Surjective (algebraMap P (ResidueField S)) := by
    rw [IsScalarTower.algebraMap_eq P S (ResidueField S)]
    exact residue_surjective.comp hs
  have hj : RingHom.ker (algebraMap P (ResidueField S)) = maximalIdeal P :=
    eq_maximalIdeal (RingHom.ker_isMaximal_of_surjective _ hu)
  suffices maximalIdeal P • (⊤ : Submodule P I) ≤
      LinearMap.ker (TensorProduct.mk P (ResidueField S) I 1) from this hmem
  refine Submodule.smul_le.mpr fun c hc y _ ↦ ?_
  rw [← hj, RingHom.mem_ker] at hc
  rw [LinearMap.mem_ker, TensorProduct.mk_apply, ← smul_tmul, Algebra.smul_def, hc,
    zero_mul, zero_tmul]

theorem smooth_quotient [IsRegularLocalRing P] [IsRegularLocalRing S]
    [Algebra.FormallySmooth k P] [Module.Finite P Ω[P⁄k]]
    (h : AdjustsConstants (algebraMap k S)) (hs : Function.Surjective (algebraMap P S)) :
    Algebra.FormallySmooth k S := by
  have : Module.Free P Ω[P⁄k] := Module.free_of_flat_of_isLocalRing
  apply (Algebra.FormallySmooth.iff_injective_cotangentComplexBaseChange_residueField P
    hs (IsNoetherian.noetherian _)).mpr
  apply (injective_iff_map_eq_zero _).mpr
  intro z hz
  have hu : Function.Surjective (algebraMap P (ResidueField S)) := by
    rw [IsScalarTower.algebraMap_eq P S (ResidueField S)]
    exact residue_surjective.comp hs
  obtain ⟨x, rfl⟩ := tensor_repr hu z
  apply relation_tensor_zero hs
  apply residue_differential_detects h hs x.property
  rw [cotangentComplexBaseChange_tmul, one_smul, kerToTensor_apply] at hz
  exact hz

/-- The polynomial presentation follows TauCeti's regular local smoothness proof.
The first-order lift replaces the separability assumption on the residue field. -/
theorem formallySmooth [IsRegularLocalRing S] [Algebra.EssFiniteType k S]
    (h : AdjustsConstants (algebraMap k S)) : Algebra.FormallySmooth k S := by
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
  exact smooth_quotient h hsurj

end Curves.AdjustsConstants
