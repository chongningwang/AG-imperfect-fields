/-
Copyright (c) 2026 The Surfaces contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Surfaces contributors
-/
module

public import Surfaces.Eff.FixedChart
import TauCeti.RingTheory.RegularLocalRing.Free
import TauCeti.RingTheory.RegularLocalRing.CohenMacaulay
import TauCeti.RingTheory.CohenMacaulay.Normal
import TauCeti.RingTheory.EssentialFiniteness
import TauCeti.RingTheory.LocalRing.MaximalIdeal.Square

/-! # Minimal regular presentations of normal surface double points -/

public section

open IsLocalRing

namespace Surfaces.Eff

namespace DoublePoint

universe u

variable {R A : Type u} [CommRing R] [CommRing A]

/-- A normal surface quotient of a regular local threefold has principal kernel.
The depth lemma gives depth three for the kernel, hence freeness. -/
theorem principal_kernel [IsRegularLocalRing R] [IsLocalRing A] [IsNoetherianRing A]
    [IsDomain A] [IsIntegrallyClosed A] (g : R →+* A) (surj : Function.Surjective g)
    (dim : ringKrullDim R = 3) (two : ringKrullDim A = 2) : (RingHom.ker g).IsPrincipal := by
  let _ := g.toAlgebra
  let I := RingHom.ker g
  have ex : Function.Exact I.subtype (Algebra.linearMap R A) := by
    rw [LinearMap.exact_iff, Submodule.range_subtype]
    rfl
  have dep := depth_min_snd_trd_add_one_le_fst_of_exact I.subtype (Algebra.linearMap R A)
    ex I.injective_subtype surj
  rw [depth_eq_depth_of_surjective (M := A) (show Function.Surjective (algebraMap R A)
    from surj)] at dep
  have d : 3 ≤ depth (ModuleCat.of R R) := by
    apply WithBot.coe_le_coe.mp
    rw [WithBot.coe_ofNat, TauCeti.IsRegularLocalRing.depth_eq_ringKrullDim, dim]
  have high : 3 ≤ depth (ModuleCat.of R I) :=
    le_trans (le_inf d (show 3 ≤ depth (ModuleCat.of A A) + 1 from
      add_le_add_left (two_le_depth_of_isIntegrallyClosed two.ge) 1)) dep
  have := TauCeti.IsRegularLocalRing.free_of_ringKrullDim_le_depth I
    (by rw [dim, ← WithBot.coe_ofNat]; exact WithBot.coe_le_coe.mpr high)
  exact I.rank_le_one_iff_isPrincipal.mp (I.rank_le.trans_eq (Module.rank_self R))

variable (k : Type u) [Field k] [Algebra k A] [IsLocalRing A] [Algebra.EssFiniteType k A]

private def Presented (A : Type u) [CommRing A] [Algebra k A] (n : ℕ) : Prop :=
  ∃ (S : Type u) (_ : CommRing S) (_ : Algebra k S) (_ : Algebra.EssFiniteType k S)
    (_ : IsRegularLocalRing S) (g : S →ₐ[k] A), Function.Surjective g ∧
      (maximalIdeal S).spanFinrank = n

/- Polynomial localization as in TauCeti's RegularLocalRing/Smooth
(copyright 2026 The Tau Ceti contributors, Apache 2.0). -/
private theorem presented (A : Type u) [CommRing A] [Algebra k A] [IsLocalRing A]
    [Algebra.EssFiniteType k A] : ∃ n, Presented k A n := by
  -- `A` is the localization of a finite type subalgebra `T` at the prime `q = 𝔪_S ∩ T`.
  let T := Algebra.EssFiniteType.subalgebra k A
  let q := (maximalIdeal A).comap (algebraMap T A)
  have := Algebra.EssFiniteType.isLocalization_atPrime_subalgebra k A
  -- `T` is a quotient of a polynomial ring `Q`; localize `Q` at the prime `q'` above `q`.
  obtain ⟨n, φ, hφ⟩ := Algebra.FiniteType.iff_quotient_mvPolynomial''.mp
    (inferInstance : Algebra.FiniteType k T)
  let Q := MvPolynomial (Fin n) k
  let q' := q.comap φ
  let P := Localization.AtPrime q'
  have hq : q'.primeCompl.map φ.toRingHom = q.primeCompl :=
    Ideal.map_primeCompl_comap_of_surjective (f := φ.toRingHom) hφ q
  have : IsLocalization (q'.primeCompl.map φ.toRingHom) A := hq ▸ inferInstance
  let ψ : P →+* A := IsLocalization.map A φ.toRingHom q'.primeCompl.le_comap_map
  let := ψ.toAlgebra
  have hψ : (algebraMap P A).comp (algebraMap Q P) = (algebraMap T A).comp φ.toRingHom :=
    IsLocalization.map_comp _
  have : IsScalarTower k P A := .of_algebraMap_eq fun a ↦ by
    simpa [IsScalarTower.algebraMap_apply k Q P] using
      (RingHom.congr_fun hψ (algebraMap k Q a)).symm
  have hsurj : Function.Surjective (algebraMap P A) :=
    IsLocalization.map_surjective_of_surjective _ _ _ hφ
  have : Algebra.EssFiniteType k P := .comp k Q P
  exact ⟨_, P, inferInstance, inferInstance, inferInstance, inferInstance,
    IsScalarTower.toAlgHom k P A, hsurj, rfl⟩

/-- Choose a regular presentation of minimal embedding dimension. -/
theorem minimal_presentation (A : Type u) [CommRing A] [Algebra k A] [IsLocalRing A]
    [Algebra.EssFiniteType k A] :
    ∃ (S : Type u) (_ : CommRing S) (_ : Algebra k S) (_ : Algebra.EssFiniteType k S)
      (_ : IsRegularLocalRing S) (g : S →ₐ[k] A), Function.Surjective g ∧
        RingHom.ker g ≤ maximalIdeal S ^ 2 := by
  classical
  have ex := presented k A
  obtain ⟨S, _, _, _, _, g, surj, card⟩ := Nat.find_spec ex
  refine ⟨S, inferInstance, inferInstance, inferInstance, inferInstance, g, surj, ?_⟩
  intro x hx
  by_contra outside
  have mem : x ∈ maximalIdeal S :=
    le_maximalIdeal (RingHom.ker_ne_top g) hx
  let I := Ideal.span {x}
  have reg : IsRegularLocalRing (S ⧸ I) :=
    TauCeti.IsRegularLocalRing.quotient_span_singleton mem outside
  have nz : x ≠ 0 := fun e ↦ outside (e.symm ▸ zero_mem _)
  let l := Ideal.Quotient.liftₐ I g ((Ideal.span_singleton_le_iff_mem _).mpr hx)
  have ls : Function.Surjective l := by
    intro a
    obtain ⟨s, rfl⟩ := surj a
    exact ⟨Ideal.Quotient.mk I s, rfl⟩
  have bound := Nat.find_min' ex (m := (maximalIdeal (S ⧸ I)).spanFinrank)
    ⟨S ⧸ I, inferInstance, inferInstance, inferInstance, reg, l, ls, rfl⟩
  have drop :=
    TauCeti.IsRegularLocalRing.spanFinrank_maximalIdeal_quotient_span_singleton_add_one nz
  exact Nat.not_succ_le_self _ (drop.trans card ▸ bound)

/-- A normal surface of embedding dimension three admits a minimal hypersurface equation. -/
theorem hypersurface (A : Type u) [CommRing A] [Algebra k A] [IsLocalRing A]
    [Algebra.EssFiniteType k A] [IsNoetherianRing A] [IsDomain A] [IsIntegrallyClosed A]
    (two : ringKrullDim A = 2) (three : (maximalIdeal A).spanFinrank = 3) :
    ∃ (S : Type u) (_ : CommRing S) (_ : Algebra k S) (_ : Algebra.EssFiniteType k S)
      (_ : IsRegularLocalRing S) (f : S), ringKrullDim S = 3 ∧ f ≠ 0 ∧
        f ∈ maximalIdeal S ^ 2 ∧ Nonempty ((S ⧸ Ideal.span {f}) ≃+* A) := by
  obtain ⟨S, _, _, _, _, g, surj, le⟩ := minimal_presentation k A
  let I := RingHom.ker g.toRingHom
  let e : (S ⧸ I) ≃+* A := RingHom.quotientKerEquivOfSurjective surj
  have h := TauCeti.IsLocalRing.spanFinrank_map_maximalIdeal_quotient_of_le_sq
    (maximalIdeal S).fg_of_isNoetherianRing (I := I) le
  have : Nontrivial (S ⧸ I) := e.toEquiv.nontrivial
  have := IsLocalRing.of_surjective' (Ideal.Quotient.mk I) Ideal.Quotient.mk_surjective
  rw [map_maximalIdeal_of_surjective _ Ideal.Quotient.mk_surjective] at h
  have dim : ringKrullDim S = 3 := by
    rw [← IsRegularLocalRing.spanFinrank_maximalIdeal (R := S), ← h,
        ← Ideal.spanFinrank_map_eq_of_ringEquiv e, map_ringEquiv_maximalIdeal, three]
    norm_num
  have pr : I.IsPrincipal := principal_kernel g.toRingHom surj dim two
  obtain ⟨f, eq⟩ := pr.principal
  have fi : f ∈ I := by rw [eq]; exact Ideal.mem_span_singleton_self f
  refine ⟨S, inferInstance, inferInstance, inferInstance, inferInstance, f, dim, ?_, le fi,
    ⟨(Ideal.quotientEquivAlgOfEq S eq.symm).toRingEquiv.trans e⟩⟩
  intro zero
  have bot : I = ⊥ := eq.trans (Ideal.span_singleton_eq_bot.mpr zero)
  let iso := RingEquiv.ofBijective g.toRingHom ⟨(RingHom.injective_iff_ker_eq_bot _).mpr bot, surj⟩
  have bad := ringKrullDim_eq_of_ringEquiv iso
  rw [dim,two] at bad
  norm_num at bad

end DoublePoint

end Surfaces.Eff
