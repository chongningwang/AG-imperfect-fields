/-
Copyright (c) 2026 The Ramification contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Ramification contributors
-/
module

public import Ramification.ModificationLoss
public import Curves.CompletedIso
public import Curves.ClosedIso

/-! # Invariance of the normalization loss under a change of source model -/

@[expose] public section
noncomputable section

open IsLocalRing Module

namespace Ramification.Normalization

variable {k B C : Type*} [Field k] [CommRing B] [IsDomain B] [IsDiscreteValuationRing B]
  [CommRing C] [IsDomain C] [IsDiscreteValuationRing C] [Algebra k B] [Algebra k C]
  {A : Subalgebra k B} {A' : Subalgebra k C} {q : ℕ} (e : B ≃ₐ[k] C)
  (he : A.map e.toAlgHom = A')

private theorem map_power (n : ℕ) :
    Submodule.map e.toLinearEquiv.toLinearMap ((maximalIdeal B ^ n).restrictScalars k) =
      (maximalIdeal C ^ n).restrictScalars k := by
  have h := map_maximalIdeal_of_surjective e.toRingEquiv.toRingHom e.surjective
  rw [← h, ← Ideal.map_pow]
  ext x
  exact (Ideal.mem_map_iff_of_surjective e.toRingEquiv.toRingHom e.surjective).symm

include he in
theorem truncated_iso (q j : ℕ) : truncated A q j = truncated A' q j := by
  apply (Submodule.Quotient.equiv _ _ e.toLinearEquiv ?_).finrank_eq
  rw [Submodule.map_sup, map_power]
  exact congrArg (· ⊔ _) (congrArg Subalgebra.toSubmodule he)

include he in
theorem tail_iso (q n : ℕ) : tail A q n = tail A' q n := by
  cases n with
  | succ j => rw [tail, tail, truncated_iso e he, truncated_iso e he]
  | zero =>
    rw [tail, tail]
    congr 1
    have h := map_power e 1
    rw [pow_one, pow_one] at h
    exact (Submodule.Quotient.equiv _ _ e.toLinearEquiv h).finrank_eq

variable [FiniteDimensional k (B ⧸ A.toSubmodule)] [FiniteDimensional k (C ⧸ A'.toSubmodule)]
  [FiniteDimensional k (ResidueField B)] [FiniteDimensional k (ResidueField C)]

include he in
theorem loss_iso [IsAdicComplete (maximalIdeal B) B] [IsAdicComplete (maximalIdeal C) C]
    (hq : 0 < q) (ha : ∀ b : B, b ^ q ∈ A) (ha' : ∀ c : C, c ^ q ∈ A') :
    loss hq ha = loss hq ha' := by
  obtain ⟨t, ht⟩ := IsDiscreteValuationRing.exists_irreducible B
  obtain ⟨s, hs⟩ := IsDiscreteValuationRing.exists_irreducible C
  let p := Parameter.ofUniformizer hq ha t ht
  let r := Parameter.ofUniformizer hq ha' s hs
  have H : p.polynomial = r.polynomial := by
    ext n
    exact (p.multiplicity_eq n).trans (by
      rw [tail_iso e he, tail_iso e he]
      exact (r.multiplicity_eq n).symm)
  funext x
  rw [loss_eq hq ha p, loss_eq hq ha' r, p.loss_apply, r.loss_apply, H]

end Ramification.Normalization

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry Curves.Modification Curves.Cover

universe u

namespace Ramification.Curve

variable (k : Type u) [Field k] {V W U : Scheme.{u}}
  [V.Over (Spec (.of k))] [V.IsCurveOver k] [IsRegular V]
  [W.Over (Spec (.of k))] [W.IsCurveOver k] [IsRegular W]
  [U.Over (Spec (.of k))] [U.IsCurveOver k]
  (a : V ≅ W) [a.hom.IsOver (Spec (.of k))]
  (ν : V ⟶ U) [IsFinite ν] [IsModification ν] [ν.IsOver (Spec (.of k))]
  (ν' : W ⟶ U) [IsFinite ν'] [IsModification ν'] [ν'.IsOver (Spec (.of k))]
  (q : ℕ) (hi : Function.Injective ν) (hi' : Function.Injective ν') (hq : 0 < q)
  (hp : StalkPowers ν q) (hp' : StalkPowers ν' q)

theorem normalizationLocalLoss_iso (fac : a.hom ≫ ν' = ν) (x : closedPoints V) :
    normalizationLocalLoss ν q k hi hq hp x =
      normalizationLocalLoss ν' q k hi' hq hp' (closedEquiv a x) := by
  let y := closedEquiv a x
  have := Curves.closedPoint_dvr k x
  have := Curves.closedPoint_dvr k y
  have : Module.Finite k (ResidueField (V.presheaf.stalk x.val)) :=
    Curves.finite_residueField k x
  have : Module.Finite k (ResidueField (W.presheaf.stalk y.val)) :=
    Curves.finite_residueField k y
  have := (completed_spec ν k x.val (fun _ h ↦ hi h)).1
  have := (completed_spec ν' k y.val (fun _ h ↦ hi' h)).1
  have := Module.Finite.equiv (residueEquiv k (V.presheaf.stalk x.val)).toLinearEquiv
  have := Module.Finite.equiv (residueEquiv k (W.presheaf.stalk y.val)).toLinearEquiv
  let e : completedStalk y.val ≃ₐ[k] completedStalk x.val := completedIso k a.hom x.val
  have he : (completedBase ν' k y.val).map e.toAlgHom = completedBase ν k x.val := by
    subst ν
    exact completedBase_map k a.hom ν' x.val
  exact (Normalization.loss_iso e he hq (completed_powers ν' q k hi' hp' y)
    (completed_powers ν q k hi hp x)).symm

theorem normalizationLoss_iso (fac : a.hom ≫ ν' = ν) :
    normalizationLoss ν q k hi hq hp = normalizationLoss ν' q k hi' hq hp' := by
  funext t
  simp only [normalizationLoss, ← nsmul_eq_mul]
  exact weighted_finsum_iso a k _ _ fun x ↦ congrFun
    (normalizationLocalLoss_iso k a ν ν' q hi hi' hq hp hp' fac x) t

end Ramification.Curve
