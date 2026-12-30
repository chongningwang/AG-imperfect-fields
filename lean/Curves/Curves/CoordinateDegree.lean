/-
Copyright (c) 2026 The Curves contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Curves contributors
-/
module

public import Curves.LineCover
public import TauCeti.FieldTheory.RatFunc.Transcendental
public import Curves.PowerGenerators
public import TauCeti.FieldTheory.RatFunc.PowerTower
public import TauCeti.FieldTheory.PurelyInseparable.Exponent

/-! # Degrees of powered rational coordinates over a smaller field -/

@[expose] public section
noncomputable section

open CategoryTheory Limits AlgebraicGeometry TauCeti TauCeti.AlgebraicGeometry Module

universe u

namespace Curves.Cover

open IntermediateField

variable (k F : Type u) [Field k] [Field F] [Algebra k F] [FiniteDimensional k F]

attribute [local instance] Polynomial.algebra RatFunc.liftAlgebra

theorem variable_degree :
    finrank (adjoin k {(RatFunc.X : RatFunc F)}) (RatFunc F) = finrank k F := by
  have hx : algebraMap (RatFunc k) (RatFunc F) RatFunc.X = RatFunc.X := by
    rw [← RatFunc.algebraMap_X, ← IsScalarTower.algebraMap_apply,
      IsScalarTower.algebraMap_apply (Polynomial k) (Polynomial F)]
    change algebraMap (Polynomial F) (RatFunc F) (Polynomial.X.map (algebraMap k F)) = _
    rw [Polynomial.map_X, RatFunc.algebraMap_X]
  rw [← hx, finrank_adjoin_algebraMap_X, RatFunc.finrank_ratFunc_ratFunc]

variable {E : Type u} [Field E] [Algebra k E] [Algebra F E] [IsScalarTower k F E]
  (i : E ≃ₐ[F] RatFunc F)

theorem coordinate_degree (n : ℕ) :
    finrank (adjoin k {i.symm RatFunc.X ^ n}) E = n * finrank k F := by
  let t := i.symm RatFunc.X
  have ht : Transcendental k t := by
    intro h
    have hh := h.algHom (i.restrictScalars k).toAlgHom
    change IsAlgebraic k (i (i.symm RatFunc.X)) at hh
    rw [AlgEquiv.apply_symm_apply] at hh
    exact RatFunc.transcendental_X.restrictScalars (algebraMap k F).injective hh
  have he : finrank (adjoin k {t}) E = finrank k F := by
    let j := (i.restrictScalars k).toAlgHom
    have hj : (adjoin k {t}).map j = adjoin k {(RatFunc.X : RatFunc F)} := by
      rw [adjoin_map, Set.image_singleton, show j t = RatFunc.X from i.apply_symm_apply _]
    rw [← variable_degree k F, ← hj]
    exact model_degree ((adjoin k {t}).equivMap j).toRingEquiv i.toRingEquiv (fun _ ↦ rfl)
  have hl : adjoin k {t ^ n} ≤ adjoin k {t} :=
    adjoin_simple_le_iff.mpr (pow_mem (mem_adjoin_simple_self k t) n)
  rw [← relfinrank_mul_finrank_top hl, ht.relfinrank_adjoin_pow_adjoin, he]

theorem coordinate_pure [IsPurelyInseparable k F] (p e : ℕ) [Fact p.Prime] [CharP k p]
    (hd : finrank k F ≤ p ^ e) :
    IsPurelyInseparable (adjoin k {i.symm RatFunc.X ^ p ^ e}) E := by
  let t := i.symm RatFunc.X
  let A := adjoin k {t ^ p ^ e}
  have := charP_of_injective_algebraMap (algebraMap k E).injective p
  have := charP_of_injective_algebraMap (algebraMap k A).injective p
  apply (isPurelyInseparable_iff_pow_mem A p).mpr
  intro x
  have hg : adjoin F {t} = ⊤ := by
    apply top_unique
    intro y _
    have hy : i y ∈ adjoin F {(RatFunc.X : RatFunc F)} := by rw [RatFunc.adjoin_X]; trivial
    have hm : y ∈ (adjoin F {(RatFunc.X : RatFunc F)}).map i.symm.toAlgHom :=
      ⟨i y, hy, i.symm_apply_apply y⟩
    rw [adjoin_map, Set.image_singleton] at hm
    exact hm
  suffices hx : x ^ p ^ e ∈ A from ⟨e, ⟨⟨_, hx⟩, rfl⟩⟩
  have hx : x ∈ adjoin F {t} := by rw [hg]; trivial
  induction hx using IntermediateField.adjoin_induction with
  | mem x hx =>
    obtain rfl := Set.mem_singleton_iff.mp hx
    exact mem_adjoin_simple_self _ _
  | algebraMap b =>
    obtain ⟨a, ha⟩ := TauCeti.IsPurelyInseparable.pow_mem_of_finrank_le_pow k F p hd b
    rw [← map_pow, ← ha, ← IsScalarTower.algebraMap_apply]
    exact A.algebraMap_mem a
  | add _ _ _ _ hx hy => rw [add_pow_expChar_pow]; exact A.add_mem hx hy
  | inv _ _ hx => rw [inv_pow]; exact A.inv_mem hx
  | mul _ _ _ _ hx hy => rw [mul_pow]; exact A.mul_mem hx hy

end Curves.Cover
