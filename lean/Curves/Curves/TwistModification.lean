/-
Copyright (c) 2026 The Ramification contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Ramification contributors
-/
module

public import Curves.ReverseFrobenius
public import Curves.BirationalCover

/-! # The normalization map to the Frobenius twist -/

@[expose] public section
noncomputable section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry

universe u

namespace Curves.Cover

open ConstantExtension
attribute [local instance] ConstantExtension.over

variable (k : Type u) [Field k] {X Z W : Scheme.{u}}
  [X.Over (Spec (.of k))] [X.IsCurveOver k] [Z.Over (Spec (.of k))] [Z.IsCurveOver k]
  [IsNormalScheme Z] (π : X ⟶ Z) [π.IsOver (Spec (.of k))] [IsFinite π] [IsDominant π]
  (p : ℕ) [Fact p.Prime] [CharP k p] (e : ℕ)

omit [CharP k p] in
/-- Absolute Frobenius on the scheme pulls functions back to their q-th powers. -/
theorem pullback_powers (hx : (p : Γ(X, ⊤)) = 0) [CharP X.functionField p]
    (a : X ⟶ X) [IsDominant a] (ha : a = X.iterateFrobenius p hx e) (x : X.functionField) :
    a.functionFieldMap.hom x = x ^ p ^ e := by
  have eq : CommRingCat.ofHom (iterateFrobenius X.functionField p e) = a.functionFieldMap := by
    rw [a.eq_functionFieldMap_iff, ha, Scheme.Spec_map_iterateFrobenius]
    exact Scheme.iterateFrobenius_naturality (Scheme.natCast_spec_eq_zero _) hx _ e
  exact ConcreteCategory.congr_hom eq.symm x

omit [IsNormalScheme Z] [IsFinite π] in
theorem twist_field_iso [W.Over (Spec (.of k))] [IsIntegral W]
    (ν : Z ⟶ W) [ν.IsOver (Spec (.of k))] [IsDominant ν] (r : W ⟶ X) [IsDominant r]
    (hx : (p : Γ(X, ⊤)) = 0) (fac : π ≫ ν ≫ r = X.iterateFrobenius p hx e)
    (hr : (π.functionFieldAlgHom k).fieldRange = relativePowers k X.functionField (p ^ e)) :
    IsIso ν.functionFieldMap := by
  have := charP_of_injective_algebraMap (algebraMap k X.functionField).injective p
  let i := π.functionFieldAlgHom k
  let j := ν.functionFieldAlgHom k
  have le : i.fieldRange ≤ (i.comp j).fieldRange := by
    rw [show i.fieldRange = _ from hr]
    apply IntermediateField.adjoin_le_iff.mpr
    rintro _ ⟨x, rfl⟩
    refine ⟨r.functionFieldMap.hom x, ?_⟩
    have h := pullback_powers k p e hx _ fac x
    rw [Scheme.Hom.functionFieldMap_comp, Scheme.Hom.functionFieldMap_comp] at h
    change π.functionFieldAlgHom k (ν.functionFieldAlgHom k _) = _
    rw [Scheme.Hom.functionFieldAlgHom_apply, Scheme.Hom.functionFieldAlgHom_apply]
    exact h
  apply (ConcreteCategory.isIso_iff_bijective _).mpr
  refine ⟨ν.functionFieldMap.hom.injective, fun z ↦ ?_⟩
  obtain ⟨b, hb⟩ := le (show i z ∈ i.fieldRange from ⟨z, rfl⟩)
  exact ⟨b, (ν.functionFieldAlgHom_apply k b).symm.trans (i.injective hb)⟩

/-- For a geometrically integral curve, a purely inseparable quotient of degree
q is the normalization of the q-th Frobenius twist. -/
theorem twist_modification [GeometricallyIntegral (X ↘ Spec (.of k))] :
    let _ := π.functionFieldMap.hom.toAlgebra
    let _ : Algebra k k := (iterateFrobenius k p e).toAlgebra
    let hx := Scheme.natCast_eq_zero_of_hom (X ↘ Spec (.of k))
      (Scheme.natCast_spec_eq_zero (CommRingCat.of k) (p := p))
    IsPurelyInseparable Z.functionField X.functionField →
    Module.finrank Z.functionField X.functionField = p ^ e →
    ∃ ν : Z ⟶ base k k X, ν.IsOver (Spec (.of k)) ∧ IsFinite ν ∧ IsModification ν ∧
      π ≫ ν ≫ projection k k X = X.iterateFrobenius p hx e := by
  intro _ _ hx hp hd
  obtain ⟨ν, hn, hf, fac⟩ := exists_twist_map k π p e hp hd
  have := ConstantExtension.integral k k X
  have := curve k k X
  have hpow : HasPowers (p ^ e) (algebraMap k k) := fun x ↦ ⟨x, rfl⟩
  have homeo := HasPowers.baseChange_homeomorph _ (square k k X) hpow
  have : Surjective (projection k k X) := ⟨homeo.surjective⟩
  have : Surjective ν := by
    constructor
    intro y
    refine ⟨π (projection k k X y), homeo.injective ?_⟩
    change (π ≫ ν ≫ projection k k X) _ = _
    rw [fac, Scheme.iterateFrobenius_apply]
  have := twist_field_iso k π p e ν _ hx fac (fieldRange_eq_relativePowers k π p e hp hd)
  exact ⟨ν, hn, hf, modification_of_field_iso k ν, fac⟩

end Curves.Cover
