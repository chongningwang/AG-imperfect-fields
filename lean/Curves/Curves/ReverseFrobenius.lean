/-
Copyright (c) 2026 The Ramification contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Ramification contributors
-/
module

public import Mathlib.AlgebraicGeometry.ZariskisMainTheorem
public import Curves.FactorField
public import Curves.ConstantExtension
public import TauCeti.AlgebraicGeometry.Frobenius.UniversalHomeomorphism

/-! # Factoring iterated Frobenius through a purely inseparable cover

This extends the height-one construction in Surfaces.Eff.RootFactor.
-/

@[expose] public section
noncomputable section

open CategoryTheory Limits AlgebraicGeometry TauCeti.AlgebraicGeometry

universe u

namespace Curves.Cover

variable {X Z : Scheme.{u}} [IsIntegral X] [IsIntegral Z] [IsNormalScheme Z]
  (π : X ⟶ Z) [IsFinite π] [IsDominant π] (p : ℕ) [Fact p.Prime] (e : ℕ)

/-- The reverse morphism realizes the q-th power map in both compositions. -/
theorem reverseFrobenius [CharP X.functionField p] [CharP Z.functionField p]
    (hz : (p : Γ(Z, ⊤)) = 0) (powers : HasPowers (p ^ e) π.functionFieldMap.hom) :
    ∃ g : Z ⟶ X, g ≫ π = Z.iterateFrobenius p hz e ∧
      π ≫ g = X.iterateFrobenius p (Scheme.natCast_eq_zero_of_hom π hz) e := by
  let hx := Scheme.natCast_eq_zero_of_hom π hz
  let i := Z.fromSpecStalk (genericPoint Z)
  let j := X.fromSpecStalk (genericPoint X)
  let _ := π.functionFieldMap.hom.toAlgebra
  obtain ⟨r, hr⟩ := HasPowers.root_map (k := Z.functionField) (K := X.functionField)
    (p := p) (e := e) powers
  let ψ := CommRingCat.ofHom r
  have hψ : ψ ≫ π.functionFieldMap = CommRingCat.ofHom (iterateFrobenius X.functionField p e) :=
    CommRingCat.hom_ext (RingHom.ext hr)
  have eq : π.functionFieldMap ≫ ψ = CommRingCat.ofHom (iterateFrobenius Z.functionField p e) := by
    ext a
    apply π.functionFieldMap.hom.injective
    exact (hr _).trans (map_pow π.functionFieldMap.hom a (p ^ e)).symm
  have lift : i ≫ Z.iterateFrobenius p hz e = (Spec.map ψ ≫ j) ≫ π := by
    dsimp only [i, j]
    rw [Category.assoc, ← π.SpecMap_functionFieldMap_fromSpecStalk, ← Spec.map_comp_assoc,
      eq, Scheme.Spec_map_iterateFrobenius, Scheme.iterateFrobenius_naturality _ hz]
  obtain ⟨g, gf, ig⟩ := extend_generic _ _ _ lift
  refine ⟨g, gf, ext_of_isDominant_of_isSeparated π ?_ j ?_⟩
  · rw [Category.assoc, gf, Scheme.iterateFrobenius_naturality hx hz]
  · dsimp only [j] at ig ⊢
    rw [← Category.assoc, ← π.SpecMap_functionFieldMap_fromSpecStalk, Category.assoc, ig,
      ← Spec.map_comp_assoc, hψ, Scheme.Spec_map_iterateFrobenius]
    exact Scheme.iterateFrobenius_naturality (Scheme.natCast_spec_eq_zero _) hx j e

end Curves.Cover

namespace Curves.Cover

open ConstantExtension
attribute [local instance] ConstantExtension.over

variable (k : Type u) [Field k] {X Z : Scheme.{u}}
  [X.Over (Spec (.of k))] [X.IsCurveOver k] [Z.Over (Spec (.of k))] [Z.IsCurveOver k]
  [IsNormalScheme Z] (π : X ⟶ Z) [π.IsOver (Spec (.of k))] [IsFinite π] [IsDominant π]
  (p : ℕ) [Fact p.Prime] [CharP k p] (e : ℕ)

/-- The relative Frobenius factors through the purely inseparable quotient.
The second map is finite, even without geometric integrality. -/
theorem exists_twist_map :
    let _ := π.functionFieldMap.hom.toAlgebra
    let _ : Algebra k k := (iterateFrobenius k p e).toAlgebra
    let hx := Scheme.natCast_eq_zero_of_hom (X ↘ Spec (.of k))
      (Scheme.natCast_spec_eq_zero (CommRingCat.of k) (p := p))
    IsPurelyInseparable Z.functionField X.functionField →
    Module.finrank Z.functionField X.functionField = p ^ e →
    ∃ ν : Z ⟶ base k k X, ν.IsOver (Spec (.of k)) ∧ IsFinite ν ∧
      π ≫ ν ≫ projection k k X = X.iterateFrobenius p hx e := by
  intro _ _ hx hp hd
  have := charP_of_injective_algebraMap (algebraMap k X.functionField).injective p
  have := charP_of_injective_algebraMap (algebraMap k Z.functionField).injective p
  have : FiniteDimensional Z.functionField X.functionField :=
    Module.finite_of_finrank_pos (hd.symm ▸ pow_pos (Fact.out : p.Prime).pos e)
  let hz := Scheme.natCast_eq_zero_of_hom (Z ↘ Spec (.of k))
    (Scheme.natCast_spec_eq_zero (CommRingCat.of k) (p := p))
  obtain ⟨g, hg, hπ⟩ := reverseFrobenius π p e hz
    (TauCeti.IsPurelyInseparable.pow_mem_of_finrank_le_pow _ _ p hd.le)
  have comm : g ≫ X ↘ Spec (.of k) = (Z ↘ Spec (.of k)) ≫ Spec.algebraMap k k := by
    change _ = _ ≫ Spec.map (CommRingCat.ofHom (iterateFrobenius k p e))
    rw [Scheme.Spec_map_iterateFrobenius, ← Scheme.iterateFrobenius_naturality hz,
      ← hg, Category.assoc, comp_over π (Spec (.of k))]
  let ν : Z ⟶ base k k X := pullback.lift g (Z ↘ Spec (.of k)) comm
  have overν : ν.IsOver (Spec (.of k)) := ⟨pullback.lift_snd ..⟩
  have fac : ν ≫ projection k k X = g := pullback.lift_fst ..
  refine ⟨ν, overν, ?_, by rw [fac, hπ]⟩
  have := proper k k X
  have : IsProper (ν ≫ base k k X ↘ Spec (.of k)) := by rw [comp_over]; infer_instance
  have := IsProper.of_comp ν (base k k X ↘ Spec (.of k))
  have inj : Function.Injective ν := by
    intro x y h
    have he := congrArg (fun z ↦ π (projection k k X z)) h
    change (ν ≫ projection k k X ≫ π) x = (ν ≫ projection k k X ≫ π) y at he
    rwa [← Category.assoc, fac, hg, Scheme.iterateFrobenius_apply,
      Scheme.iterateFrobenius_apply] at he
  have := LocallyQuasiFinite.of_finite_preimage_singleton ν
    (fun x ↦ (Set.finite_singleton x).preimage inj.injOn)
  exact IsFinite.of_isProper_of_locallyQuasiFinite ν

end Curves.Cover
