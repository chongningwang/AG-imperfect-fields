/-
Copyright (c) 2026 The Ramification contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Ramification contributors
-/
module

public import Ramification.LayerDeterminant
public import Ramification.GeneralLoss
public import Curves.TwistFactorization

/-! # The degree correction for a purely inseparable cover -/

@[expose] public section
noncomputable section

open CategoryTheory MonoidalCategory AlgebraicGeometry TauCeti.AlgebraicGeometry
open AlgebraicGeometry.Scheme.Modules Curves.Modification Module IsLocalRing

universe u

namespace Ramification.Curve

open Curves.Cover FiniteLocallyFreeSheaf.FixedRank
open Curves.ConstantExtension Curves.GenericFiltration
attribute [local instance] Curves.ConstantExtension.over

variable (k : Type u) [Field k] {X Z : Scheme.{u}}
  [X.Over (Spec (.of k))] [X.IsCurveOver k] [IsRegular X]
  [Z.Over (Spec (.of k))] [Z.IsCurveOver k] [IsRegular Z]
  (π : X ⟶ Z) [IsDominant π] [IsFinite π] [π.IsOver (Spec (.of k))]
  (p e : ℕ) [Fact p.Prime] [CharP k p]

def twistCorrection : ℤ :=
  eulerCharBelow k Z (𝟙_ Z.Modules) 2 - eulerCharBelow k X (𝟙_ X.Modules) 2 -
    (twistLayers k X p e).colength

/-- A factorization through the normalization with the prescribed determinant degree. -/
def RealizesDegree (c : ℤ) : Prop :=
  let _ : Algebra k k := (iterateFrobenius k p e).toAlgebra
  let T := base k k X
  let hK := frobenius_powers k p e
  let _ := irreducible k k X hK
  let _ := base_noetherian k k X
  let W := T.nilradical.subscheme
  let _ := reduction_curve k k X hK
  let V := (W.fromSpecStalk (genericPoint W)).normalization
  let ν := (W.fromSpecStalk (genericPoint W)).fromNormalization
  let _ := isFinite_fromNormalization_fromSpecStalk_genericPoint_of_locallyOfFiniteType
    (W ↘ Spec (.of k))
  let _ : V.Over (Spec (.of k)) := ⟨ν ≫ W ↘ Spec (.of k)⟩
  let _ : ν.IsOver (Spec (.of k)) := ⟨rfl⟩
  let _ := Scheme.IsCurveOver.isRegular_normalization (X := W) k
  let hx := Scheme.natCast_eq_zero_of_hom (X ↘ Spec (.of k))
    (Scheme.natCast_spec_eq_zero (CommRingCat.of k) (p := p))
  ∃ (ρ : Z ⟶ V) (_ : IsDominant ρ) (_ : IsFinite ρ) (_ : ρ.IsOver (Spec (.of k))),
    π ≫ ρ ≫ ν ≫ T.nilradical.subschemeι ≫ projection k k X = X.iterateFrobenius p hx e ∧
    fieldDegree ρ = (Module.length T.functionField T.functionField).toNat ∧
    c = layerDegree k k X ν ρ ∧ c = (layerLine k k X ν ρ).eulerDegree k ∧
    (twistLayers k X p e).corrected
      (eulerCharBelow k Z (𝟙_ Z.Modules) 2 - eulerCharBelow k X (𝟙_ X.Modules) 2) =
        determinantLoss k k X hK ν ρ

theorem realizes_twistCorrection
    (hp : let _ := π.functionFieldMap.hom.toAlgebra
          IsPurelyInseparable Z.functionField X.functionField)
    (hd : fieldDegree π = p ^ e) :
    RealizesDegree k π p e (twistCorrection k (X := X) (Z := Z) p e) := by
  let _ : Algebra k k := (iterateFrobenius k p e).toAlgebra
  let T := base k k X
  let hK := frobenius_powers k p e
  have := irreducible k k X hK
  have := base_noetherian k k X
  let W := T.nilradical.subscheme
  have := reduction_curve k k X hK
  let V := (W.fromSpecStalk (genericPoint W)).normalization
  let ν := (W.fromSpecStalk (genericPoint W)).fromNormalization
  have := isFinite_fromNormalization_fromSpecStalk_genericPoint_of_locallyOfFiniteType
    (W ↘ Spec (.of k))
  let _ : V.Over (Spec (.of k)) := ⟨ν ≫ W ↘ Spec (.of k)⟩
  have : ν.IsOver (Spec (.of k)) := ⟨rfl⟩
  have := Scheme.IsCurveOver.isRegular_normalization (X := W) k
  obtain ⟨ρ, hρ, hf, ho, fac, hr, -⟩ := twist_factorization k π p e hp hd ν
  have h := (layerDegree_eq k k X hK ν ρ hr).symm
  exact ⟨ρ, hρ, hf, ho, fac, hr, h, h.trans (layerLine_degree k k X ν ρ).symm,
    (determinantLoss_eq k k X hK ν ρ hr).symm⟩

omit [IsDominant π] [IsFinite π] [π.IsOver (Spec (.of k))] [IsRegular Z] in
theorem RealizesDegree.eq {c : ℤ} (hc : RealizesDegree k π p e c) :
    c = twistCorrection k (X := X) (Z := Z) p e := by
  let _ : Algebra k k := (iterateFrobenius k p e).toAlgebra
  let T := base k k X
  let hK := frobenius_powers k p e
  have := irreducible k k X hK
  have := base_noetherian k k X
  let W := T.nilradical.subscheme
  have := reduction_curve k k X hK
  let V := (W.fromSpecStalk (genericPoint W)).normalization
  let ν := (W.fromSpecStalk (genericPoint W)).fromNormalization
  have := isFinite_fromNormalization_fromSpecStalk_genericPoint_of_locallyOfFiniteType
    (W ↘ Spec (.of k))
  let _ : V.Over (Spec (.of k)) := ⟨ν ≫ W ↘ Spec (.of k)⟩
  have : ν.IsOver (Spec (.of k)) := ⟨rfl⟩
  have := Scheme.IsCurveOver.isRegular_normalization (X := W) k
  obtain ⟨ρ, hρ, hf, ho, -, hr, he, -⟩ := hc
  exact he.trans (layerDegree_eq k k X hK ν ρ hr)

theorem unique_degree
    (hp : let _ := π.functionFieldMap.hom.toAlgebra
          IsPurelyInseparable Z.functionField X.functionField)
    (hd : fieldDegree π = p ^ e) :
    ∃! c : ℤ, RealizesDegree k π p e c :=
  ⟨_, realizes_twistCorrection k π p e hp hd, fun _ hc ↦ RealizesDegree.eq k π p e hc⟩

end Ramification.Curve
