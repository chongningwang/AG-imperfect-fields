/-
Copyright (c) 2026 The Curves contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Curves contributors
-/
module

public import Curves.GenericPushout
public import Curves.TwistModification
public import Curves.TraceFormula

/-! # Degree of the lift to the normalized twist -/

@[expose] public section
noncomputable section

open CategoryTheory Limits AlgebraicGeometry TauCeti.AlgebraicGeometry

universe u

namespace Curves.Cover

open ConstantExtension
attribute [local instance] ConstantExtension.over

variable (k : Type u) [Field k] {X Z V : Scheme.{u}}
  [X.Over (Spec (.of k))] [X.IsCurveOver k] [Z.Over (Spec (.of k))] [Z.IsCurveOver k]
  [V.Over (Spec (.of k))] [V.IsCurveOver k] [∀ v : V, IsRegularLocalRing (V.presheaf.stalk v)]
  (π : X ⟶ Z) [π.IsOver (Spec (.of k))] [IsDominant π]
  (p : ℕ) [Fact p.Prime] [CharP k p] (e : ℕ)
  [Algebra k k] (hK : HasPowers (p ^ e) (algebraMap k k))
  [IrreducibleSpace (base k k X)] (j : V ⟶ base k k X) [IsDominant j]
  [j.IsOver (Spec (.of k))] (ρ : Z ⟶ V) [IsDominant ρ] [ρ.IsOver (Spec (.of k))]

omit [∀ v : V, IsRegularLocalRing (V.presheaf.stalk v)] [CharP k p] in
theorem twist_constants (c : k) :
    π.functionFieldMap.hom (ρ.functionFieldMap.hom (j.functionFieldMap.hom
      (Scheme.baseRingToStalk k (base k k X) (genericPoint _) c))) =
        algebraMap k X.functionField c := by
  exact (congrArg (fun z ↦ π.functionFieldMap (ρ.functionFieldMap z))
    (generic_constants k j c)).trans ((congrArg (fun z ↦ π.functionFieldMap z)
      (ρ.functionFieldMap_algebraMap k c)).trans (π.functionFieldMap_algebraMap k c))

omit [∀ v : V, IsRegularLocalRing (V.presheaf.stalk v)] [π.IsOver (Spec (.of k))]
    [j.IsOver (Spec (.of k))] [ρ.IsOver (Spec (.of k))] in
theorem twist_powers [IsDominant (projection k k X)] (hx : (p : Γ(X, ⊤)) = 0)
    (fac : π ≫ ρ ≫ j ≫ projection k k X = X.iterateFrobenius p hx e) (x : X.functionField) :
    π.functionFieldMap.hom (ρ.functionFieldMap.hom (j.functionFieldMap.hom
      ((projection k k X).functionFieldMap x))) = x ^ p ^ e := by
  have := charP_of_injective_algebraMap (algebraMap k X.functionField).injective p
  have h := pullback_powers k p e hx _ fac x
  simp only [Scheme.Hom.functionFieldMap_comp] at h
  exact h

include hK in
theorem twist_length [IsFinite ρ] (hs : Function.Surjective j.functionFieldMap.hom)
    (hd : fieldDegree π = p ^ e) (hx : (p : Γ(X, ⊤)) = 0)
    (fac : π ≫ ρ ≫ j ≫ projection k k X = X.iterateFrobenius p hx e) :
    let A := (base k k X).functionField
    (Module.length A A).toNat = fieldDegree ρ := by
  have : Surjective (projection k k X) :=
    ⟨(HasPowers.baseChange_homeomorph _ (square k k X) hK).surjective⟩
  have := flat k ρ
  exact GenericLength.tensor_length j.functionFieldMap.hom ρ.functionFieldMap.hom
    π.functionFieldMap.hom hs (finiteExtension ρ) k k _ _ (generic_pushout k k X hK)
    (RingEquiv.refl k) hK hd (twist_powers k π p e j ρ hx fac) (twist_constants k π j ρ)
    Scheme.IsCurveOver.isFunctionField

end Curves.Cover
