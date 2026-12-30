/-
Copyright (c) 2026 The Curves contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Ramification contributors
-/
module

public import Curves.PerfectParameter
public import Curves.CompletedDelta

/-! # Perfect parameter quotients in completed modifications -/

@[expose] public section
noncomputable section

open CategoryTheory AlgebraicGeometry MonoidalCategory IsLocalRing
open AlgebraicGeometry.Scheme.Modules TauCeti.AlgebraicGeometry

universe u

namespace Curves.Modification

theorem perfect_completedImage (A B : Type u) [CommRing A] [CommRing B]
    [IsLocalRing A] [IsLocalRing B] [Algebra A B] [IsLocalHom (algebraMap A B)]
    [Module.Finite A B] [IsNoetherianRing A] [FaithfulSMul A B]
    (k : Type u) [Field k] [Algebra k A] [Algebra k B] [IsScalarTower k A B]
    (h : PerfectParameter k A) : PerfectParameter k (completedImage A B k) :=
  h.completion.congr (AlgEquiv.ofInjective ((completedMap A B).restrictScalars k)
    (completedMap_injective A B))

variable {V W : Scheme.{u}} (f : V ⟶ W) (k : Type u) [Field k]
  [V.Over (Spec (.of k))] [W.Over (Spec (.of k))] [f.IsOver (Spec (.of k))]

variable [IsFinite f] [IsModification f] [W.IsCurveOver k] [IsIntegral V]

theorem perfect_completedBase (x : V) (h : ∀ y, f y = f x → y = x)
    (hp : PerfectParameter k (W.presheaf.stalk (f x))) :
    PerfectParameter k (completedBase f k x) := by
  have := Scheme.IsCurveOver.isNoetherian k W
  let _ := (f.stalkMap x).hom.toAlgebra
  have := stalkTower f k x
  have : IsLocalHom (algebraMap (W.presheaf.stalk (f x)) (V.presheaf.stalk x)) :=
    inferInstanceAs (IsLocalHom (f.stalkMap x).hom)
  have := finite_stalkMap f k x h
  let A := W.presheaf.stalk (f x)
  let B := V.presheaf.stalk x
  have : FaithfulSMul A B := (faithfulSMul_iff_algebraMap_injective A B).mpr
    (f.stalkMap_injective_of_isDominant x)
  exact perfect_completedImage A B k hp

end Curves.Modification
