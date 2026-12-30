/-
Copyright (c) 2026 The Curves contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Ramification contributors
-/
module

public import Curves.LocalDelta
public import Curves.CompletedQuotient
public import TauCeti.RingTheory.AdicCompletion.DiscreteValuationRing
public import TauCeti.RingTheory.AdicCompletion.Algebra
/-! # The normalization colength formula on completed local rings -/

@[expose] public section
noncomputable section

open CategoryTheory AlgebraicGeometry MonoidalCategory IsLocalRing
open AlgebraicGeometry.Scheme.Modules TauCeti.AlgebraicGeometry

universe u

namespace Curves.Modification

/-- Taking the completion does not change the residue field as a ground field algebra. -/
def residueEquiv (k B : Type*) [Field k] [CommRing B] [IsLocalRing B] [IsNoetherianRing B]
    [Algebra k B] : ResidueField B ≃ₐ[k] ResidueField (AdicCompletion (maximalIdeal B) B) :=
  let T := AdicCompletion (maximalIdeal B) B
  { RingEquiv.ofBijective _ (AdicCompletion.residueField_map_bijective B) with
    commutes' := fun a ↦ by
      change ResidueField.map (algebraMap B T) (residue B (algebraMap k B a)) =
        residue T (algebraMap k T a)
      rw [ResidueField.map_residue, IsScalarTower.algebraMap_apply k B T] }

variable {V W : Scheme.{u}} (f : V ⟶ W) (k : Type u) [Field k]
  [V.Over (Spec (.of k))] [W.Over (Spec (.of k))] [f.IsOver (Spec (.of k))]

/-- The completed local ring at a point. -/
abbrev completedStalk (x : V) :=
  AdicCompletion (maximalIdeal (V.presheaf.stalk x)) (V.presheaf.stalk x)

/-- The image of the completed target stalk in the completed source stalk. -/
def completedBase (x : V) : Subalgebra k (completedStalk x) :=
  letI := (f.stalkMap x).hom.toAlgebra
  haveI := stalkTower f k x
  haveI : IsLocalHom (algebraMap (W.presheaf.stalk (f x)) (V.presheaf.stalk x)) :=
    inferInstanceAs (IsLocalHom (f.stalkMap x).hom)
  completedImage (W.presheaf.stalk (f x)) (V.presheaf.stalk x) k

/-- An element coming from the target stalk lies in the completed base. -/
theorem of_mem_completedBase (x : V) (a : W.presheaf.stalk (f x)) :
    algebraMap (V.presheaf.stalk x) (completedStalk x) (f.stalkMap x a) ∈ completedBase f k x := by
  let _ := (f.stalkMap x).hom.toAlgebra
  have := stalkTower f k x
  have : IsLocalHom (algebraMap (W.presheaf.stalk (f x)) (V.presheaf.stalk x)) :=
    inferInstanceAs (IsLocalHom (f.stalkMap x).hom)
  let A := W.presheaf.stalk (f x)
  let B := V.presheaf.stalk x
  refine ⟨AdicCompletion.of (maximalIdeal A) A a, ?_⟩
  change completedMap A B (AdicCompletion.of (maximalIdeal A) A a) = _
  rw [completedMap, AdicCompletion.mapₐ_of]
  rfl

/-- The completed local colength. -/
def completedDelta (x : V) : ℕ :=
  Module.finrank k (completedStalk x ⧸ (completedBase f k x).toSubmodule)

variable [IsFinite f] [IsModification f] [W.IsCurveOver k] [IsIntegral V]

theorem completed_spec (x : V) (h : ∀ y, f y = f x → y = x) :
    Module.Finite k (completedStalk x ⧸ (completedBase f k x).toSubmodule) ∧
      completedDelta f k x = localDelta f k x := by
  have := Scheme.IsCurveOver.isNoetherian k W
  let _ := (f.stalkMap x).hom.toAlgebra
  have := stalkTower f k x
  have : IsLocalHom (algebraMap (W.presheaf.stalk (f x)) (V.presheaf.stalk x)) :=
    inferInstanceAs (IsLocalHom (f.stalkMap x).hom)
  have := finite_stalkMap f k x h
  have := finite_localQuotient f k x h
  let A := W.presheaf.stalk (f x)
  let B := V.presheaf.stalk x
  have : FaithfulSMul A B := (faithfulSMul_iff_algebraMap_injective A B).mpr
    (f.stalkMap_injective_of_isDominant x)
  let e := completedColengthEquiv A B k
  exact ⟨Module.Finite.equiv e, e.finrank_eq.symm⟩

theorem completedDelta_finite_support (hi : Function.Injective f) :
    (Function.support fun x : closedPoints V ↦ completedDelta f k x.val).Finite := by
  simp only [fun x ↦ (completed_spec f k x (fun _ h ↦ hi h)).2]
  exact localDelta_finite_support f k hi

/-- For a finite modification injective on points, the Euler characteristic
increase is the sum of colengths of the inclusions of completed local rings. -/
theorem euler_sub_eq_sum_completedDelta (hi : Function.Injective f) :
    eulerCharBelow k V (𝟙_ V.Modules) 2 - eulerCharBelow k W (𝟙_ W.Modules) 2 =
      ∑ᶠ x : closedPoints V, (completedDelta f k x.val : ℤ) := by
  rw [euler_sub_eq_sum_localDelta f k hi]
  refine finsum_congr fun x ↦ ?_
  rw [(completed_spec f k x.val (fun _ h ↦ hi h)).2]

end Curves.Modification
