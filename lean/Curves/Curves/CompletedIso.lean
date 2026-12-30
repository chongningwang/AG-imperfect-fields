/-
Copyright (c) 2026 The Curves contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Ramification contributors
-/
module

public import Curves.CompletedDelta

/-! # Completed images under an isomorphism of sources -/

@[expose] public section
noncomputable section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry IsLocalRing AdicCompletion

universe u

namespace Curves.Modification

variable {V W U : Scheme.{u}} (k : Type u) [Field k]
  [V.Over (Spec (.of k))] [W.Over (Spec (.of k))] [U.Over (Spec (.of k))]
  (f : V ⟶ W) [f.IsOver (Spec (.of k))]

def stalkAlg (x : V) : W.presheaf.stalk (f x) →ₐ[k] V.presheaf.stalk x := by
  let _ := (f.stalkMap x).hom.toAlgebra
  have := stalkTower f k x
  exact IsScalarTower.toAlgHom k _ _

theorem stalk_le (x : V) :
    maximalIdeal (W.presheaf.stalk (f x)) ≤
      (maximalIdeal (V.presheaf.stalk x)).comap (stalkAlg k f x) :=
  Ideal.map_le_iff_le_comap.mp (map_maximalIdeal_le (f.stalkMap x).hom)

def completedPull (x : V) : completedStalk (f x) →ₐ[k] completedStalk x :=
  mapₐ (stalkAlg k f x) (stalk_le k f x)

theorem completedBase_eq_range (x : V) :
    completedBase f k x = (completedPull k f x).range := by
  let _ := (f.stalkMap x).hom.toAlgebra
  have := stalkTower f k x
  have : IsLocalHom (algebraMap (W.presheaf.stalk (f x)) (V.presheaf.stalk x)) :=
    inferInstanceAs (IsLocalHom (f.stalkMap x).hom)
  unfold completedBase completedImage
  congr 1
  ext1 b
  exact mapₐ_congr (f₁ := Algebra.ofId (W.presheaf.stalk (f x)) (V.presheaf.stalk x))
    (hf₁ := Ideal.map_le_iff_le_comap.mp (map_maximalIdeal_le (f.stalkMap x).hom))
    (hf₂ := stalk_le k f x) (fun _ ↦ rfl) b

theorem completedPull_comp (g : W ⟶ U) [g.IsOver (Spec (.of k))] (x : V) :
    completedPull k (f ≫ g) x = (completedPull k f x).comp (completedPull k g (f x)) := by
  unfold completedPull
  erw [mapₐ_comp]
  ext1 b
  apply mapₐ_congr
  intro c
  exact ConcreteCategory.congr_hom (Scheme.Hom.stalkMap_comp f g x) c

variable [IsIso f]

/-- The isomorphism of completed local rings induced by a scheme isomorphism. -/
def completedIso (x : V) : completedStalk (f x) ≃ₐ[k] completedStalk x := by
  let e := AlgEquiv.ofBijective (stalkAlg k f x)
    (asIso (f.stalkMap x)).commRingCatIsoToRingEquiv.bijective
  exact congrₐ e (map_maximalIdeal_of_surjective e.toRingEquiv.toRingHom e.surjective)

/-- The image of the completed target stalk commutes with changing the source model. -/
theorem completedBase_map (g : W ⟶ U) [g.IsOver (Spec (.of k))] (x : V) :
    (completedBase g k (f x)).map (completedIso k f x).toAlgHom =
      completedBase (f ≫ g) k x := by
  rw [completedBase_eq_range, completedBase_eq_range, completedPull_comp]
  erw [AlgHom.range_comp]
  congr 1
  exact toAlgHom_congrₐ (AlgEquiv.ofBijective (stalkAlg k f x)
    (asIso (f.stalkMap x)).commRingCatIsoToRingEquiv.bijective)
    (map_maximalIdeal_of_surjective (f.stalkMap x).hom
      (asIso (f.stalkMap x)).commRingCatIsoToRingEquiv.surjective)

end Curves.Modification
