/-
Copyright (c) 2026 The Curves contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Ramification contributors
-/
module

public import Curves.SingletonStalk
public import Curves.CoverBranches

/-! # Local colengths of a finite modification with singleton fibers -/

@[expose] public section
noncomputable section

open CategoryTheory AlgebraicGeometry MonoidalCategory
open AlgebraicGeometry.Scheme.Modules TauCeti.AlgebraicGeometry

universe u

namespace Curves.Modification

attribute [local instance] Curves.stalkModule

variable {V W : Scheme.{u}} (f : V ⟶ W) (k : Type u) [Field k]
  [V.Over (Spec (.of k))] [W.Over (Spec (.of k))] [f.IsOver (Spec (.of k))]

/-- The action through the lower stalk agrees with the ground field action. -/
theorem stalkTower (x : V) :
    letI := (f.stalkMap x).hom.toAlgebra
    IsScalarTower k (W.presheaf.stalk (f x)) (V.presheaf.stalk x) := by
  let _ := (f.stalkMap x).hom.toAlgebra
  refine IsScalarTower.of_algebraMap_eq fun a ↦ ?_
  have h := congrArg Scheme.Hom.appTop
    (HomIsOver.comp_over (f := f) (S := Spec (.of k)))
  rw [Scheme.Hom.comp_appTop] at h
  change Scheme.baseRingToStalk k V x a =
    f.stalkMap x (Scheme.baseRingToStalk k W (f x) a)
  erw [Scheme.baseRingToStalk_apply, Scheme.baseRingToStalk_apply, f.germ_stalkMap_apply,
    baseRingToGlobalSections_apply, baseRingToGlobalSections_apply, ← h,
    ConcreteCategory.comp_apply]
  rfl

variable [IsFinite f]

/-- The local colength over the ground field at a source point. -/
def localDelta (x : V) : ℕ :=
  letI := (f.stalkMap x).hom.toAlgebra
  haveI := stalkTower f k x
  Module.finrank k (V.presheaf.stalk x ⧸
    (1 : Submodule (W.presheaf.stalk (f x)) (V.presheaf.stalk x)))

/-- The local ring quotient and the quotient sheaf stalk agree over the ground field. -/
def localEquiv (x : V) (h : ∀ y, f y = f x → y = x) :
    letI := (f.stalkMap x).hom.toAlgebra
    haveI := stalkTower f k x
    (quotient f).presheaf.stalk (f x) ≃ₗ[k] (V.presheaf.stalk x ⧸
      (1 : Submodule (W.presheaf.stalk (f x)) (V.presheaf.stalk x))) := by
  let _ := (f.stalkMap x).hom.toAlgebra
  have := stalkTower f k x
  have : IsScalarTower k (W.presheaf.stalk (f x)) ((quotient f).presheaf.stalk (f x)) :=
    IsScalarTower.of_compHom _ _ _
  exact (quotientStalkEquiv f x h).restrictScalars k

theorem delta_eq_localDelta (x : V) (h : ∀ y, f y = f x → y = x) :
    delta f k (f x) = localDelta f k x :=
  letI := (f.stalkMap x).hom.toAlgebra
  haveI := stalkTower f k x
  (localEquiv f k x h).finrank_eq

variable [IsModification f] [W.IsCurveOver k]

theorem finite_localQuotient (x : V) (h : ∀ y, f y = f x → y = x) :
    letI := (f.stalkMap x).hom.toAlgebra
    haveI := stalkTower f k x
    Module.Finite k (V.presheaf.stalk x ⧸
      (1 : Submodule (W.presheaf.stalk (f x)) (V.presheaf.stalk x))) := by
  let _ := (f.stalkMap x).hom.toAlgebra
  have := stalkTower f k x
  have := finite_stalk f k (f x)
  exact Module.Finite.equiv (localEquiv f k x h)

include k in
theorem finite_stalkMap (x : V) (h : ∀ y, f y = f x → y = x) :
    letI := (f.stalkMap x).hom.toAlgebra
    Module.Finite (W.presheaf.stalk (f x)) (V.presheaf.stalk x) := by
  let _ := (f.stalkMap x).hom.toAlgebra
  have := stalkTower f k x
  let R := W.presheaf.stalk (f x)
  let S := V.presheaf.stalk x
  let U : Submodule R S := 1
  have := finite_localQuotient f k x h
  have : Module.Finite R (S ⧸ U) := Module.Finite.of_restrictScalars_finite k _ _
  have : Module.Finite R U := by
    rw [show U = _ from Submodule.one_eq_range]
    infer_instance
  exact Module.Finite.of_submodule_quotient U

/-- A pointwise injective finite modification bijects the closed points. -/
def closedEquiv (hi : Function.Injective f) : closedPoints V ≃ closedPoints W := by
  refine Equiv.ofBijective (Cover.onClosed f) ⟨?_, ?_⟩
  · exact fun _ _ h ↦ Subtype.ext (hi (congrArg Subtype.val h))
  intro y
  have hs : Function.Surjective f :=
    Set.range_eq_univ.mp (f.isClosedMap.isClosed_range.dense_iff.mp f.denseRange)
  obtain ⟨x, hx⟩ := hs y.val
  let z := (Cover.closedFiberEquiv f y).symm ⟨x, hx⟩
  exact ⟨z.val, z.property⟩

theorem localDelta_finite_support (hi : Function.Injective f) :
    (Function.support fun x : closedPoints V ↦ localDelta f k x.val).Finite := by
  apply ((delta_finite_support f k).preimage (closedEquiv f hi).injective.injOn).subset
  intro x hx
  change delta f k (f x.val) ≠ 0
  rwa [delta_eq_localDelta f k x.val (fun _ h ↦ hi h)]

/-- Sum the local ring colengths over the source when the modification is injective
on points, as for a normalization after a purely inseparable extension of constants. -/
theorem euler_sub_eq_sum_localDelta [IsReduced V] (hi : Function.Injective f) :
    eulerCharBelow k V (𝟙_ V.Modules) 2 - eulerCharBelow k W (𝟙_ W.Modules) 2 =
      ∑ᶠ x : closedPoints V, (localDelta f k x.val : ℤ) := by
  rw [euler_sub_eq_sum_delta f k, ← finsum_comp_equiv (closedEquiv f hi)]
  refine finsum_congr fun x ↦ ?_
  exact congrArg Nat.cast (delta_eq_localDelta f k x.val (fun _ h ↦ hi h))

end Curves.Modification
