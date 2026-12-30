/-
Copyright (c) 2026 The Curves contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Ramification contributors
-/
module

public import Curves.StalkPowers

/-! # Stalk defects are colengths of normalized twists -/

@[expose] public section
noncomputable section

open CategoryTheory Limits AlgebraicGeometry TauCeti.AlgebraicGeometry MonoidalCategory
open AlgebraicGeometry.Scheme.Modules

universe u

namespace Curves.PowerSpan

open Module Modification

open ConstantExtension
open scoped TensorProduct
attribute [local instance] ConstantExtension.over

theorem projection_image (k K : Type u) [Field k] [Field K] [Algebra k K]
    (X : Scheme.{u}) [X.Over (Spec (.of k))] {C : Type u} [CommRing C]
    [Algebra k C] [Algebra K C] {p e : ℕ} [Fact p.Prime] [CharP k p]
    (hK : HasPowers (p ^ e) (algebraMap k K)) (y : base k K X)
    (u : (base k K X).presheaf.stalk y →ₗ[K] C) (hu : Function.Injective u)
    (i : X.presheaf.stalk (projection k K X y) ≃ₐ[k] C)
    (hi : ∀ d, u (((projection k K X).stalkMap y).hom d) = i d ^ p ^ e)
    (h : ∀ f : C →ₗ[K] C, ∃ a : C →ₗ[k] C, ∀ c, a c = f c) :
    LinearMap.range u = powers K (p ^ e) C ∧ Lifts K (p ^ e) C := by
  let t := stalkTensor k K X hK y
  have ht : ∀ d, (u.comp t.toLinearMap) (1 ⊗ₜ[k] d) = i.toRingEquiv d ^ p ^ e := by
    intro d
    rw [LinearMap.comp_apply, AlgEquiv.toLinearMap_apply, stalkTensor_right]
    exact hi d
  refine ⟨?_, tensor_lifts i.toRingEquiv _ ht (hu.comp t.injective) i (fun _ ↦ rfl) h⟩
  have ht' : LinearMap.range t.toLinearMap = ⊤ := LinearMap.range_eq_top.mpr t.surjective
  rw [← tensor_range i.toRingEquiv _ ht, LinearMap.range_comp,
    ht', Submodule.map_top]

variable (k : Type u) [Field k] {X Z : Scheme.{u}}
  [X.Over (Spec (.of k))] [X.IsCurveOver k] [Z.Over (Spec (.of k))]
  (p e : ℕ) [Fact p.Prime] [CharP k p]
  [Algebra k k] (hK : HasPowers (p ^ e) (algebraMap k k))
  [Z.IsCurveOver k] [(base k k X).IsCurveOver k]
  (π : X ⟶ Z) [π.IsOver (Spec (.of k))] [IsDominant π]
  (ν : Z ⟶ base k k X) [ν.IsOver (Spec (.of k))] [IsModification ν]
  (hx : (p : Γ(X, ⊤)) = 0)
  (ha : π ≫ ν ≫ projection k k X = X.iterateFrobenius p hx e)

include hK ha in
theorem twist_range (x : X) :
    LinearMap.range ((stalkAlg k π x).toLinearMap.comp
      (stalkAlg k ν (π x)).toLinearMap) = powers k (p ^ e) (X.presheaf.stalk x) ∧
      Lifts k (p ^ e) (X.presheaf.stalk x) := by
  have : Surjective (projection k k X) :=
    ⟨(HasPowers.baseChange_homeomorph _ (square k k X) hK).surjective⟩
  obtain ⟨i, hi⟩ := composite_power k p e π ν _ hx ha x
  exact projection_image k k X hK _ _ (composite_injective k π ν x) i hi
    (fun f ↦ ⟨f, fun _ ↦ rfl⟩)

include hK ha in
theorem twist_defect (x : X) :
    defect k (p ^ e) (stalkAlg k π x) = LinearMap.range (stalkAlg k ν (π x)).toLinearMap :=
  defect_range _ _ (π.stalkMap_injective_of_isDominant x)
    (twist_range k p e hK π ν hx ha x).1

variable {W : Scheme.{u}} [W.Over (Spec (.of k))] (f : Z ⟶ W) [f.IsOver (Spec (.of k))]

omit [Algebra k k] [Z.IsCurveOver k] in
theorem stalk_range (z : Z) :
    let _ := (f.stalkMap z).hom.toAlgebra
    have := stalkTower f k z
    LinearMap.range (stalkAlg k f z).toLinearMap =
      (1 : Submodule (W.presheaf.stalk (f z)) (Z.presheaf.stalk z)).restrictScalars k := by
  intro _ _
  rw [Submodule.one_eq_range]
  rfl

variable [IsFinite ν]

include hK ha in
theorem twist_finite (hi : Function.Injective ν) (x : X) :
    FiniteDimensional k (Z.presheaf.stalk (π x) ⧸ defect k (p ^ e) (stalkAlg k π x)) := by
  rw [twist_defect k p e hK π ν hx ha, stalk_range k ν]
  exact finite_localQuotient ν k (π x) (fun _ h ↦ hi h)

include hK ha in
theorem twist_delta (hi : Function.Injective ν) (x : X) :
    localDefect k π (p ^ e) x = completedDelta ν k (π x) := by
  rw [(completed_spec ν k (π x) (fun _ h ↦ hi h)).2, localDefect,
    twist_defect k p e hK π ν hx ha, stalk_range k ν]
  rfl

end Curves.PowerSpan
