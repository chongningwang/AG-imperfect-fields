/-
Copyright (c) 2026 The Surfaces contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Surfaces contributors
-/
module

public import Surfaces.Eff.PencilTraceTest

/-! # Bounding the degree of a pencil by the first adjoint twist -/

public section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry TauCeti.AlgebraicGeometry
open Scheme.Modules MonoidalCategory projectiveLine
open TauCeti.AlgebraicGeometry.LineBundleClass

namespace Surfaces.Eff

universe u

namespace Pencil

open FiniteDuality

variable {K : Type u} [Field K] {E : Scheme.{u}} [E.Over (Spec (.of K))]
    (p : E ⟶ projectiveLine K) [IsFinite p] [p.IsOver (Spec (.of K))]

private theorem sum_rank (I : Type u) [Fintype I] :
    Module.finrank K (Cohomology (∐ fun _ : I ↦ (line K 0).obj) 0) = Fintype.card I := by
  let P := projectiveLine K
  let F := fun _ : I ↦ (line K 0).obj
  have : HasBiproduct F := HasBiproduct.of_hasCoproduct _
  obtain ⟨e⟩ := mk_eq_mk_iff.mp (show mk (line K 0) = mk (InvertibleSheaf.trivial P) by
    rw [line_class, zpow_zero, mk_trivial])
  let u := (cohomologyBaseLinearEquivOfIso K e 0).trans (cohomologyZeroTrivialLinearEquiv K)
  let d : Cohomology (∐ F) 0 ≃ₗ[K] (I → K) :=
    (cohomologyBaseLinearEquivOfIso K (biproduct.isoCoproduct F).symm 0).trans
      ((cohomologyBiproductLinearEquiv K F 0).trans (LinearEquiv.piCongrRight fun _ ↦ u))
  exact d.finrank_eq.trans (Module.finrank_pi _)

/-- If the adjoint twist is trivial, its sections contain one copy of the
constant field for each negative summand of the pencil algebra. -/
theorem adjoint_bound [Nonempty E] (con : Function.Surjective (baseRingToGlobalSections K E))
    {L W : E.Modules} [W.IsFinitePresentation] (hw : DualizingAt K E 1 W)
    (e : L ≅ (Scheme.Modules.pullback p).obj (twistOne K).obj)
    (s : (ShortComplex.cokernelSequence (unitMap p)).Splitting)
    {I : Type u} [Fintype I] (q : quotient p ≅ ∐ (fun _ : I ↦ (twistOne K).dual.obj))
    (triv : L ⊗ W ≅ 𝟙_ E.Modules) : Fintype.card I ≤ 1 := by
  obtain ⟨t, _, iso⟩ := duality p hw
  obtain ⟨a⟩ := dual_summands p s q (asIso (comparison p t))
  obtain ⟨b⟩ := layer_summands p a 1 e
  let A := (line K (1 - 2)).obj
  let B := ∐ fun _ : I ↦ (line K (1 - 1)).obj
  let D := (pushforward p).obj (𝟙_ E.Modules)
  let i : B ⟶ D := (biprod.inr : B ⟶ A ⊞ B) ≫ b.inv ≫ (pushforward p).map triv.hom
  have : Mono i := by unfold i; infer_instance
  have rank : Module.finrank K (Cohomology D 0) = 1 := by
    unfold D
    rw [(p.cohomologyPushforwardBaseLinearEquivOfIsAffineHom K _ 0).finrank_eq,
      ← (cohomologyBaseLinearEquivOfIso K (InvertibleSheaf.trivialObjIsoUnit E) 0).finrank_eq]
    exact finrank_cohomology_zero_trivial_eq_one_of_surjective K con
  have := Module.finite_of_finrank_pos (R := K) (M := Cohomology D 0) (by omega)
  have le := LinearMap.finrank_le_finrank_of_injective
    (f := cohomologyMapBaseLinear K _ i 0) (by
      rw [coe_cohomologyMapBaseLinear]
      exact cohomologyMap_injective i)
  rw [rank] at le
  exact (sum_rank (K := K) I).symm.trans_le le

end Pencil

end Surfaces.Eff
