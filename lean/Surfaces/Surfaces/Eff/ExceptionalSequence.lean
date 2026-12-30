/-
Copyright (c) 2026 The Surfaces contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Surfaces contributors
-/
module

public import Surfaces.Eff.DivisorPowers

/-! # The exceptional divisor sequence on the blowup of a closed point -/

public section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry
open Scheme.Modules MonoidalCategory Surfaces.Red

namespace Surfaces.Eff

universe u

open CartierResidue

variable {k : Type u} [Field k] {Y : Scheme.{u}} [Y.Over (Spec (.of k))]

/-- The exact sequence and the adjoint form of every exceptional layer.
The center may be any closed point of a rational model. -/
theorem RationalModel.exceptional_sequence (h : RationalModel (Y ↘ Spec (.of k)))
    (y : Y) (cl : IsClosed {y}) (U : Y.affineOpens) (hy : y ∈ U.val) :
    let J := (Y.fromSpecResidueField y).ker
    let f := J.blowupToBase
    let V := f ⁻¹ᵁ U.val
    let I := J.comap f
    let i := (I.comap V.ι).subschemeι ≫ V.ι
    let d : I.IsEffectiveCartier := J.isEffectiveCartier_comap_blowupToBase
    let _ : J.blowup.Over (Spec (.of k)) := ⟨f ≫ Y ↘ Spec (.of k)⟩
    ∀ (N : J.blowup.Modules) [N.IsFinitePresentation], DualizingAt k J.blowup 2 N →
      let T := N ⊗ d.toInvertibleSheaf.dual.obj
      (∃ z : inclusion I (twistAdj I d) N ≫
          (pullbackPushforwardAdjunction i).unit.app T = 0,
        (ShortComplex.mk _ _ z).ShortExact) ∧
      (∀ n, Nonempty (vanishingOrder i N n ≅ (I ^ n).sheaf ⊗ N)) ∧
      ∀ n, Nonempty ((pullback i).obj (vanishingOrder i N n) ≅
        (pullback i).obj (I ^ (n + 1)).sheaf ⊗ (pullback i).obj T) := by
  intro J f V I i d over N fp can T
  have sub : (I.support : Set J.blowup) ⊆ V := by
    have eq : (J.support : Set Y) = {y} := (Y.fromSpecResidueField y).support_ker.trans
      (by rw [Scheme.range_fromSpecResidueField, cl.closure_eq])
    unfold I
    rw [Scheme.IdealSheafData.support_comap]
    intro x hx
    change f x ∈ (J.support : Set Y) at hx
    rw [eq, Set.mem_singleton_iff] at hx
    exact show f x ∈ U.val from hx.symm ▸ hy
  have : IsClosedImmersion i := restricted_closed I V sub
  obtain ⟨e, fac⟩ := neighborhood_iso I V sub
  have := (h.point y cl).2.proper
  have := isNoetherian_of_finiteType (f ≫ Y ↘ Spec (.of k))
  have two : ∀ A : I.subscheme.Modules, A.IsQuasicoherent → Subsingleton (Cohomology A 2) := by
    let _ := point_maximal y cl U hy
    let _ := Ideal.Quotient.field (J.ideal U)
    let K := Γ(Y, U.val) ⧸ J.ideal U
    obtain ⟨es, proper, dim, ample, _⟩ := h.exceptional_duality y cl U hy
    intro A qc
    exact compare_two e (fun B _ ↦ curve_two (K := K) ample dim B) A
  have : ((tensorRight d.toInvertibleSheaf.dual.obj).obj N).IsFinitePresentation :=
    @TauCeti.SheafOfModules.isFinitePresentation_tensorObj _ _ _ _ J.blowup.sheaf _ _
      fp (InvertibleSheaf.isFinitePresentation_obj d.toInvertibleSheaf.dual)
  obtain ⟨z, ex⟩ := divisor_sequence I (twistAdj I d) d can two
  exact ⟨compare_sequence e _ i fac _ z ex,
    fun n ↦ (order_power I d e i fac N (regular_dualizing I can two d) n).1,
    order_adjoint I d can two e i fac⟩

end Surfaces.Eff
