/-
Copyright (c) 2026 The Ramification contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Ramification contributors
-/
module

public import Ramification.RankOneLayer
public import Ramification.StalkLayer

/-! # Reduction of the filtration loss to the original normalization loss -/

@[expose] public section
noncomputable section

open CategoryTheory MonoidalCategory AlgebraicGeometry TauCeti.AlgebraicGeometry
open AlgebraicGeometry.Scheme.Modules Curves.Modification Module IsLocalRing

universe u

namespace Ramification.Normalization

open Curves.NormalizedModule

theorem moduleTerm_rankOne {k R B M : Type*} [Field k] [CommRing R] [CommRing B]
    [IsDomain B] [IsDiscreteValuationRing B] [Algebra R B] [Algebra k B]
    [AddCommGroup M] [Module R M] [Module.Finite R M] {A : Subalgebra k B}
    [FiniteDimensional k (B ⧸ A.toSubmodule)] [FiniteDimensional k (ResidueField B)]
    {q : ℕ} (p : Parameter A q) (e : M ≃ₗ[R] R) (ha : ∀ r, algebraMap R B r ∈ A) (t : ℝ) :
    (moduleTerm R M p).loss t = (finrank k (ResidueField B) : ℝ) * p.loss t := by
  have := finite R B M
  have := free R B M
  have ht := (rankOneEquiv B e).surjective.nontrivial
  rw [moduleTerm, dite_eq_left ht]
  exact Layer.weighted_rankOne _ _ _ (source_rankOne e ha) t

end Ramification.Normalization

namespace Ramification.Curve

variable (k : Type u) [Field k] {V W : Scheme.{u}}
  [V.Over (Spec (.of k))] [V.IsCurveOver k] [IsRegular V]
  [W.Over (Spec (.of k))] [W.IsCurveOver k]
  (ν : V ⟶ W) [IsFinite ν] [IsModification ν] [ν.IsOver (Spec (.of k))]
  (q : ℕ) (hi : Function.Injective ν) (hq : 0 < q) (hp : StalkPowers ν q)

open Curves.GenericFiltration

variable {T : Scheme.{u}} [IrreducibleSpace T] [IsLocallyNoetherian T]
  (i : W ⟶ T) (x : closedPoints V) (j : ℕ)

variable [IsReduced T] (hinj : ∀ y, Function.Injective (toGeneric T y))

include hinj

theorem stalkLayer_reduced (t : ℝ) :
    (stalkLayer k ν q hi hq hp i x 0).loss t =
      (finrank k (V.residueField x.val) : ℝ) * normalizationLocalLoss ν q k hi hq hp x t := by
  have := Curves.closedPoint_dvr k x
  have : Module.Finite k (ResidueField (V.presheaf.stalk x.val)) :=
    Curves.finite_residueField k x
  have := (completed_spec ν k x.val (fun _ h ↦ hi h)).1
  have := Module.Finite.equiv (residueEquiv k (V.presheaf.stalk x.val)).toLinearEquiv
  let z := IsDiscreteValuationRing.exists_irreducible (completedStalk x.val)
  let r := Normalization.Parameter.ofUniformizer hq (completed_powers ν q k hi hp x)
    z.choose z.choose_spec
  let _ := layerAction ν i x
  let y := i (ν x.val)
  have := finite_piece T y 0
  have he : finrank k (V.residueField x.val) = finrank k (ResidueField (completedStalk x.val)) :=
    (residueEquiv k (V.presheaf.stalk x.val)).toLinearEquiv.finrank_eq
  have hl : normalizationLocalLoss ν q k hi hq hp x = r.loss := Normalization.loss_eq _ _ r
  rw [he, hl]
  exact Normalization.moduleTerm_rankOne r (pieceZero T y (hinj y))
    (fun a ↦ of_mem_completedBase ν k x.val (i.stalkMap (ν x.val) a)) t

theorem globalLayer_reduced :
    (globalLayer k ν q hi hq hp i 0).loss = normalizationLoss ν q k hi hq hp := by
  funext t
  rw [globalLayer_loss, normalizationLoss]
  exact finsum_congr fun x ↦ stalkLayer_reduced k ν q hi hq hp i x hinj t

theorem filtrationTerm_reduced :
    (filtrationTerm k ν q hi hq hp i).loss = normalizationLoss ν q k hi hq hp := by
  rw [← globalLayer_reduced k ν q hi hq hp i hinj]
  funext t
  simp [filtrationTerm, depth_one, LayerTerm.sum]

theorem filtrationTerm_colength :
    ((filtrationTerm k ν q hi hq hp i).colength : ℤ) =
      eulerCharBelow k V (𝟙_ V.Modules) 2 - eulerCharBelow k W (𝟙_ W.Modules) 2 := by
  have h := (filtrationTerm k ν q hi hq hp i).slope
  rw [filtrationTerm_reduced k ν q hi hq hp i hinj] at h
  have he := h.unique (hasDerivAt_normalizationLoss ν q k hi hq hp)
  rw [← Int.cast_sub] at he
  exact_mod_cast he

end Ramification.Curve
