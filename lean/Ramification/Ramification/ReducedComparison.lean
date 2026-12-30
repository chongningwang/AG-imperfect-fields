/-
Copyright (c) 2026 The Ramification contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Ramification contributors
-/
module

public import Ramification.ReducedLayer
public import Ramification.NormalizationTarget
public import Ramification.TwistLayers
public import Ramification.LayerCorrection
public import TauCeti.AlgebraicGeometry.Morphisms.Modification.Composition

/-! # Comparison with any regular modification of a reduced twist -/

@[expose] public section
noncomputable section

open CategoryTheory MonoidalCategory AlgebraicGeometry TauCeti.AlgebraicGeometry
open AlgebraicGeometry.Scheme.Modules Curves.Modification Module IsLocalRing

universe u

namespace Ramification.Curve

open Curves.ConstantExtension Curves.GenericFiltration
attribute [local instance] Curves.ConstantExtension.over

variable (k K : Type u) [Field k] [Field K] [Algebra k K]
  (C : Scheme.{u}) [C.Over (Spec (.of k))] [C.IsCurveOver k] [IsRegular C]
  {p e : ℕ} [ExpChar k p] (hK : Curves.HasPowers (p ^ e) (algebraMap k K))

variable [IsReduced (base k K C)] [(base k K C).IsCurveOver K]
  {Z : Scheme.{u}} [Z.Over (Spec (.of K))] [Z.IsCurveOver K] [IsRegular Z]
  (μ : Z ⟶ base k K C) [IsFinite μ] [IsModification μ] [μ.IsOver (Spec (.of K))]
  (hm : Function.Injective μ) (hu : StalkPowers μ (p ^ e))

theorem constantLayers_reduced :
    (constantLayers k K C hK).loss =
      normalizationLoss μ (p ^ e) K hm (pow_pos (expChar_pos k p) e) hu := by
  let T := base k K C
  have := irreducible k K C hK
  have := base_noetherian k K C
  let W := T.nilradical.subscheme
  have := reduction_curve k K C hK
  let ν := (W.fromSpecStalk (genericPoint W)).fromNormalization
  have := isFinite_fromNormalization_fromSpecStalk_genericPoint_of_locallyOfFiniteType
    (W ↘ Spec (.of K))
  let _ : ((W.fromSpecStalk (genericPoint W)).normalization).Over (Spec (.of K)) :=
    ⟨ν ≫ W ↘ Spec (.of K)⟩
  have : ν.IsOver (Spec (.of K)) := ⟨rfl⟩
  have := Scheme.IsCurveOver.isRegular_normalization (X := W) K
  have h := reduction_powers k K C hK ν
  let i := T.nilradical.subschemeι
  have := reduction_surjective T
  have : IsIso i := isIso_of_isClosedImmersion_of_surjective i
  have hi : Function.Injective (ν ≫ i) := i.injective.comp h.1
  have hp : StalkPowers ν (p ^ e) := fun x ↦ h.2 x.val
  have hw : StalkPowers (ν ≫ i) (p ^ e) := powers_post ν _ hp i
  let hq := pow_pos (expChar_pos k p) e
  exact (filtrationTerm_reduced K ν _ h.1 hq hp i (generic_injective k K C hK)).trans
    ((normalizationLoss_post K ν _ h.1 hq hp i hi hw).trans
      (normalizationLoss_models K (ν ≫ i) _ hi hq hw μ hm hu))

include μ hm hu in
theorem constantLayers_colength :
    ((constantLayers k K C hK).colength : ℤ) =
      eulerCharBelow K Z (𝟙_ Z.Modules) 2 - eulerCharBelow k C (𝟙_ C.Modules) 2 := by
  have h := (constantLayers k K C hK).slope
  rw [constantLayers_reduced k K C hK μ hm hu] at h
  have he := h.unique (hasDerivAt_normalizationLoss μ _ K hm _ hu)
  rw [Curves.ConstantExtension.euler k K C, ← Int.cast_sub] at he
  exact_mod_cast he

theorem constantLayers_correction :
    (constantLayers k K C hK).corrected
        (eulerCharBelow K Z (𝟙_ Z.Modules) 2 - eulerCharBelow k C (𝟙_ C.Modules) 2) =
      normalizationLoss μ (p ^ e) K hm (pow_pos (expChar_pos k p) e) hu := by
  funext x
  rw [LayerTerm.corrected, constantLayers_colength k K C hK μ hm hu, sub_self, Int.cast_zero,
    zero_mul, add_zero, constantLayers_reduced k K C hK μ hm hu]

section Frobenius

variable (X : Scheme.{u}) [X.Over (Spec (.of k))] [X.IsCurveOver k] [IsRegular X]
  (p e : ℕ) [Fact p.Prime] [CharP k p]

theorem twistLayers_reduced :
    let _ : Algebra k k := (iterateFrobenius k p e).toAlgebra
    ∀ [IsReduced (base k k X)] [(base k k X).IsCurveOver k]
      {V : Scheme.{u}} [V.Over (Spec (.of k))] [V.IsCurveOver k] [IsRegular V]
      (ν : V ⟶ base k k X) [IsFinite ν] [IsModification ν] [ν.IsOver (Spec (.of k))]
      (hi : Function.Injective ν) (hp : StalkPowers ν (p ^ e)),
      (twistLayers k X p e).loss =
        normalizationLoss ν (p ^ e) k hi (pow_pos (expChar_pos k p) e) hp := by
  intro _ _ _ V _ _ _ ν _ _ _ hi hp
  exact constantLayers_reduced k k X (frobenius_powers k p e) ν hi hp

theorem twistLayers_correction :
    let _ : Algebra k k := (iterateFrobenius k p e).toAlgebra
    ∀ [IsReduced (base k k X)] [(base k k X).IsCurveOver k]
      {V : Scheme.{u}} [V.Over (Spec (.of k))] [V.IsCurveOver k] [IsRegular V]
      (ν : V ⟶ base k k X) [IsFinite ν] [IsModification ν] [ν.IsOver (Spec (.of k))]
      (hi : Function.Injective ν) (hp : StalkPowers ν (p ^ e)),
      (twistLayers k X p e).corrected
          (eulerCharBelow k V (𝟙_ V.Modules) 2 - eulerCharBelow k X (𝟙_ X.Modules) 2) =
        normalizationLoss ν (p ^ e) k hi (pow_pos (expChar_pos k p) e) hp := by
  intro _ _ _ V _ _ _ ν _ _ _ hi hp
  exact constantLayers_correction k k X (frobenius_powers k p e) ν hi hp

end Frobenius

end Ramification.Curve
