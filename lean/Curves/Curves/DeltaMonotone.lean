/-
Copyright (c) 2026 The Curves contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Ramification contributors
-/
module

public import Curves.DeltaAdditivity
public import Curves.DualEuler
public import TauCeti.AlgebraicGeometry.Modules.Pullback.Basic
public import Mathlib.CategoryTheory.Abelian.CommSq

/-! # Pointwise comparison with the full normalization -/

@[expose] public section
noncomputable section

open CategoryTheory Limits AlgebraicGeometry TauCeti.AlgebraicGeometry MonoidalCategory
open AlgebraicGeometry.Scheme.Modules

universe u

namespace Curves.Modification

attribute [local instance] Curves.stalkModule

variable {V W Z : Scheme.{u}} (f : V ⟶ W) (g : Z ⟶ V)

theorem quotient_mono [QuasiCompact g] [IsSchemeTheoreticallyDominant g] :
    ∃ φ : quotient f ⟶ quotient (g ≫ f), Mono φ := by
  let t : 𝟙_ W.Modules ⟶ (pushforward f).obj (𝟙_ V.Modules) :=
    SheafOfModules.unitToPushforwardObjUnit f.toRingCatSheafHom
  let b : 𝟙_ W.Modules ⟶ (pushforward (g ≫ f)).obj (𝟙_ Z.Modules) :=
    SheafOfModules.unitToPushforwardObjUnit (g ≫ f).toRingCatSheafHom
  let a : 𝟙_ V.Modules ⟶ (pushforward g).obj (𝟙_ Z.Modules) :=
    SheafOfModules.unitToPushforwardObjUnit g.toRingCatSheafHom
  have : Mono a := g.mono_unitToPushforwardObjUnit
  let r : (pushforward f).obj (𝟙_ V.Modules) ⟶ (pushforward (g ≫ f)).obj (𝟙_ Z.Modules) :=
    (pushforward f).map a ≫ (pushforwardComp g f).hom.app (𝟙_ Z.Modules)
  have : Mono r := by unfold r; infer_instance
  have sq : IsPullback t (𝟙 _) r b :=
    IsPullback.of_vert_isIso_mono ⟨(unitToPushforwardObjUnit_comp g f).trans
      (Category.id_comp b).symm⟩
  exact ⟨_, Abelian.mono_cokernel_map_of_isPullback sq⟩

variable (k : Type u) [Field k] [W.Over (Spec (.of k))] [W.IsCurveOver k]
  [IsFinite f] [IsModification f]

theorem delta_le_comp [IsIntegral V] [IsFinite g] [IsModification g] (x : W) :
    delta f k x ≤ delta (g ≫ f) k x := by
  have := (isSchemeTheoreticallyDominant_iff_isDominant g).mpr inferInstance
  obtain ⟨φ, hφ⟩ := quotient_mono f g
  have := finite_stalk (g ≫ f) k x
  let : ∀ M : W.Modules, IsScalarTower k (W.presheaf.stalk x) (M.presheaf.stalk x) :=
    fun _ ↦ IsScalarTower.of_compHom _ _ _
  exact LinearMap.finrank_le_finrank_of_injective (f := (stalkMap φ x).restrictScalars k)
    (stalkMap_injective φ (app_injective_of_mono φ) x)

variable [V.Over (Spec (.of k))] [V.IsCurveOver k]

theorem normalization_factor :
    ∃ g : (W.fromSpecStalk (genericPoint W)).normalization ⟶ V,
      IsFinite g ∧ IsModification g ∧
        g ≫ f = (W.fromSpecStalk (genericPoint W)).fromNormalization := by
  let j := V.fromSpecStalk (genericPoint V)
  have := isFinite_fromNormalization_fromSpecStalk_genericPoint_of_locallyOfFiniteType
    (V ↘ Spec (.of k))
  obtain ⟨i, hi⟩ := normalization_iso (j.fromNormalization ≫ f) k
  exact ⟨i.inv ≫ j.fromNormalization, inferInstance, inferInstance, by
    rw [Category.assoc, ← hi, Iso.inv_hom_id_assoc]⟩

theorem delta_le_full (x : W) :
    let _ := isFinite_fromNormalization_fromSpecStalk_genericPoint_of_locallyOfFiniteType
      (W ↘ Spec (.of k))
    delta f k x ≤ delta (W.fromSpecStalk (genericPoint W)).fromNormalization k x := by
  intro _
  obtain ⟨g, _, _, he⟩ := normalization_factor f k
  have h := delta_le_comp f g k x
  exact he ▸ h

theorem delta_lt_of_normalization_bound {n : ℕ} (hn : 0 < n)
    (h : ∀ δ ∈ normalizationDeltas k W, 2 * δ < n) (x : closedPoints W) :
    2 * delta f k x.val < n := by
  have := isFinite_fromNormalization_fromSpecStalk_genericPoint_of_locallyOfFiniteType
    (W ↘ Spec (.of k))
  apply lt_of_le_of_lt (Nat.mul_le_mul_left 2 (delta_le_full f k x.val))
  by_cases hz : delta (W.fromSpecStalk (genericPoint W)).fromNormalization k x.val = 0
  · simpa only [hz, mul_zero] using hn
  exact h _ ((mem_deltas _ k _).mpr ⟨x, rfl, hz⟩)

end Curves.Modification
