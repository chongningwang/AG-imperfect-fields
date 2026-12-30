/-
Copyright (c) 2026 The Curves contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Ramification contributors
-/
module

public import Curves.TateDegree
public import Curves.FiniteAdjunction
public import Curves.HeightOne.Adjunction

/-! # Tate divisibility for finite purely inseparable covers -/

@[expose] public section
noncomputable section

open CategoryTheory MonoidalCategory AlgebraicGeometry TauCeti.AlgebraicGeometry
open Surfaces.Red Surfaces.Red.Canonical SchemeWeilDivisor Scheme.Modules

universe u

namespace Curves.Cover

variable (k : Type u) [Field k] (p : ℕ) [Fact p.Prime] [CharP k p]

theorem heightOneCongruence : HeightOneCongruence k p := by
  intro X Y _ _ _ _ _ _ f _ _ _ h
  have hp := (Fact.out : p.Prime).pos
  apply tate_of_pushforward k f (Fact.out : p.Prime).one_lt h
  intro _ _ _ _ _ D dual
  have height := h.stalk f
  obtain ⟨tr, bij⟩ := relative_adjunction f (height_homeomorph f hp height) hp height rfl dual
  apply Projection.dualIso_of_adjunction f tr _ bij
  rw [← toInvertibleSheaf_obj (Scheme.IsCurveOver.coheight_le_one (k := k))]
  exact ⟨inferInstance, inferInstance⟩

variable {X Y : Scheme.{u}}
  [X.Over (Spec (.of k))] [X.IsCurveOver k] [IsRegular X]
  [Y.Over (Spec (.of k))] [Y.IsCurveOver k] [IsRegular Y]
  (f : X ⟶ Y) [IsDominant f] [IsFinite f] [f.IsOver (Spec (.of k))]

theorem tate_euler {e : ℕ} (h : FieldPowers f (p ^ e)) :
    (↑(p - 1) : ℤ) ∣ 2 * (eulerCharBelow k Y (𝟙_ Y.Modules) 2 -
      eulerCharBelow k X (𝟙_ X.Modules) 2) :=
  HeightOneCongruence.iterate (heightOneCongruence k p) f h

variable [GeometricallyIntegral (X ↘ Spec (.of k))]

theorem tate_genus (h : let _ := f.functionFieldMap.hom.toAlgebra
                        IsPurelyInseparable Y.functionField X.functionField) :
    p - 1 ∣ 2 * (X.genus k - Y.genus k) :=
  HeightOneCongruence.pure (heightOneCongruence k p) f h

omit [f.IsOver (Spec (.of k))] in
theorem tate_factor (d : SeparableFactor k f) :
    let _ := f.functionFieldMap.hom.toAlgebra
    let _ := d.overK
    let _ := d.curve
    p - 1 ∣ 2 * (X.genus k - d.Z.genus k) :=
  HeightOneCongruence.factor (heightOneCongruence k p) f d

end Curves.Cover
