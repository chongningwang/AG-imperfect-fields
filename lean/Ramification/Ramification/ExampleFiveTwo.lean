/-
Copyright (c) 2026 The Ramification contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Ramification contributors
-/
module

public import Ramification.EightCover
public import Ramification.EightRecovery
public import Ramification.PureLinear
public import Ramification.FourMarks

/-! # Example 5.2. A degree-eight cover and reconstruction from three observations -/

@[expose] public section
noncomputable section

open CategoryTheory AlgebraicGeometry TauCeti TauCeti.AlgebraicGeometry Module IsLocalRing
open Curves Curves.Cover Curves.Modification Ramification.Curve

universe u

namespace Ramification.Five

variable {k : Type u} [Field k]

attribute [local instance] line_regular lineModel_regular Curves.ConstantExtension.over
open Curves.ConstantExtension IntermediateField

section
variable [CharP k 2] {X Y : Scheme.{u}}
  [X.Over (Spec (.of k))] [X.IsCurveOver k] [IsRegular X]
  [Y.Over (Spec (.of k))] [Y.IsCurveOver k] [IsRegular Y]
  (f : X ⟶ Y) [IsDominant f] [IsFinite f] [f.IsOver (Spec (.of k))]
  [GeometricallyIntegral (X ↘ Spec (.of k))]

theorem reconstruction (hd : let _ := f.functionFieldMap.hom.toAlgebra
    Field.finInsepDegree Y.functionField X.functionField = 8)
    (hb : ∀ d ∈ geometricDeltas k X, 2 * d < 8) :
    observations (coverLoss k f (fun _ ↦ inferInstance)) ↔ geometricDeltas k X = {1, 1, 2} :=
  recover (recovery_data k f (p := 2) (e := 3) (by decide) hd hb)
    (fun d h ↦ ⟨geometricDeltas_pos k X d h, hb d h⟩)

theorem loss (hd : pureDegree f 8) (h : geometricDeltas k X = {1, 1, 2}) :
    coverLoss k f (fun _ ↦ inferInstance) = (fun t ↦ 2 * ell 1 t + ell 2 t) ∧
      observations (coverLoss k f (fun _ ↦ inferInstance)) := by
  have hb : ∀ d ∈ geometricDeltas k X, 2 * d < 8 := by
    rw [h]
    norm_num
  refine ⟨?_, (reconstruction f hd.2 hb).mpr h⟩
  have he := loss_mix (recovery_data k f (p := 2) (e := 3) (by decide) hd.2 hb)
    (fun d hm ↦ ⟨geometricDeltas_pos k X d hm, hb d hm⟩)
  let _ := f.functionFieldMap.hom.toAlgebra
  obtain ⟨d⟩ := exists_separableFactor k f
  let _ := d.overK
  have := d.curve
  have := d.regular
  have := d.hOver
  have := d.hFinite
  have := d.hDominant
  have hs := inseparable_of_degree k f (p := 2) (e := 3) (by decide) (by decide) hd.2
  have hz := (degree_one k d.h d.separable (d.degree.trans hd.1)).1
  rw [normalizationPart, separablePart_eq k f hs d, hz, sub_zero, h] at he
  rw [he]
  funext t
  norm_num [mix, Multiset.count_cons]

end

def Realization (a b : k) : Prop :=
  ∃ (E : Type u) (_ : Field E) (_ : Algebra k E) (_ : Algebra (RatFunc k) E)
    (_ : IsScalarTower k (RatFunc k) E) (_ : FiniteDimensional (RatFunc k) E) (y : E)
    (_ : GeometricallyIntegral (lineModel k E ↘ Spec (.of k)))
    (f : lineModel k E ⟶ projectiveLine k) (_ : IsDominant f) (_ : IsFinite f)
    (_ : f.IsOver (Spec (.of k))),
    y ^ 2 = algebraMap (RatFunc k) E (rad a b) ∧ adjoin (RatFunc k) {y} = ⊤ ∧
    lineEquiv k E (f.functionFieldMap.hom ((projectiveLine.functionFieldEquiv k).symm
      RatFunc.X)) = algebraMap (RatFunc k) E (RatFunc.X ^ 4) ∧ pureDegree f 8 ∧
    geometricDeltas k (lineModel k E) = {1, 1, 2} ∧
    coverLoss k f (fun _ ↦ inferInstance) = (fun t ↦ 2 * ell 1 t + ell 2 t) ∧
    observations (coverLoss k f (fun _ ↦ inferInstance))

theorem realize [CharP k 2] {a b : k} (ha : ∀ d : k, d ^ 2 + a ≠ 0)
    (hb : b ≠ 0) (hb' : b ≠ 1) : Realization a b := by
  obtain ⟨E, _, _, _, _, _, y, hy, hg⟩ := model a b
  have := geometric hy hg
  obtain ⟨f, _, _, _, hd, hx⟩ := cover hy hg
  have he := geometric_table hy hg ha hb hb'
  exact ⟨E, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance, y,
    inferInstance, f, inferInstance, inferInstance, inferInstance, hy, hg, hx, hd, he, loss f hd he⟩

theorem exampleFiveTwo [CharP k 2] {b : k} (hb : b ≠ 0) (hb' : b ≠ 1) :
    Realization RatFunc.X (RatFunc.C b) := by
  apply realize
  · intro x
    simpa using Four.plus_constant (0 : k) x
  · exact (map_ne_zero RatFunc.C).mpr hb
  · exact fun h ↦ hb' (RatFunc.C_injective (h.trans (map_one RatFunc.C).symm))


end Ramification.Five
