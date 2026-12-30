/-
Copyright (c) 2026 The Ramification contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Ramification contributors
-/
module

public import Ramification.TheoremBOne
public import Ramification.BranchSum
public import Curves.GeometricGenus

/-! # Exact recovery below the genus modulus -/

@[expose] public section
noncomputable section

open CategoryTheory MonoidalCategory AlgebraicGeometry TauCeti.AlgebraicGeometry
open AlgebraicGeometry.Scheme.Modules Curves.Cover Curves.ConstantExtension

universe u

namespace Ramification.Curve

attribute [local instance] Curves.ConstantExtension.over

variable (k : Type u) [Field k] {X Y : Scheme.{u}}
  [X.Over (Spec (.of k))] [X.IsCurveOver k] [IsRegular X]
  [Y.Over (Spec (.of k))] [Y.IsCurveOver k] [IsRegular Y]
  (f : X ⟶ Y) [IsDominant f] [IsFinite f] [f.IsOver (Spec (.of k))]

variable [GeometricallyIntegral (X ↘ Spec (.of k))]

variable {p e : ℕ} [Fact p.Prime] [CharP k p]
  (he : 0 < e)
  (hd : let _ := f.functionFieldMap.hom.toAlgebra
        Field.finInsepDegree Y.functionField X.functionField = p ^ e)

variable (d : SeparableFactor k f)

omit [Fact p.Prime] in
theorem genus_lt_modulus {g : ℕ} (hp : p.Prime) (he : 0 < e)
    (hu : 2 * g < p ^ e * (p - 1)) : g < p ^ e * (p - 1) / 2 := by
  have := Nat.mul_div_cancel' (even_modulus hp he)
  omega

omit [IsRegular X] [IsRegular Y] [IsFinite f] [f.IsOver (Spec (.of k))]
  [GeometricallyIntegral (X ↘ Spec (.of k))] [CharP k p] in
include he in
theorem genusDrop_lt_modulus (hu : 2 * X.genus k < p ^ e * (p - 1)) :
    genusDrop k f d < p ^ e * (p - 1) / 2 :=
  lt_of_le_of_lt (genusDrop_le k f d) (genus_lt_modulus Fact.out he hu)


universe v

variable (l : Type v) [Field l] {U V : Scheme.{v}}
  [U.Over (Spec (.of l))] [U.IsCurveOver l] [IsRegular U]
  [V.Over (Spec (.of l))] [V.IsCurveOver l] [IsRegular V]
  (ψ : U ⟶ V) [IsDominant ψ] [IsFinite ψ] [ψ.IsOver (Spec (.of l))]
  [GeometricallyIntegral (U ↘ Spec (.of l))] [CharP l p]
  (d' : SeparableFactor l ψ)
  (hd' : let _ := ψ.functionFieldMap.hom.toAlgebra
         Field.finInsepDegree V.functionField U.functionField = p ^ e)
  (h : SameHigherOdd (coverLoss k f (fun _ ↦ inferInstance))
    (coverLoss l ψ (fun _ ↦ inferInstance)))

include hd he hd' h in
theorem genusDrop_recovery (hu : 2 * X.genus k < p ^ e * (p - 1))
    (hu' : 2 * U.genus l < p ^ e * (p - 1)) : genusDrop k f d = genusDrop l ψ d' := by
  have hm := (theoremB_one k f he hd d l ψ d' hd' h).2
  unfold Nat.ModEq at hm
  rwa [Nat.mod_eq_of_lt (genusDrop_lt_modulus k f he d hu),
    Nat.mod_eq_of_lt (genusDrop_lt_modulus l ψ he d' hu')] at hm

variable {a b : ℝ → ℝ} (hs : StableModel k f p e a (Curves.geometricDeltas k X))
  (hs' : StableModel l ψ p e b (Curves.geometricDeltas l U))

omit [IsRegular X] [IsRegular Y] [IsFinite f] [f.IsOver (Spec (.of k))] in
include hs in
theorem stable_geometric_genus :
    ∃ d : SeparableFactor k f, genusDrop k f d + Curves.geometricGenus k X = X.genus k := by
  obtain ⟨d, hd⟩ := stableModel_sum k f hs
  exact ⟨d, by rw [← hd, Curves.geometricDeltas_genus]⟩

include he hs hs' h in
theorem geometricGenus_recovery (hg : X.genus k = U.genus l)
    (hu : 2 * X.genus k < p ^ e * (p - 1)) :
    Curves.geometricGenus k X = Curves.geometricGenus l U := by
  obtain ⟨d, h₁⟩ := stable_geometric_genus k f hs
  obtain ⟨d', h₂⟩ := stable_geometric_genus l ψ hs'
  have heq := genusDrop_recovery k f he (stableModel_degree k f hs) d l ψ d'
    (stableModel_degree l ψ hs') h hu (hg ▸ hu)
  exact Nat.add_left_cancel (h₁.trans (hg.trans (by rw [heq]; exact h₂.symm)))

end Ramification.Curve
