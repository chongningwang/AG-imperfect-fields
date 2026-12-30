/-
Copyright (c) 2026 The Surfaces contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Surfaces contributors
-/
module

public import Surfaces.Eff.ChartContraction

/-! # Powers of reduced centers on rational surfaces -/

public section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry Scheme.Modules Scheme.IdealSheafData
open Surfaces.Red

namespace Surfaces.Eff

universe u

variable {k : Type u} [Field k] {X Y W : Scheme.{u}} [Y.Over (Spec (.of k))]
  [X.Over (Spec (.of k))] [IsProper (Y ↘ Spec (.of k))] [IsProper (X ↘ Spec (.of k))]
  [IsIntegral X] [IsIntegral Y] [IsNormalScheme X] [IsNormalScheme Y]
  (f : X ⟶ Y) [IsModification f] (amp : HasAmpleLine X) (dim : topologicalKrullDim Y = 2)
  (rat : ∀ U : Y.Opens, IsAffineOpen U → RationalModifications U.toScheme)

include k amp dim rat

theorem rational_product_lift (I : Y.IdealSheafData) (eff : (I.comap f).IsEffectiveCartier)
    (U : Y.affineOpens) [Nonempty U.val] {ι : Type u} [Fintype ι] (x : ι → Γ(Y, U.val))
    (gen : Ideal.span (Set.range x) = I.ideal U)
    (n : ℕ) (a : Γ(Y, U.val)) (ha : a ∈ (((I.comap f) ^ (n + 2)).map f).ideal U) :
    ∃ b : ι → Γ(Y, U.val), (∀ j, b j ∈ (((I.comap f) ^ (n + 1)).map f).ideal U) ∧
      ∑ j, b j * x j = a := by
  have := isNoetherian_of_finiteType (X ↘ Spec (.of k))
  have := Modification.contraction f
  have := chartMap_iso f U
  let V := f ⁻¹ᵁ U.val
  let J := (I.comap f).comap V.ι
  let _ : V.toScheme.Over (Spec (.of k)) := ⟨V.ι ≫ X ↘ Spec (.of k)⟩
  have : IsNoetherian V.toScheme := isNoetherian_of_finiteType V.ι
  obtain ⟨_, _, q, _, _⟩ := amp.finite_map (k := k)
  have dx := ((IsModification.birational f).topologicalKrullDim_eq_of_locallyOfFiniteType
    (X ↘ Spec (.of k)) (Y ↘ Spec (.of k))).trans dim
  have cd : ∀ P : V.toScheme.Modules, P.IsQuasicoherent → Subsingleton (Cohomology P 2) :=
    fun P _ ↦ ResolutionDimensionOne.modification_vanishing dx q f U.val U.property P 0
  have van := restrict_ideal_one _ V
    (rational_ideal_power_one (k := k) f amp dim rat I n U.val U.property)
  rw [comap_pow] at van
  have hx (i : ι) : chartMap f U (x i) ∈ J.sections ⊤ := by
    apply (contracted_mem f U (I.comap f) _).mp
    apply I.le_map_comap f U
    rw [← gen]
    exact Ideal.subset_span (Set.mem_range_self i)
  rw [contracted_mem, comap_pow, pow_succ', pow_succ'] at ha
  obtain ⟨b, hb, eq⟩ := CartierMultiplication.lift (k := k) J (J ^ n)
    (fun i ↦ chartMap f U (x i)) hx (eff.comap V.ι) (chart_generators f U I x gen)
    van cd _ ha
  have bij := ConcreteCategory.bijective_of_isIso (chartMap f U)
  choose d hd using fun i ↦ bij.surjective (b i)
  refine ⟨d, fun i ↦ ?_, bij.injective ?_⟩
  · rw [contracted_mem, comap_pow, pow_succ', hd]
    exact hb i
  change (chartMap f U).hom (∑ j, d j * x j) = _
  rw [map_sum]
  refine Eq.trans (Finset.sum_congr rfl fun i _ ↦ ?_) eq
  rw [map_mul]
  exact congrArg (fun t ↦ t * chartMap f U (x i)) (hd i)

/-- For a reduced center whose total transform is Cartier, contraction
recovers every ordinary power of its ideal. -/
theorem rational_center_powers [IsReduced W] (i : W ⟶ Y) [QuasiCompact i]
    (eff : (i.ker.comap f).IsEffectiveCartier) (n : ℕ) :
    ((i.ker.comap f) ^ n).map f = i.ker ^ n := by
  have := isNoetherian_of_finiteType (Y ↘ Spec (.of k))
  ext U : 2
  by_cases h : Nonempty U.val
  · have : IsNoetherianRing Γ(Y, U.val) := IsLocallyNoetherian.component_noetherian U
    obtain ⟨ι, fin, x, gen⟩ := Submodule.fg_iff_exists_finite_generating_family.{u}.mp
      (i.ker.ideal U).fg_of_isNoetherianRing
    let _ := Fintype.ofFinite ι
    exact center_powers_of_lift f i U x gen
      (rational_product_lift (k := k) f amp dim rat _ eff U x gen) n
  have zero (s : Γ(Y, U.val)) : s = 0 := by
    refine Y.IsSheaf.section_ext fun y hy ↦ ?_
    exact (h ⟨⟨y, hy⟩⟩).elim
  ext s
  rw [zero s]
  simp

end Surfaces.Eff
