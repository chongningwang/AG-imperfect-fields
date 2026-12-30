/-
Copyright (c) 2026 The Curves contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Curves contributors
-/
module

public import Curves.HullStalk
public import Curves.ReducedRank

/-! # Rank of a normalized layer -/

@[expose] public section
noncomputable section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry
open AlgebraicGeometry.Scheme.Modules
open CategoryTheory.Limits
open scoped nonZeroDivisors

universe u

namespace Curves.NormalizedModule

open scoped TensorProduct

variable {W : Scheme.{u}} (N : W.Modules) [N.IsQuasicoherent] [N.IsFiniteType]

theorem finite_stalk (y : W) : Module.Finite (W.presheaf.stalk y) (N.presheaf.stalk y) := by
  obtain ⟨U, hu, hy, -⟩ := exists_isAffineOpen_mem_and_subset (TopologicalSpace.Opens.mem_top y)
  have := finite_sections_of_isAffineOpen N U hu
  let _ := W.presheaf.algebra_section_stalk (⟨y, hy⟩ : U)
  let _ := N.moduleSectionStalk (⟨y, hy⟩ : U)
  have := N.isScalarTower_sectionStalk (⟨y, hy⟩ : U)
  exact Module.Finite.equiv (N.isBaseChange_germₗ (⟨y, hy⟩ : U) hu).equiv

variable [IsIntegral W]

theorem generic_base_rank {y : W} (hy : y = genericPoint W) (B : Type u) [Field B]
    [Algebra (W.presheaf.stalk y) B] :
    Module.finrank B (B ⊗[W.presheaf.stalk y] (N.presheaf.stalk y)) =
      Module.finrank W.functionField (N.presheaf.stalk (genericPoint W)) := by
  subst y
  have := finite_stalk N (genericPoint W)
  exact Module.finrank_baseChange

variable (k : Type u) [Field k] {V : Scheme.{u}} [V.Over (Spec (.of k))] [V.IsCurveOver k]
  [∀ x : V, IsRegularLocalRing (V.presheaf.stalk x)] (f : V ⟶ W) [IsAffineHom f] [IsDominant f]

omit [∀ x : V, IsRegularLocalRing (V.presheaf.stalk x)] in
theorem pull_rank :
    Module.finrank V.functionField (((Scheme.Modules.pullback f).obj N).presheaf.stalk
      (genericPoint V)) = Module.finrank W.functionField (N.presheaf.stalk (genericPoint W)) := by
  let _ := (f.stalkMap (genericPoint V)).hom.toAlgebra
  exact (pullStalkEquiv f (genericPoint V) N).symm.finrank_eq.trans
    (generic_base_rank N f.genericPoint_eq_of_isDominant V.functionField)

theorem normalized_rank (x : V) :
    (normalizedBundle k f N).rank x =
      Module.finrank W.functionField (N.presheaf.stalk (genericPoint W)) :=
  (TorsionFreeQuotient.bundle_rank k _ x).trans (pull_rank N k f)

open GenericFiltration

theorem normalized_layer_rank {T : Scheme.{u}} [IrreducibleSpace T] [IsLocallyNoetherian T]
    [IsIntegral T.nilradical.subscheme] (ν : V ⟶ T.nilradical.subscheme)
    [IsAffineHom ν] [IsDominant ν] (j : ℕ) (x : V) :
    letI := (reducedLayer_coherent T j).1
    letI := (reducedLayer_coherent T j).2
    (normalizedBundle k ν (reducedLayer T j)).rank x = pieceRank T j := by
  obtain ⟨hq, hf⟩ := reducedLayer_coherent T j
  exact (normalized_rank (reducedLayer T j) k ν x).trans (layerRank_eq T j)

end Curves.NormalizedModule
