/-
Copyright (c) 2026 The Curves contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Curves contributors
-/
module

public import Curves.Subbundle
public import TauCeti.AlgebraicGeometry.Modules.Quasicoherent.Extension.Basic
public import TauCeti.AlgebraicGeometry.Modules.Biprod

/-! # A common subsheaf for bundles identified on an open set -/

@[expose] public section
noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry TauCeti.AlgebraicGeometry
open AlgebraicGeometry.Scheme.Modules

universe u

namespace Curves

variable {X : Scheme.{u}} (E F : FiniteLocallyFreeSheaf X)

private theorem extend_graph (U : X.Opens) [QuasiCompact U.ι]
    (e : E.obj.restrict U.ι ≅ F.obj.restrict U.ι) :
    ∃ (H : X.Modules) (_ : H.IsQuasicoherent) (i : H ⟶ E.obj ⊞ F.obj), Mono i ∧
      IsIso ((restrictFunctor U.ι).map (i ≫ biprod.fst)) ∧
      IsIso ((restrictFunctor U.ι).map (i ≫ biprod.snd)) := by
  let R := restrictFunctor U.ι
  let g : R.obj E.obj ⟶ R.obj (E.obj ⊞ F.obj) := R.map biprod.inl + e.hom ≫ R.map biprod.inr
  have h₁ : g ≫ R.map biprod.fst = 𝟙 _ := by
    simp only [g, Preadditive.add_comp, Category.assoc, ← Functor.map_comp,
      biprod.inl_fst, biprod.inr_fst, Functor.map_zero, comp_zero, add_zero]
    exact R.map_id _
  have h₂ : g ≫ R.map biprod.snd = e.hom := by
    simp only [g, Preadditive.add_comp, Category.assoc, ← Functor.map_comp,
      biprod.inl_snd, biprod.inr_snd, Functor.map_zero, zero_add]
    rw [R.map_id, Category.comp_id]
  have : Mono g := mono_of_mono_fac h₁
  obtain ⟨H, hH, i, hi, a, ha, -⟩ :=
    exists_mono_restrict_iso_of_isQuasicoherent U.ι (G := E.obj ⊞ F.obj)
      (F := E.obj.restrict U.ι) g
  refine ⟨H, hH, i, hi, ?_, ?_⟩
  · rw [Functor.map_comp, ha, Category.assoc, h₁]
    infer_instance
  · rw [Functor.map_comp, ha, Category.assoc, h₂]
    infer_instance

private theorem same_rank (U : X.Opens) (x : U)
    (φ : E.obj ⟶ F.obj) [IsIso ((restrictFunctor U.ι).map φ)] :
    E.rank x.val = F.rank x.val := by
  let R := FiniteLocallyFreeSheaf.pullback U.ι
  let t := restrictFunctorIsoPullback U.ι
  let e : (R.obj E).obj ≅ (R.obj F).obj := by
    dsimp only [R]
    rw [FiniteLocallyFreeSheaf.pullback_obj_obj, FiniteLocallyFreeSheaf.pullback_obj_obj]
    exact (t.app E.obj).symm ≪≫ asIso ((restrictFunctor U.ι).map φ) ≪≫ t.app F.obj
  have h := FiniteLocallyFreeSheaf.rank_eq_of_iso (E := R.obj E) (F := R.obj F) e
  exact (FiniteLocallyFreeSheaf.rank_pullback_apply U.ι E x).symm.trans
    ((DFunLike.congr_fun h x).trans (FiniteLocallyFreeSheaf.rank_pullback_apply U.ι F x))

variable (k : Type u) [Field k] [X.Over (Spec (.of k))] [X.IsCurveOver k]
  [∀ x : X, IsRegularLocalRing (X.presheaf.stalk x)]

include k in
/-- Extend the graph of a generic isomorphism. Its projections give equal-rank
inclusions from a single vector bundle into both bundles. -/
theorem common_bundle (U : X.Opens) (hu : genericPoint X ∈ U)
    (e : E.obj.restrict U.ι ≅ F.obj.restrict U.ι) :
    ∃ (H : FiniteLocallyFreeSheaf X) (i : H.obj ⟶ E.obj) (j : H.obj ⟶ F.obj),
      Mono i ∧ Mono j ∧ H.rank (genericPoint X) = E.rank (genericPoint X) ∧
      H.rank (genericPoint X) = F.rank (genericPoint X) := by
  have := Scheme.IsCurveOver.isNoetherian k X
  have : Nonempty U := ⟨⟨_, hu⟩⟩
  obtain ⟨H, hH, i, hi, h₁, h₂⟩ := extend_graph E F U e
  let B : FiniteLocallyFreeSheaf X := ⟨E.obj ⊞ F.obj, by constructor <;> infer_instance⟩
  let G : FiniteLocallyFreeSheaf X := ⟨H, locallyFree_of_mono k B i⟩
  exact ⟨G, i ≫ biprod.fst, i ≫ biprod.snd, mono_of_iso_on_open G _ U,
    mono_of_iso_on_open G _ U, same_rank G E U ⟨_, hu⟩ (i ≫ biprod.fst),
    same_rank G F U ⟨_, hu⟩ (i ≫ biprod.snd)⟩

end Curves
