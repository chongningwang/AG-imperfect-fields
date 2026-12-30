/-
Copyright (c) 2026 The Curves contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Ramification contributors
-/
module

public import Curves.ConstantExtension
public import Curves.ClosedPoints
public import Mathlib.AlgebraicGeometry.AlgClosed.Basic

/-! # Geometric points above a closed point and residue field embeddings -/

@[expose] public section
noncomputable section

open CategoryTheory Limits AlgebraicGeometry TauCeti.AlgebraicGeometry MonoidalCategory
open AlgebraicGeometry.Scheme.Modules

universe u

namespace Curves.ConstantExtension

attribute [local instance] over

variable (k K : Type u) [Field k] [Field K] [Algebra k K]
  (X : Scheme.{u}) [X.Over (Spec (.of k))] (x : X)

def embeddingPoint (σ : X.residueField x →ₐ[k] K) : Spec (.of K) ⟶ base k K X :=
  pullback.lift (Spec.map (CommRingCat.ofHom σ.toRingHom) ≫ X.fromSpecResidueField x)
    (𝟙 _) (by
      rw [Category.assoc, Scheme.fromSpecResidueField_comp_over, ← Spec.map_comp, Category.id_comp]
      exact congrArg Spec.map (CommRingCat.hom_ext (RingHom.ext σ.commutes)))

theorem embeddingPoint_over (σ : X.residueField x →ₐ[k] K) :
    embeddingPoint k K X x σ ≫ (base k K X ↘ Spec (.of K)) = 𝟙 _ :=
  pullback.lift_snd ..

theorem embeddingPoint_fst (σ : X.residueField x →ₐ[k] K) :
    embeddingPoint k K X x σ ≫ projection k K X =
      Spec.map (CommRingCat.ofHom σ.toRingHom) ≫ X.fromSpecResidueField x :=
  pullback.lift_fst ..

theorem embeddingPoint_injective : Function.Injective (embeddingPoint k K X x) := by
  intro σ τ h
  have he := congrArg (· ≫ projection k K X) h
  rw [embeddingPoint_fst, embeddingPoint_fst, cancel_mono] at he
  exact AlgHom.toRingHom_injective (congrArg CommRingCat.Hom.hom (Spec.map_injective he))

theorem embeddingPoint_surjective (s : Spec (.of K) ⟶ base k K X)
    (hs : s ≫ (base k K X ↘ Spec (.of K)) = 𝟙 _)
    (hx : projection k K X (s (IsLocalRing.closedPoint K)) = x) :
    ∃ σ : X.residueField x →ₐ[k] K, embeddingPoint k K X x σ = s := by
  obtain ⟨⟨z, φ⟩, he⟩ := (X.SpecToEquivOfField K).symm.surjective (s ≫ projection k K X)
  change Spec.map φ ≫ X.fromSpecResidueField z = s ≫ projection k K X at he
  have hz : z = x := by
    erw [← hx, ← Scheme.Hom.comp_apply, ← he, Scheme.Hom.comp_apply,
      Scheme.fromSpecResidueField_apply]
  subst z
  have hφ : CommRingCat.ofHom (algebraMap k (X.residueField x)) ≫
      φ = CommRingCat.ofHom (algebraMap k K) := by
    apply Spec.map_injective
    rw [Spec.map_comp, ← Scheme.fromSpecResidueField_comp_over, ← Category.assoc, he]
    rw [Category.assoc, (square k K X).w, ← Category.assoc, hs, Category.id_comp]
  let σ : X.residueField x →ₐ[k] K :=
    { φ.hom with commutes' := fun a ↦ ConcreteCategory.congr_hom hφ a }
  refine ⟨σ, (square k K X).hom_ext ?_ ?_⟩
  · rw [embeddingPoint_fst]
    exact he
  · rw [embeddingPoint_over, hs]

end Curves.ConstantExtension
