/-
Copyright (c) 2026 The Surfaces contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Surfaces contributors
-/
module

public import Surfaces.Eff.FiniteCut
public import TauCeti.AlgebraicGeometry.Modules.Pullback.BaseChange

/-! # Descending generation after a field extension -/

public section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry Surfaces.Red
open Scheme.Modules

namespace Surfaces.Eff

universe u

variable {k K : Type u} [Field k] [Field K] [Algebra k K]
  {X Y : Scheme.{u}} [X.Over (Spec (.of k))] [Y.Over (Spec (.of K))]
  (g : Y ⟶ X) (sq : IsPullback g (Y ↘ Spec (.of K)) (X ↘ Spec (.of k)) (Spec.algebraMap k K))

include sq in
theorem evaluation_base_change {M N : X.Modules} [N.IsQuasicoherent] (b : M ⟶ N)
    (U : X.Opens) (hc : IsCompact (U : Set X)) (hs : IsQuasiSeparated (U : Set X))
    (sur : Function.Surjective (b.app U)) :
    Function.Surjective (((pullback g).map b).app (g ⁻¹ᵁ U)) := by
  let V := g ⁻¹ᵁ U
  let P := (pullback g).obj N
  let _ : Algebra k Γ(X, U) := ((X.baseRingToStructurePresheaf k).app (.op U)).hom.toAlgebra
  let _ : Algebra K Γ(Y, V) := ((Y.baseRingToStructurePresheaf K).app (.op V)).hom.toAlgebra
  let _ := sectionsBaseModule k N U
  let _ := sectionsBaseModule K P V
  let _ : Module k Γ(P, V) := Module.compHom _ (algebraMap k K)
  have : IsScalarTower k Γ(X, U) Γ(N, U) := .of_algebraMap_smul fun _ _ ↦ rfl
  have : IsScalarTower K Γ(Y, V) Γ(P, V) := .of_algebraMap_smul fun _ _ ↦ rfl
  have : IsScalarTower k K Γ(P, V) := .of_algebraMap_smul fun _ _ ↦ rfl
  have base := g.isBaseChange_pullbackSections_of_isQuasiSeparated N sq hc hs
  intro s
  induction s using base.inductionOn with
  | tmul m =>
    obtain ⟨l, rfl⟩ := sur m
    rw [Scheme.Hom.pullbackSectionsBaseLinear_apply]
    exact ⟨_, g.pullbackSections_naturality M U b l⟩
  | smul r x ih =>
    obtain ⟨t, rfl⟩ := ih
    let c := (Y.baseRingToStructurePresheaf K).app (.op V) r
    exact ⟨c • t, ((pullback g).map b).app_smul c t⟩
  | add x y hx hy =>
    obtain ⟨l, rfl⟩ := hx
    obtain ⟨m, rfl⟩ := hy
    exact ⟨l + m, map_add (((pullback g).map b).app V).hom l m⟩

include sq in
theorem generated_descend [CompactSpace X] [QuasiSeparatedSpace X]
    (onto : Function.Surjective g) (N : X.Modules) [N.IsFinitePresentation]
    (gen : GeneratedBySections ((pullback g).obj N)) : GeneratedBySections N := by
  apply generated_of_evaluation
  intro A qc b sur
  have ep := gen.epi ((pullback g).map b)
    (evaluation_base_change g sq b ⊤ isCompact_univ isQuasiSeparated_univ sur)
  apply epi_by_cuts
  intro x _
  exact ⟨Y, g, onto x, ep⟩

/-- Adjoint cuts through closed points after a single extension of the base field. -/
def HasGeometricCuts (k : Type u) [Field k] {X : Scheme.{u}} [X.Over (Spec (.of k))]
    (F : X.Modules) (d : ℤ) : Prop :=
  ∃ (K : Type u) (_ : Field K) (_ : Algebra k K) (Y : Scheme.{u})
    (_ : Y.Over (Spec (.of K))) (g : Y ⟶ X),
    IsPullback g (Y ↘ Spec (.of K)) (X ↘ Spec (.of k)) (Spec.algebraMap k K) ∧
    Function.Surjective g ∧ IsNoetherian Y ∧
    ∃ W : Y.Modules, W.IsFinitePresentation ∧ DualizingAt K Y 1 W ∧
      Module.finrank K (Cohomology W 1) = 1 ∧
      ∀ y : Y, IsClosed {y} → ∃ (D : Scheme.{u}) (i : D ⟶ Y),
        IsAffine D ∧ IsClosedImmersion i ∧ y ∈ Set.range i ∧
        Nonempty (AdjointCut W ((pullback g).obj F) i) ∧
        d ≤ (Module.finrank K (Cohomology ((pushforward i).obj
          ((pullback i).obj ((pullback g).obj F))) 0) : ℤ)

theorem HasGeometricCuts.generate {F : X.Modules} [F.IsFinitePresentation]
    [IsNoetherian X] {d : ℤ} (cuts : HasGeometricCuts k F d) (hd : 2 ≤ d) :
    GeneratedBySections F := by
  obtain ⟨K', fld, alg, T, base, p, cart, sur, nt, W, fp, can, one, cover⟩ := cuts
  apply generated_descend p cart sur F
  apply generate_by_adjoint_cuts can one
  intro y cl
  obtain ⟨D, i, aff, c, mem, cut, rank⟩ := cover y cl
  exact ⟨D, i, aff, c, mem, cut, by exact_mod_cast hd.trans rank⟩

end Surfaces.Eff
