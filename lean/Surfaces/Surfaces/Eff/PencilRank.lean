/-
Copyright (c) 2026 The Surfaces contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Surfaces contributors
-/
module

public import Surfaces.Eff.PencilDecomposition
public import Surfaces.Eff.EulerTensor

/-! # The rank of the complementary summand of the pencil algebra -/

public section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry TauCeti.AlgebraicGeometry
open Scheme.Modules MonoidalCategory projectiveLine

namespace Surfaces.Eff

universe u

namespace Pencil

variable {K : Type u} [Field K] {E : Scheme.{u}} [E.Over (Spec (.of K))]
    (f : E ⟶ projectiveLine K) [IsFinite f] [f.IsOver (Spec (.of K))]

private theorem push_euler (M : E.Modules) [M.IsQuasicoherent] :
    eulerCharBelow K _ ((pushforward f).obj M) 2 = eulerCharBelow K E M 2 := by
  rw [eulerCharBelow_two, eulerCharBelow_two,
    (f.cohomologyPushforwardBaseLinearEquivOfIsAffineHom K M 0).finrank_eq,
    (f.cohomologyPushforwardBaseLinearEquivOfIsAffineHom K M 1).finrank_eq]

theorem quotient_rank (dim : topologicalKrullDim E = 1)
    (L : InvertibleSheaf E) (e : L.obj ≅ (Scheme.Modules.pullback f).obj (twistOne K).obj)
    (h : Subsingleton (Cohomology (quotient f) 0))
    (h' : Subsingleton (Cohomology (quotient f) 1)) :
    (Module.finrank K (Cohomology ((twistOne K).obj ⊗ quotient f) 0) : ℤ) + 1 =
      L.eulerDegree K := by
  let X := projectiveLine K
  let T := twistOne K
  let B := (pushforward f).obj (unit E)
  have := dominant f dim
  have : IsSchemeTheoreticallyDominant f := .of_isDominant f
  have : Mono (unitMap f) := f.mono_unitToPushforwardObjUnit
  have : B.IsFinitePresentation := isFinitePresentation_pushforward_of_isFinite f (unit E)
  have : (quotient f).IsFinitePresentation := isFinitePresentation_cokernel (unitMap f)
  let S := ShortComplex.cokernelSequence (unitMap f)
  have ex : S.ShortExact := TauCeti.cokernelSequence_shortExact _
  have : S.X₁.IsFinitePresentation := inferInstanceAs (unit X).IsFinitePresentation
  have : S.X₂.IsFinitePresentation := ‹B.IsFinitePresentation›
  have seq : eulerCharBelow K X B 2 = eulerCharBelow K X (unit X) 2 +
      eulerCharBelow K X (quotient f) 2 := EulerTensor.add_euler K ex
  have : (S.map (tensorLeft T.obj)).X₁.IsFinitePresentation :=
    TauCeti.SheafOfModules.isFinitePresentation_tensorObj (R := X.sheaf)
  have : (S.map (tensorLeft T.obj)).X₂.IsFinitePresentation :=
    TauCeti.SheafOfModules.isFinitePresentation_tensorObj (R := X.sheaf)
  have seq' : eulerCharBelow K X (T.obj ⊗ B) 2 = eulerCharBelow K X (T.obj ⊗ unit X) 2 +
      eulerCharBelow K X (T.obj ⊗ quotient f) 2 :=
    EulerTensor.add_euler K (shortExact_map_tensorLeft T.obj ex)
  let p : T.obj ⊗ B ≅ (pushforward f).obj L.obj :=
    (β_ _ _) ≪≫ asIso (FiniteDuality.projection f T.obj) ≪≫ (pushforward f).mapIso e.symm
  have van := twist_one_vanish _ h h'
  have z : eulerCharBelow K X (quotient f) 2 = 0 := by
    rw [eulerCharBelow_two]
    rw [Module.finrank_zero_of_subsingleton, Module.finrank_zero_of_subsingleton, sub_self]
  have deg : T.eulerDegree K = 1 :=
    (nonempty_iso_twistingSheaf_iff K T 1).mp ⟨Iso.refl _⟩
  rw [InvertibleSheaf.eulerDegree_def, eulerCharBelow_congr K
    (InvertibleSheaf.trivialObjIsoUnit X)] at deg
  erw [eulerCharBelow_congr K p, push_euler, eulerCharBelow_congr K (ρ_ T.obj),
    eulerCharBelow_two K (T.obj ⊗ quotient f)] at seq'
  erw [InvertibleSheaf.eulerDegree_def, eulerCharBelow_congr K
    (InvertibleSheaf.trivialObjIsoUnit E), ← push_euler f (unit E), seq, z]
  have v : Module.finrank K (Cohomology (T.obj ⊗ quotient f) 1) = 0 :=
    Module.finrank_zero_of_subsingleton
  rw [v] at seq'
  change eulerCharBelow K X T.obj 2 - eulerCharBelow K X (unit X) 2 = 1 at deg
  change (Module.finrank K (Cohomology (T.obj ⊗ quotient f) 0) : ℤ) + 1 = _
  dsimp only [X, T] at deg seq' ⊢
  omega

private theorem untwist {Q : (projectiveLine K).Modules} {I : Type u} [Finite I]
    (e : (twistOne K).obj ⊗ Q ≅ ∐ (fun _ : I ↦ unit (projectiveLine K))) :
    Nonempty (Q ≅ ∐ (fun _ : I ↦ (twistOne K).dual.obj)) := by
  let X := projectiveLine K
  let L := twistOne K
  let D := L.dual.obj
  let d : D ⊗ L.obj ≅ 𝟙_ X.Modules := (β_ _ _) ≪≫ L.evaluationDualIso
  let a : D ⊗ (L.obj ⊗ Q) ≅ Q := (α_ _ _ _).symm ≪≫ whiskerRightIso d Q ≪≫ λ_ Q
  have : MonoidalPreadditive X.Modules := TauCeti.SheafOfModules.monoidalPreadditive X.sheaf
  have : HasBiproduct (C := X.Modules) fun _ : I ↦ unit X := HasBiproduct.of_hasCoproduct _
  have : HasBiproduct (C := X.Modules) fun _ : I ↦ D := HasBiproduct.of_hasCoproduct _
  let b : L.obj ⊗ Q ≅ (⨁ fun _ : I ↦ unit X) := e ≪≫ (biproduct.isoCoproduct _).symm
  exact ⟨a.symm ≪≫ whiskerLeftIso D b ≪≫ (tensorLeft D).mapBiproduct _ ≪≫
    (biproduct.mapIso fun _ ↦ ρ_ D) ≪≫ biproduct.isoCoproduct _⟩

theorem decomposition (dim : topologicalKrullDim E = 1)
    (L : InvertibleSheaf E) (e : L.obj ≅ (Scheme.Modules.pullback f).obj (twistOne K).obj)
    (h : Subsingleton (Cohomology (quotient f) 0))
    (h' : Subsingleton (Cohomology (quotient f) 1)) :
    Nonempty (ShortComplex.cokernelSequence (unitMap f)).Splitting ∧
      ∃ (I : Type u) (_ : Fintype I), (Fintype.card I : ℤ) + 1 = L.eulerDegree K ∧
        Nonempty (quotient f ≅ ∐ (fun _ : I ↦ (twistOne K).dual.obj)) := by
  have : ((pushforward f).obj (unit E)).IsFinitePresentation :=
    isFinitePresentation_pushforward_of_isFinite f (unit E)
  have : (quotient f).IsFinitePresentation := isFinitePresentation_cokernel (unitMap f)
  obtain ⟨I, fin, ⟨t⟩, rank⟩ := trivial_of_acyclic _ h h'
  refine ⟨split_of_trivial f dim t, I, fin, ?_, untwist t⟩
  rw [rank]
  exact quotient_rank f dim L e h h'

end Pencil

/-- The finite pencil of the original exceptional line, including its unit summand. -/
theorem RationalModel.exceptional_pencil_decomposition {k : Type u} [Field k] [Infinite k]
    {Y : Scheme.{u}} [Y.Over (Spec (.of k))] (h : RationalModel (Y ↘ Spec (.of k)))
    (y : Y) (cl : IsClosed {y}) (U : Y.affineOpens) (hy : y ∈ U.val) :
    let J := (Y.fromSpecResidueField y).ker
    let f := J.blowupToBase
    let V := f ⁻¹ᵁ U.val
    let B := (J.comap f).comap V.ι
    let E := B.subscheme
    let i := B.subschemeι ≫ V.ι
    let L := (InvertibleSheaf.pullback i).obj
      J.isEffectiveCartier_comap_blowupToBase.toInvertibleSheaf
    let _ := point_maximal y cl U hy
    let _ := Ideal.Quotient.field (J.ideal U)
    let K := Γ(Y, U.val) ⧸ J.ideal U
    ∃ (_ : E.Over (Spec (.of K))) (p : E ⟶ projectiveLine K),
      p.IsOver (Spec (.of K)) ∧ IsFinite p ∧ IsDominant p ∧
      Nonempty (L.obj ≅ (Scheme.Modules.pullback p).obj (Pencil.twistOne K).obj) ∧
      Nonempty (ShortComplex.cokernelSequence (Pencil.unitMap p)).Splitting ∧
      ∃ (I : Type u) (_ : Fintype I), (Fintype.card I : ℤ) + 1 = L.eulerDegree K ∧
        Nonempty (Pencil.quotient p ≅ ∐ (fun _ : I ↦ (Pencil.twistOne K).dual.obj)) := by
  intro J f V B E i L mx fieldI K
  obtain ⟨es, p, over, fin, dom, ⟨e⟩, h₀, h₁⟩ := h.exceptional_pencil_pullback y cl U hy
  obtain ⟨_, _, dim, _⟩ := h.exceptional_duality y cl U hy
  exact ⟨es, p, over, fin, dom, ⟨e⟩, @Pencil.decomposition K _ E es p fin over dim L e h₀ h₁⟩

end Surfaces.Eff
