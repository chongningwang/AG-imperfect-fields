/-
Copyright (c) 2026 The Surfaces contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Surfaces contributors
-/
module

public import Surfaces.Eff.PlaneNegative
public import Surfaces.Eff.PointSerre
public import TauCeti.AlgebraicGeometry.Modules.Pushforward.Basic

/-! # Coherent presentations on normal surfaces and comparison at a singular point -/

public section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry
open Scheme.Modules Surfaces.Red Filter

namespace Surfaces.Eff

universe u

open CanonicalExistence

variable {k : Type u} [Field k] {Y : Scheme.{u}} [Y.Over (Spec (.of k))]

open CategoryTheory.Limits in
/-- On a normal projective surface each coherent sheaf is a quotient of a coherent
sheaf with vanishing first cohomology. -/
theorem surface_presentation [IsProper (Y ↘ Spec (.of k))] [IsIntegral Y] [IsNormalScheme Y]
    (amp : HasAmpleLine Y) (dim : topologicalKrullDim Y = 2)
    (M : Y.Modules) [M.IsFinitePresentation] :
    ∃ (A : Y.Modules) (_ : A.IsFinitePresentation) (p : A ⟶ M),
      Epi p ∧ Subsingleton (Cohomology A 1) := by
  have := isNoetherian_of_finiteType (Y ↘ Spec (.of k))
  obtain ⟨f, over, fin⟩ := finite_plane_map (k := k) amp dim
  let T := twist k 1
  let L := (InvertibleSheaf.pullback f).obj T
  have gen (y : Y) : ∃ s : Γ(L.obj, ⊤), y ∈ L.obj.nonvanishingLocus s ∧
      IsAffineOpen (L.obj.nonvanishingLocus s) := by
    obtain ⟨s, mem, aff⟩ := plane_generators k (f y)
    let t : Γ(L.obj, ⊤) := f.pullbackSections T.obj ⊤ s
    have eq : L.obj.nonvanishingLocus t = f ⁻¹ᵁ T.obj.nonvanishingLocus s :=
      Ample.locus f T.obj s aff
    refine ⟨t, ?_⟩
    rw [eq]
    exact ⟨mem, aff.preimage f⟩
  obtain ⟨b, hb⟩ := eventually_atTop.mp (negative_projection dim f)
  obtain ⟨n, hn, I, finite, fp, p, epi⟩ := negative_cover L gen M b
  refine ⟨_, fp, p, epi, ?_⟩
  let _ := Fintype.ofFinite I
  let F := fun _ : I ↦ (Ample.power L n).dual.obj
  have : HasBiproduct F := HasBiproduct.of_hasCoproduct _
  have van : Subsingleton (Cohomology (Ample.power L n).dual.obj 1) := hb n hn
  exact ((cohomologyBaseLinearEquivOfIso k (biproduct.isoCoproduct F).symm 1).trans
    (cohomologyBiproductLinearEquiv k F 1)).toEquiv.subsingleton

/-- Presentations for Cartier adjunction on a point blowup of a rational model. -/
theorem RationalModel.cartier_presentations (h : RationalModel (Y ↘ Spec (.of k)))
    (y : Y) (cl : IsClosed {y}) :
    let I := (Y.fromSpecResidueField y).ker
    let j := (I.comap I.blowupToBase).subschemeι
    ∀ F : (I.comap I.blowupToBase).subscheme.Modules, F.IsFinitePresentation →
      ∃ (A : I.blowup.Modules) (_ : A.IsFinitePresentation)
        (p : A ⟶ (pushforward j).obj F), Epi p ∧ ∀ x, cohomologyMap p 1 x = 0 := by
  intro I j F fp
  let _ : I.blowup.Over (Spec (.of k)) := ⟨I.blowupToBase ≫ Y ↘ Spec (.of k)⟩
  have z := (h.point y cl).2
  have := z.normal
  have := z.integral
  have : IsProper (I.blowup ↘ Spec (.of k)) := z.proper
  have := isNoetherian_of_finiteType (I.blowup ↘ Spec (.of k))
  have := isFinitePresentation_pushforward_of_isFinite j F
  obtain ⟨A, fa, p, epi, van⟩ :=
    surface_presentation (k := k) z.ample z.dim ((pushforward j).obj F)
  exact ⟨A, fa, p, epi, fun x ↦ by rw [van.elim x 0, map_zero]⟩

/-- The dualizing comparison at a singular closed point of a rational model. -/
theorem RationalModel.singular_point_comparison [Infinite k]
    (h : RationalModel (Y ↘ Spec (.of k))) (y : Y) (cl : IsClosed {y})
    (sing : ¬ IsRegularLocalRing (Y.presheaf.stalk y)) (U : Y.affineOpens) (hy : y ∈ U.val)
    (M : Y.Modules) [M.IsFinitePresentation] (can : DualizingAt k Y 2 M) :
    let I := (Y.fromSpecResidueField y).ker
    let f := I.blowupToBase
    let V := f ⁻¹ᵁ U.val
    let _ : I.blowup.Over (Spec (.of k)) := ⟨f ≫ Y ↘ Spec (.of k)⟩
    ∃ (N : I.blowup.Modules) (_ : N.IsFinitePresentation) (_ : DualizingAt k I.blowup 2 N)
      (a : (Scheme.Modules.pullback f).obj M ⟶ N),
      IsIso ((pullbackPushforwardAdjunction f).homEquiv M N a) ∧
      IsIso ((restrictFunctor (f ⁻¹ᵁ f.isoLocus).ι).map a) ∧
      Subsingleton (Cohomology (N.restrict V.ι) 1) ∧ Epi a :=
  h.singular_comparison_of_presentations y cl sing U hy M can (h.cartier_presentations y cl)

/-- A sequence of point blowups in which each center is closed and singular. -/
inductive SingularPointTower {T : Scheme.{u}} : {X : Scheme.{u}} → (X ⟶ T) → Prop
  | id : SingularPointTower (𝟙 T)
  | step {X : Scheme.{u}} {f : X ⟶ T} (prev : SingularPointTower f) (x : X)
      (cl : IsClosed {x}) (sing : ¬ IsRegularLocalRing (X.presheaf.stalk x)) :
      SingularPointTower ((X.fromSpecResidueField x).ker.blowupToBase ≫ f)

theorem SingularPointTower.closed {X T : Scheme.{u}} {f : X ⟶ T}
    (t : SingularPointTower f) : ClosedPointTower f := by
  induction t with
  | id => exact .id
  | step _ x cl _ ih => exact .step ih x cl

private theorem composite_comparison {X Z : Scheme.{u}} (g : Z ⟶ X) (f : X ⟶ Y)
    {M : Y.Modules} {N : X.Modules} {P : Z.Modules}
    (a : (pullback f).obj M ⟶ N) (b : (pullback g).obj N ⟶ P)
    [IsIso ((pullbackPushforwardAdjunction f).homEquiv M N a)]
    [IsIso ((pullbackPushforwardAdjunction g).homEquiv N P b)] :
    IsIso ((pullbackPushforwardAdjunction (g ≫ f)).homEquiv M P
      ((pullbackComp g f).inv.app M ≫ (pullback g).map a ≫ b)) := by
  rw [homEquiv_pullbackComp, Adjunction.comp_homEquiv, Equiv.trans_apply,
    Adjunction.homEquiv_naturality_left, Adjunction.homEquiv_naturality_right]
  infer_instance

/-- A dualizing sheaf upstairs is generated by pullback from the original model
throughout a tower of singular point blowups, with isomorphic adjoint map. -/
theorem RationalModel.singular_tower_comparison [Infinite k]
    (h : RationalModel (Y ↘ Spec (.of k)))
    (M : Y.Modules) [M.IsFinitePresentation] (can : DualizingAt k Y 2 M)
    {Z : Scheme.{u}} {f : Z ⟶ Y} (t : SingularPointTower f) :
    let _ : Z.Over (Spec (.of k)) := ⟨f ≫ Y ↘ Spec (.of k)⟩
    ∃ (N : Z.Modules) (_ : N.IsFinitePresentation) (_ : DualizingAt k Z 2 N)
      (a : (pullback f).obj M ⟶ N), Epi a ∧
      IsIso ((pullbackPushforwardAdjunction f).homEquiv M N a) := by
  induction t with
  | id =>
    rw [Category.id_comp]
    refine ⟨M, inferInstance, can, (pullbackId Y).hom.app M, inferInstance, ?_⟩
    rw [Adjunction.homEquiv_unit]
    have : (pullback (𝟙 Y)).IsEquivalence := Functor.isEquivalence_of_iso (pullbackId Y).symm
    infer_instance
  | @step X f prev x cl sing ih =>
    let _ : X.Over (Spec (.of k)) := ⟨f ≫ Y ↘ Spec (.of k)⟩
    let g := (X.fromSpecResidueField x).ker.blowupToBase
    have model : RationalModel (X ↘ Spec (.of k)) := (h.tower prev.closed).2
    obtain ⟨N, fp, dual, a, epi, iso⟩ := ih
    obtain ⟨U, aff, hx, _⟩ := exists_isAffineOpen_mem_and_subset
      (show x ∈ (⊤ : X.Opens) from trivial)
    obtain ⟨P, fin, up, b, adj, _, _, sur⟩ :=
      model.singular_point_comparison x cl sing ⟨U, aff⟩ hx N dual
    rw [Category.assoc]
    exact ⟨P, fin, up, (pullbackComp g f).inv.app M ≫ (pullback g).map a ≫ b,
      inferInstance, composite_comparison g f a b⟩

end Surfaces.Eff
