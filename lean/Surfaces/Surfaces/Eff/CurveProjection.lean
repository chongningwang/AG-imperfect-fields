/-
Copyright (c) 2026 The Surfaces contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Surfaces contributors
-/
module

public import Surfaces.Eff.ProjectionSections
public import Surfaces.Eff.ProductVanishing
public import Surfaces.Eff.CurveTraceExistence
public import Surfaces.Eff.FiniteTrace
public import Surfaces.Eff.ProjAmple
public import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.LinearAction
public import TauCeti.AlgebraicGeometry.LineBundle.ProjectiveLine

/-! # Duality in dimension one without normality or reducedness

Two successive cuts give a finite map to the projective line over the original
field. Finite duality transfers the trace without a flatness hypothesis.
-/

public section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry Scheme.Modules
open Surfaces.Red TauCeti.SymmetricAlgebra

namespace Surfaces.Eff

universe u

namespace CanonicalExistence

variable {k : Type u} [Field k] {Y : Scheme.{u}} [Y.Over (Spec (.of k))]
  {J : Type u} [Finite J] (f : Y ⟶ Coordinates.space k J)

local notation "G" => Coordinates.grading k J

omit [Finite J] in
theorem two_forms_of_dim [IsProper (Y ↘ Spec (.of k))]
    (dim : topologicalKrullDim Y = 1) :
    ∃ d > 0, ∃ a : Fin 2 → G d, ∀ x : Y, ∃ i, f x ∈ Proj.basicOpen G (a i).val := by
  have := isNoetherian_of_finiteType (Y ↘ Spec (.of k))
  obtain ⟨l, hl, a, ha, ba⟩ := cut f ⊥ 0 (by simp)
  obtain ⟨m, hm, b, hb, bb⟩ := cut f _ _ ba
  have a' : a ^ m ∈ G (l * m) := by rw [mul_comm]; exact SetLike.pow_mem_graded _ ha
  have b' : b ^ l ∈ G (l * m) := SetLike.pow_mem_graded _ hb
  refine ⟨_, Nat.mul_pos hl hm, ![⟨_, a'⟩, ⟨_, b'⟩], fun x ↦ ?_⟩
  by_contra! bad
  have ma : f x ∉ Proj.basicOpen G (a ^ m) := bad 0
  have mb : f x ∉ Proj.basicOpen G (b ^ l) := bad 1
  rw [Proj.basicOpen_pow _ _ _ hm] at ma
  rw [Proj.basicOpen_pow _ _ _ hl] at mb
  have e := bb x (fun t ↦ t.elim (fun s ↦ s.elim (by simp) ma) mb)
  have hx := TauCeti.coheight_le_topologicalKrullDim x
  rw [dim] at hx
  exact (by norm_num : ¬ (0 : ℕ∞) + 1 + 1 ≤ 1) (e.trans (WithBot.coe_le_coe.mp hx))

theorem two_sections_of_dim [IsAffineHom f] [IsProper (Y ↘ Spec (.of k))]
    (dim : topologicalKrullDim Y = 1) :
    ∃ (P : InvertibleSheaf Y) (s : Fin 2 → Γ(P.obj, ⊤)),
      (⨆ i, P.obj.nonvanishingLocus (s i)) = ⊤ ∧
        ∀ i, IsAffineOpen (P.obj.nonvanishingLocus (s i)) := by
  let _ := Fintype.ofFinite J
  obtain ⟨d, pos, a, cov⟩ := two_forms_of_dim f dim
  let L : InvertibleSheaf (Coordinates.space k J) :=
    ⟨Proj.twistingSheaf G (d : ℤ), inferInstance⟩
  let s : Fin 2 → Γ(L.obj, ⊤) := fun i ↦
    Proj.toTwistingSheaf G (j := d) (n := (d : ℤ)) rfl ⊤ (a i)
  have eq (i : Fin 2) : L.obj.nonvanishingLocus (s i) = Proj.basicOpen G (a i).val :=
    Proj.twistingSheaf.nonvanishingLocus_toTwistingSheaf
      (Coordinates.coord k) (fun _ ↦ ι_mem_homogeneousSubmodule k _ _)
      (iSup_basicOpen_ι_eq_top k _ (Pi.basisFun k J) (Pi.basisFun k J).span_eq) d (a i)
  let P := (InvertibleSheaf.pullback f).obj L
  let t : Fin 2 → Γ(P.obj, ⊤) := fun i ↦ f.pullbackSections L.obj ⊤ (s i)
  have aff (i : Fin 2) := Proj.isAffineOpen_basicOpen G _ (a i).property pos
  have loc (i : Fin 2) : P.obj.nonvanishingLocus (t i) =
      f ⁻¹ᵁ Proj.basicOpen G (a i).val :=
    (Ample.locus f L.obj (s i) (by rw [eq]; exact aff i)).trans (congrArg _ (eq i))
  refine ⟨P, t, top_unique fun x _ ↦ TopologicalSpace.Opens.mem_iSup.mpr ?_, fun i ↦ ?_⟩
  · obtain ⟨i, hi⟩ := cov x
    exact ⟨i, by rw [loc]; exact hi⟩
  · rw [loc]
    exact (aff i).preimage f

theorem finite_line_map [IsProper (Y ↘ Spec (.of k))]
    (amp : HasAmpleLine Y) (dim : topologicalKrullDim Y = 1) :
    ∃ f : Y ⟶ projectiveLine k, f.IsOver (Spec (.of k)) ∧ IsFinite f := by
  obtain ⟨J, fin, g, _, hg⟩ := amp.finite_map (k := k)
  obtain ⟨P, s, cov, aff⟩ := two_sections_of_dim g dim
  let T := ULift.{u} (Fin 2)
  obtain ⟨R⟩ := Coordinates.ratios P (fun i : ULift.{u} (Fin 2) ↦ s i.down)
  obtain ⟨p, over, affine⟩ := R.to_space (k := k)
    (by simpa only [iSup_ulift] using cov) (fun i ↦ aff i.down)
  let e : (Fin 2 → k) ≃ₗ[k] (T → k) := LinearEquiv.funCongrLeft k k Equiv.ulift
  let q := (Proj.symmetricAlgebraMapIso k e).hom
  have eq : q ≫ projectiveLine k ↘ Spec (.of k) = Coordinates.space k T ↘ Spec (.of k) :=
    Proj.symmetricAlgebraMapIso_hom_projToSpec k e
  have comp : (p ≫ q) ≫ projectiveLine k ↘ Spec (.of k) = Y ↘ Spec (.of k) := by
    rw [Category.assoc, eq, HomIsOver.comp_over]
  have : IsProper ((p ≫ q) ≫ projectiveLine k ↘ Spec (.of k)) := by rw [comp]; infer_instance
  exact ⟨p ≫ q, ⟨comp⟩, IsFinite.iff_isProper_and_isAffineHom.mpr
    ⟨IsProper.of_comp _ (projectiveLine k ↘ Spec (.of k)), inferInstance⟩⟩

open FiniteDuality

theorem curve_dualizing [IsProper (Y ↘ Spec (.of k))]
    (amp : HasAmpleLine Y) (dim : topologicalKrullDim Y = 1) :
    ∃ W : Y.Modules, W.IsFinitePresentation ∧ DualizingAt k Y 1 W := by
  obtain ⟨p, over, fin⟩ := finite_line_map (k := k) amp dim
  have := Scheme.IsCurveOver.isNoetherian k (projectiveLine k)
  have := Scheme.IsSeparated.of_isSeparated (Y ↘ Spec (.of k))
  have := Scheme.IsSeparated.of_isSeparated (projectiveLine k ↘ Spec (.of k))
  have : TauCeti.AlgebraicGeometry.IsRegular (projectiveLine k) := ⟨fun _ ↦ inferInstance⟩
  have ample : HasAmpleLine (projectiveLine k) :=
    ample_of_proj (TauCeti.SymmetricAlgebra.homogeneousSubmodule k (Fin 2 → k))
      (Iso.refl (projectiveLine k))
  obtain ⟨L, can⟩ := CurveTrace.exists_trace (projectiveLine.bijective_baseRingToGlobalSections k)
    ample
  let D := affineCover (projectiveLine k)
  exact ⟨dual p L.obj D, dual_fp _ _ _, dualizing p D can⟩

end CanonicalExistence

end Surfaces.Eff
