/-
Copyright (c) 2026 The Surfaces contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Surfaces contributors
-/
module

public import Surfaces.Eff.PencilPair
public import Surfaces.Eff.PencilCoordinates
public import Surfaces.Eff.PencilSplitting
public import Surfaces.Eff.LineObstruction

/-! # Transition of the pulled-back coordinate frames -/

public section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry Scheme.Modules
open projectiveLine

namespace Surfaces.Eff

universe u

namespace Pencil

variable {K : Type u} [Field K] {X : Scheme.{u}} (f : X ⟶ projectiveLine K)

open LineCharts in
private theorem standard_transition (K : Type u) [Field K] :
    (ratio K).val • (twist K).presheaf.map
      (homOfLE (inf_le_left : both K ≤ LineCharts.chart K 0)).op (basisSection K 0) =
    (twist K).presheaf.map
      (homOfLE (inf_le_right : both K ≤ LineCharts.chart K 1)).op (basisSection K 1) := by
  unfold basisSection twist
  erw [Proj.twistingSheaf.res_chartGenerator, Proj.twistingSheaf.res_chartGenerator]
  exact (transition K).symm

open LineCharts in
private theorem pulled_transition (W : X.Opens) (h : W ≤ f ⁻¹ᵁ both K)
    (h₀ : W ≤ f ⁻¹ᵁ LineCharts.chart K 0) (h₁ : W ≤ f ⁻¹ᵁ LineCharts.chart K 1) :
    f.appLE _ W h₀ (affineCoordinate K 0) •
      f.pullbackSectionsLE (twist K) _ W h₀ (basisSection K 0) =
      f.pullbackSectionsLE (twist K) _ W h₁ (basisSection K 1) := by
  have eq := congrArg (f.pullbackSectionsLE (twist K) _ W h) (standard_transition K)
  rw [map_smulₛₗ, f.pullbackSectionsLE_map _ _ _ h₀, f.pullbackSectionsLE_map _ _ _ h₁] at eq
  have a : (f.appLE _ W h).hom (ratio K).val = f.appLE _ W h₀ (affineCoordinate K 0) := by
    unfold ratio
    exact congr($(f.map_appLE h
      (homOfLE (inf_le_left : both K ≤ LineCharts.chart K 0)).op) (affineCoordinate K 0))
  rw [a] at eq
  exact eq

open LineCharts in
theorem pullback_iso (L : InvertibleSheaf X) (a b : Γ(L.obj, ⊤))
    (cov : L.obj.nonvanishingLocus a ⊔ L.obj.nonvanishingLocus b = ⊤)
    (ea : f ⁻¹ᵁ Pencil.chart K 0 = L.obj.nonvanishingLocus a)
    (eb : f ⁻¹ᵁ Pencil.chart K 1 = L.obj.nonvanishingLocus b) (p : Presents K L a b f) :
    Nonempty (L.obj ≅ (Scheme.Modules.pullback f).obj (twistOne K).obj) := by
  let s : Fin 2 → Γ(L.obj, ⊤) := ![a,b]
  let U := fun i ↦ L.obj.nonvanishingLocus (s i)
  have cover : ⊤ ≤ iSup U := cov.ge.trans (sup_le (le_iSup U 0) (le_iSup U 1))
  have le (i : Fin 2) : U i ≤ f ⁻¹ᵁ LineCharts.chart K i := by
    rw [chart_eq] at ea eb
    fin_cases i
    · exact ea.ge
    · exact eb.ge
  let M := (InvertibleSheaf.pullback f).obj (twistOne K)
  let t (i : Fin 2) := f.pullbackSectionsLE (twist K) _ _ (le i) (basisSection K i)
  have gen (i : Fin 2) : Generates M (t i) := by
    have h : Generates (twistOne K) (basisSection K i) :=
      basis_gen (P := twistOne K) (Iso.refl _) i
    unfold t
    rw [Scheme.Hom.pullbackSectionsLE_apply]
    exact (h.pull (Proj.isAffineOpen_basicOpen _ _ (coord_mem K i) one_pos) f).restrict
      (homOfLE (le i))
  refine two_frames (L := L) (M := M) U cover
    (fun i ↦ L.obj.presheaf.map (U i).leTop.op (s i)) t ?_ gen ?_
  · intro i
    unfold Generates
    rw [nonvanishingLocus_map]
    exact le_inf le_rfl le_rfl
  intro W l r
  have hl := l.le.trans (le 0)
  have hr := r.le.trans (le 1)
  refine ⟨f.appLE _ W hl (affineCoordinate K 0), ?_, ?_⟩
  · have eq := congrArg (L.obj.presheaf.map l.op) (p.first (le 0))
    erw [map_smul, ← CommRingCat.comp_apply, Scheme.Hom.appLE_map] at eq
    exact eq.trans (by erw [← Functor.map_comp_apply, ← Functor.map_comp_apply]; rfl)
  · have h : W ≤ f ⁻¹ᵁ both K := le_inf hl hr
    unfold t
    erw [Scheme.Hom.pullbackSectionsLE_apply, Scheme.Hom.pullbackSectionsLE_apply,
      ← Functor.map_comp_apply, ← Functor.map_comp_apply]
    have eq := pulled_transition f W h hl hr
    rw [Scheme.Hom.pullbackSectionsLE_apply, Scheme.Hom.pullbackSectionsLE_apply] at eq
    exact eq

end Pencil

theorem RationalModel.exceptional_pencil_pullback {k : Type u} [Field k] [Infinite k]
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
      Subsingleton (Cohomology (Pencil.quotient p) 0) ∧
      Subsingleton (Cohomology (Pencil.quotient p) 1) := by
  intro J f V B E i L mx fieldI K
  obtain ⟨es, proper, dim, _, con, _, van, _⟩ := h.exceptional_duality y cl U hy
  obtain ⟨a, b, cov, ha, hb⟩ := h.exceptional_pencil_cover y cl U hy
  obtain ⟨p, over, fin, ea, eb, hp⟩ := Pencil.finite_map_with_ratios K L a b cov ha hb
  exact ⟨es, p, over, fin, Pencil.dominant p dim, Pencil.pullback_iso p L a b cov ea eb hp,
    Pencil.quotient_acyclic p dim con.surjective van⟩

end Surfaces.Eff
