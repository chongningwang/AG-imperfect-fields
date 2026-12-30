/-
Copyright (c) 2026 The Surfaces contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Surfaces contributors
-/
module

public import Surfaces.Eff.DualFrames
public import Surfaces.Red.Models.Local.ChartBasic

/-! # Identifying a line bundle from the ratios of local generators -/

public section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry Surfaces.Red
open TauCeti.AlgebraicGeometry.LineBundleClass Scheme.Modules MonoidalCategory

namespace Surfaces.Eff

universe u

namespace Pencil

variable {X : Scheme.{u}} {L M : InvertibleSheaf X}

private theorem tensor_frame {U : X.Opens} {s : Γ(L.obj, U)} (hs : Generates L s)
    (P : InvertibleSheaf X) : Function.Bijective (tmulRight P.obj s) :=
  bijective_tmulRight _ _ (by
    simpa only [Category.comp_id] using (le_nonvanishingLocus_iff _ (𝟙 U)).mp hs)

/-- Equality of ratios suffices even when the base has nilpotents. -/
theorem iso_of_ratios {ι : Type*} (U : ι → X.Opens) (cover : ⊤ ≤ iSup U)
    (s : ∀ i, Γ(L.obj, U i)) (t : ∀ i, Γ(M.obj, U i))
    (gen : ∀ i, Generates L (s i)) (gen' : ∀ i, Generates M (t i))
    (compat : ∀ (i j) (r : Γ(X, U i ⊓ U j)),
      r • L.obj.presheaf.map (homOfLE (inf_le_left : U i ⊓ U j ≤ U i)).op (s i) =
        L.obj.presheaf.map (homOfLE (inf_le_right : U i ⊓ U j ≤ U j)).op (s j) →
      r • M.obj.presheaf.map (homOfLE (inf_le_left : U i ⊓ U j ≤ U i)).op (t i) =
        M.obj.presheaf.map (homOfLE (inf_le_right : U i ⊓ U j ≤ U j)).op (t j)) :
    Nonempty (L.obj ≅ M.obj) := by
  obtain ⟨P, rep⟩ := mk_surjective (mk M / mk L)
  obtain ⟨e⟩ := mk_eq_mk_iff.mp (show mk M = mk (P.tensorProduct L) by
    rw [mk_tensorProduct, rep, div_mul_cancel])
  let f : M.obj ≅ P.obj ⊗ L.obj := e ≪≫ P.tensorProductObjIso L
  choose w hw using fun i ↦ (tensor_frame (gen i) P).2 (f.hom.app (U i) (t i))
  have genw (i : ι) : Generates P (w i) := by
    have : TauCeti.AlgebraicGeometry.SheafOfModules.isInvertible X (P.obj ⊗ L.obj) :=
      (Serre.product P L).property
    have h := nonvanishingLocus_hom_app f (t i)
    rw [← hw, LinearSystem.tensor_locus] at h
    exact (gen' i).trans (h.symm.le.trans inf_le_left)
  have restrict (i : ι) {V : X.Opens} (j : V ⟶ U i) :
      tmulRight P.obj (L.obj.presheaf.map j.op (s i)) (P.obj.presheaf.map j.op (w i)) =
        f.hom.app V (M.obj.presheaf.map j.op (t i)) := by
    rw [← map_tmulRight, hw]
    exact (PresheafOfModules.naturality_apply f.hom.val j.op _).symm
  have triv : mk P = 1 := by
    apply glue_frames U cover w genw
    intro i j
    let l : U i ⊓ U j ⟶ U i := homOfLE inf_le_left
    let r : U i ⊓ U j ⟶ U j := homOfLE inf_le_right
    obtain ⟨b, hb, -⟩ := ((gen i).restrict l).coeff (L.obj.presheaf.map r.op (s j))
    apply (tensor_frame ((gen j).restrict r) P).1
    change tmulRight P.obj _ (P.obj.presheaf.map l.op (w i)) =
      tmulRight P.obj _ (P.obj.presheaf.map r.op (w j))
    rw [restrict j r, ← hb, tmulRight_smul, restrict i l, ← Hom.app_smul]
    exact congrArg (fun y ↦ f.hom.app _ y) (compat i j b hb)
  exact mk_eq_mk_iff.mp (div_eq_one.mp (rep.symm.trans triv)).symm

end Pencil

end Surfaces.Eff
