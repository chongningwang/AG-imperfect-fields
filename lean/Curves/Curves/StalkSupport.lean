/-
Copyright (c) 2026 The Curves contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Curves contributors
-/
module

public import Curves.CompletedIso
public import Curves.PointPlace

/-! # Surjectivity and parameters in completed modifications -/

@[expose] public section

open AlgebraicGeometry CategoryTheory TauCeti.AlgebraicGeometry IsLocalRing

universe u

namespace Curves.Modification

theorem completed_uniformizer {B : Type*} [CommRing B] [IsDomain B]
    [IsDiscreteValuationRing B] {t : B} (ht : Irreducible t) :
    Irreducible (algebraMap B (AdicCompletion (maximalIdeal B) B) t) := by
  rw [IsDiscreteValuationRing.irreducible_iff_uniformizer] at ht ⊢
  rw [AdicCompletion.maximalIdeal_eq_map]
  exact (congrArg (Ideal.map (algebraMap B (AdicCompletion (maximalIdeal B) B))) ht).trans
    (by rw [Ideal.map_span, Set.image_singleton])

variable {V W : Scheme.{u}} (k : Type u) [Field k]
  [V.Over (Spec (.of k))] [W.Over (Spec (.of k))]
  (f : V ⟶ W) [f.IsOver (Spec (.of k))]

theorem stalk_local (x : V) : IsLocalHom (stalkAlg k f x) :=
  ⟨fun a h ↦ IsLocalHom.map_nonunit (f := (f.stalkMap x).hom) a h⟩

theorem completed_power (x : V) {t : V.presheaf.stalk x} {q : ℕ}
    (ht : t ^ q ∈ (stalkAlg k f x).range) :
    algebraMap _ (completedStalk x) t ^ q ∈ completedBase f k x := by
  obtain ⟨b, hb⟩ := ht
  rw [← map_pow, ← hb]
  exact of_mem_completedBase f k x b

theorem completed_residue [V.IsCurveOver k] [IsRegular V] (w : closedPoints V)
    (hr : Module.finrank k (V.residueField w.val) = 1) :
    Module.finrank k (ResidueField (completedStalk w.val)) = 1 := by
  have := closedPoint_dvr k w
  exact (residueEquiv k (V.presheaf.stalk w.val)).toLinearEquiv.finrank_eq.symm.trans hr

theorem completedDelta_of_surjective [IsFinite f] [IsModification f] [W.IsCurveOver k]
    [IsIntegral V] (hi : Function.Injective f) (x : V)
    (hs : Function.Surjective (stalkAlg k f x)) : completedDelta f k x = 0 := by
  rw [(completed_spec f k x (fun _ h ↦ hi h)).2]
  let _ := (f.stalkMap x).hom.toAlgebra
  have := stalkTower f k x
  have he : (1 : Submodule (W.presheaf.stalk (f x)) (V.presheaf.stalk x)) = ⊤ := by
    apply top_unique
    intro a _
    obtain ⟨b, rfl⟩ := hs a
    exact Submodule.mem_one.mpr ⟨b, rfl⟩
  unfold localDelta
  have : Subsingleton (V.presheaf.stalk x ⧸
      (1 : Submodule (W.presheaf.stalk (f x)) (V.presheaf.stalk x))) := by
    rw [he]
    infer_instance
  exact Module.finrank_zero_of_subsingleton

end Curves.Modification
