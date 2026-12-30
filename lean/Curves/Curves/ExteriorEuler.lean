/-
Copyright (c) 2026 The Curves contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Curves contributors
-/
module

public import Curves.DualEuler
public import Curves.ExteriorStalk
public import Curves.ExteriorLength

/-! # Equal-rank modifications and the Euler characteristic of the top exterior power -/

@[expose] public section
noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry TauCeti.AlgebraicGeometry
open AlgebraicGeometry.Scheme.Modules

universe u

namespace Curves.Exterior

open FiniteLocallyFreeSheaf

variable {X : Scheme.{u}} {n : ℕ} (E F : FixedRank X n)

def topBundle : FiniteLocallyFreeSheaf X :=
  ⟨power E.obj.obj n, SheafOfModules.isFiniteLocallyFree_exteriorPower E.obj.obj n E.obj.property⟩

theorem topBundle_rank (x : X) : (topBundle E).rank x = 1 := by
  have he : topBundle E = (FiniteLocallyFreeSheaf.exteriorPower X n).obj E.obj := by
    apply CategoryTheory.ObjectProperty.FullSubcategory.ext
    exact (exteriorPower_obj_obj n E.obj).symm
  rw [he, rank_exteriorPower_apply, FixedRank.rank_apply, Nat.choose_self]

variable (k : Type u) [Field k] [X.Over (Spec (.of k))] [X.IsCurveOver k]
  (φ : E.obj.obj ⟶ F.obj.obj) [Mono φ]

include k

theorem top_stalk (x : X) :
    Function.Injective (stalkMap (powerMap n φ) x) ∧
    Module.length (X.presheaf.stalk x)
      ((cokernel (powerMap n φ) : X.Modules).presheaf.stalk x) =
    Module.length (X.presheaf.stalk x) ((cokernel φ : X.Modules).presheaf.stalk x) := by
  have : Ring.KrullDimLE 1 (X.presheaf.stalk x) := by
    rw [Ring.krullDimLE_iff, ringKrullDim_stalk_eq_coheight, Nat.cast_one]
    exact (TauCeti.coheight_le_topologicalKrullDim x).trans
      (Scheme.IsCurveOver.topologicalKrullDim_eq_one k).le
  have := Scheme.IsCurveOver.isNoetherian k X
  obtain ⟨_, _⟩ := finite_free_stalk E.obj.property x
  obtain ⟨_, _⟩ := finite_free_stalk F.obj.property x
  have he : (power E.obj.obj n).IsQuasicoherent :=
    inferInstanceAs (topBundle E).obj.IsQuasicoherent
  have hf : (power F.obj.obj n).IsQuasicoherent :=
    inferInstanceAs (topBundle F).obj.IsQuasicoherent
  obtain ⟨U, hu, hx, -⟩ := exists_isAffineOpen_mem_and_subset (TopologicalSpace.Opens.mem_top x)
  let y : U := ⟨x, hx⟩
  have hc := cokernel_comparison _ _ (stalkEquiv E.obj.obj hu n y)
    (stalkEquiv F.obj.obj hu n y) (stalk_naturality hu n y φ)
  have hd := TopExterior.injective_length (n := n) (stalkMap φ x)
    (stalkMap_injective φ (app_injective_of_mono φ) x)
    ((finrank_stalk_eq_rank E.obj x).trans (FixedRank.rank_apply E x))
    ((finrank_stalk_eq_rank F.obj x).trans (FixedRank.rank_apply F x))
  exact ⟨hc.1.mpr hd.1, (cokernelStalkEquiv (powerMap n φ) x).length_eq.trans
    (hc.2.trans (hd.2.trans (cokernelStalkEquiv φ x).length_eq.symm))⟩

theorem top_mono : Mono (powerMap n φ) :=
  mono_of_stalkMap_injective _ fun x ↦ (top_stalk E F k φ x).1

variable [∀ x : X, IsRegularLocalRing (X.presheaf.stalk x)]

include φ in
theorem euler_difference :
    eulerCharBelow k X (power F.obj.obj n) 2 - eulerCharBelow k X (power E.obj.obj n) 2 =
      eulerCharBelow k X F.obj.obj 2 - eulerCharBelow k X E.obj.obj 2 := by
  have := top_mono E F k φ
  have qc (G : FixedRank X n) : (power G.obj.obj n).IsQuasicoherent :=
    inferInstanceAs (topBundle G).obj.IsQuasicoherent
  have ft (G : FixedRank X n) : (power G.obj.obj n).IsFiniteType :=
    inferInstanceAs (topBundle G).obj.IsFiniteType
  have := qc E
  have := qc F
  have := ft E
  have := ft F
  have h := generic_bijective E.obj F.obj φ (app_injective_of_mono φ) (by simp)
  have hd := generic_bijective (topBundle E) (topBundle F) (powerMap n φ)
    (app_injective_of_mono (powerMap n φ)) (by rw [topBundle_rank, topBundle_rank])
  rw [eulerCharBelow_sub_eq_cokernel_length k (powerMap n φ) (cokernel_stalk_zero _ _ hd.2),
    eulerCharBelow_sub_eq_cokernel_length k φ (cokernel_stalk_zero _ _ h.2)]
  exact finsum_congr fun x ↦ by rw [(top_stalk E F k φ x.val).2]

end Curves.Exterior
