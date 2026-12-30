/-
Copyright (c) 2026 The Curves contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Ramification contributors
-/
module

public import Curves.FiniteSupport
public import TauCeti.AlgebraicGeometry.Modules.StructureSheafSequence
public import TauCeti.AlgebraicGeometry.Curves.Normalization
public import TauCeti.AlgebraicGeometry.IdealSheaf.Conductor.Cokernel

/-! # The Euler characteristic of a finite modification of an integral curve -/

@[expose] public section
noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry MonoidalCategory
open AlgebraicGeometry.Scheme.Modules TauCeti.AlgebraicGeometry
open TauCeti.AlgebraicGeometry.Scheme.Modules (Cohomology)

universe u

namespace Curves.Modification

attribute [local instance] Curves.stalkModule

variable {V W : Scheme.{u}} (f : V ⟶ W)

/-- The quotient of the direct image of the structure sheaf by the base functions. -/
abbrev quotient : W.Modules :=
  cokernel (SheafOfModules.unitToPushforwardObjUnit f.toRingCatSheafHom)

variable [IsFinite f]

local instance : (quotient f).IsQuasicoherent :=
  f.isQuasicoherent_cokernel_unitToPushforwardObjUnit

local instance : (quotient f).IsFiniteType :=
  f.isFiniteType_cokernel_unitToPushforwardObjUnit

/-- The nonzero stalks are exactly the points of the conductor subscheme. -/
theorem nontrivial_iff (x : W) :
    Nontrivial ((quotient f).presheaf.stalk x) ↔ x ∈ f.conductor.support := by
  have h := fun U : W.affineOpens ↦ finite_sections_of_isAffineOpen (quotient f) U U.property
  rw [← f.annihilator_cokernel_unitToPushforwardObjUnit h]
  exact ((quotient f).mem_support_annihilator_iff_nontrivial_stalk h).symm

variable [IsModification f] (k : Type u) [Field k] [W.Over (Spec (.of k))] [W.IsCurveOver k]

include k in
/-- A modification is an isomorphism on a dense open. Its quotient is supported
on finitely many closed points, even when the base is singular. -/
theorem finite_support : {x : W | Nontrivial ((quotient f).presheaf.stalk x)}.Finite := by
  have := Scheme.IsCurveOver.isNoetherian k W
  apply (quotient f).finite_setOf_nontrivial_stalk_of_subsingleton_stalk_genericPoint
    (fun U ↦ finite_sections_of_isAffineOpen (quotient f) U U.property)
    (Scheme.IsCurveOver.topologicalKrullDim_eq_one k).le
  rw [← not_nontrivial_iff_subsingleton, nontrivial_iff]
  obtain ⟨U, hu, -, _⟩ := IsModification.exists_isIso_morphismRestrict (f := f)
  have : Nonempty U := hu.nonempty.to_subtype
  exact f.notMem_support_conductor_of_isIso_morphismRestrict (Scheme.genericPoint_mem U)

/-- Dimension of the local quotient over the ground field. -/
def delta (x : W) : ℕ := Module.finrank k ((quotient f).presheaf.stalk x)

theorem finite_stalk (x : W) : Module.Finite k ((quotient f).presheaf.stalk x) :=
  finite_stalk_of_finite_support (quotient f) k (finite_support f k) x

theorem delta_eq_zero_iff (x : W) : delta f k x = 0 ↔ x ∉ f.conductor.support := by
  have := finite_stalk f k x
  rw [delta, Module.finrank_zero_iff, ← not_nontrivial_iff_subsingleton, nontrivial_iff]

theorem delta_finite_support :
    (Function.support fun x : closedPoints W ↦ delta f k x.val).Finite := by
  apply ((finite_support f k).preimage (Subtype.val_injective
    (p := fun x ↦ x ∈ closedPoints W)).injOn).subset
  intro x hx
  exact (nontrivial_iff f x.val).mpr (by_contra fun h ↦ hx ((delta_eq_zero_iff f k x.val).mpr h))

variable [V.Over (Spec (.of k))] [IsReduced V] [f.IsOver (Spec (.of k))]

/-- The Euler characteristic increase is the sum of local colengths over the
ground field. No residue separability or regularity of the target is required. -/
theorem euler_sub_eq_sum_delta :
    eulerCharBelow k V (𝟙_ V.Modules) 2 - eulerCharBelow k W (𝟙_ W.Modules) 2 =
      ∑ᶠ x : closedPoints W, (delta f k x.val : ℤ) := by
  have hf := finite_support f k
  have he := Scheme.eulerCharBelow_trivial_of_isModification k f
  have htr (X : Scheme.{u}) [X.Over (Spec (.of k))] :
      eulerCharBelow k X (InvertibleSheaf.trivial X).obj 2 =
        eulerCharBelow k X (𝟙_ X.Modules) 2 := by
    let _ : ∀ m, Module k (Cohomology (SheafOfModules.unit X.ringCatSheaf) m) :=
      cohomologyBaseModule k X _
    rw [eulerCharBelow_two, eulerCharBelow_two,
      (trivialCohomologyBaseLinearEquiv k X 0).finrank_eq,
      (trivialCohomologyBaseLinearEquiv k X 1).finrank_eq]
    rfl
  rw [htr V, htr W] at he
  change eulerCharBelow k V (𝟙_ V.Modules) 2 = eulerCharBelow k W (𝟙_ W.Modules) 2 +
    (Module.finrank k Γ(quotient f, ⊤) : ℤ) at he
  rw [he, add_sub_cancel_left, ← eulerCharBelow_succ_of_finite_support (quotient f) k hf 1,
    eulerCharBelow_eq_finsum_length (quotient f) k hf]
  refine finsum_congr fun x ↦ ?_
  rw [delta, finrank_stalk, Nat.cast_mul]

end Curves.Modification
