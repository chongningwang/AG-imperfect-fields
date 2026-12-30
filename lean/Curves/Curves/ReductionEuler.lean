/-
Copyright (c) 2026 The Surfaces contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Ramification contributors
-/
module

public import Curves.ReducedExtension
public import TauCeti.AlgebraicGeometry.Cohomology.Trivial
public import TauCeti.AlgebraicGeometry.Curves.Cohomology.Basic
public import TauCeti.AlgebraicGeometry.IdealSheaf.Sequence
public import TauCeti.AlgebraicGeometry.Cohomology.ClosedImmersion.Linear

/-! # The Euler characteristic of a closed subscheme on a two-affine cover -/

@[expose] public section
noncomputable section

open CategoryTheory Limits AlgebraicGeometry TauCeti.AlgebraicGeometry MonoidalCategory
open AlgebraicGeometry.Scheme.Modules
open TauCeti.AlgebraicGeometry.Scheme.Modules (Cohomology)

universe u

namespace Curves.ConstantExtension

attribute [local instance] cohomologyBaseModule

/-- Additivity for a closed integral curve in a scheme covered by two affine opens.
Only the ambient structure sheaf needs a separate finiteness argument. -/
theorem euler_closed (K : Type u) [Field K] {X : Scheme.{u}} [X.Over (Spec (.of K))]
    [IsSeparated (X ↘ Spec (.of K))] (I : X.IdealSheafData) [I.subscheme.IsCurveOver K]
    (cover : ∃ U V : X.Opens, IsAffineOpen U ∧ IsAffineOpen V ∧ U ⊔ V = ⊤)
    (fin : ∀ n, FiniteDimensional K (Cohomology (InvertibleSheaf.trivial X).obj n)) :
    eulerCharBelow K X (𝟙_ X.Modules) 2 =
      eulerCharBelow K X I.sheaf 2 + eulerCharBelow K I.subscheme (𝟙_ I.subscheme.Modules) 2 := by
  let S := ShortComplex.mk _ _ I.sheafι_toPushforwardSubscheme
  have hs : S.ShortExact := I.shortExact_toPushforwardSubscheme
  have h₂ (n : ℕ) : FiniteDimensional K (Cohomology S.X₂ n) := by
    have := fin n
    exact Module.Finite.equiv (trivialCohomologyBaseLinearEquiv K X n)
  let _ := cohomologyBaseModule K I.subscheme (𝟙_ I.subscheme.Modules) 0
  have h₃ : FiniteDimensional K (Cohomology S.X₃ 0) :=
    (I.subschemeι.moduleFinite_cohomology_pushforward_iff K _ 0).mpr
      (Module.Finite.equiv (trivialCohomologyBaseLinearEquiv K I.subscheme 0))
  have h₁ (n : ℕ) (hn : n < 2) (hn' : 0 < n) : FiniteDimensional K (Cohomology S.X₁ n) := by
    have : n = 1 := by omega
    subst n
    have := h₂ 1
    exact finiteDimensional_cohomology_X₁ K X hs 0 1 rfl
  have hv := subsingleton_cohomology_of_two_le_of_isSeparated (R := K) cover I.sheaf 2 le_rfl
  exact (eulerCharBelow_eq_add K hs 2 h₁ (fun n _ ↦ h₂ n) hv).trans
    (congrArg (_ + ·) (I.subschemeι.eulerCharBelow_pushforward K (𝟙_ I.subscheme.Modules) 2))

variable (k K : Type u) [Field k] [Field K] [Algebra k K]
  (C : Scheme.{u}) [C.Over (Spec (.of k))] [C.IsCurveOver k] [IsRegular C]

/-- The two affine opens of the regular curve pull back to an affine cover even
when changing the constants creates nilpotents. -/
theorem affine_cover :
    ∃ U V : (base k K C).Opens, IsAffineOpen U ∧ IsAffineOpen V ∧ U ⊔ V = ⊤ := by
  let r := projection k K C
  have : IsAffineHom r := MorphismProperty.of_isPullback (square k K C).flip inferInstance
  obtain ⟨U, V, hU, hV, h⟩ := C.exists_two_affine_opens (k := k)
  exact ⟨_, _, hU.preimage r, hV.preimage r, by rw [← r.preimage_sup, h, r.preimage_top]⟩

end Curves.ConstantExtension
