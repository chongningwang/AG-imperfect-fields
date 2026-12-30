/-
Copyright (c) 2026 The Surfaces contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Ramification contributors
-/
module

public import Curves.FiniteSupport
public import Curves.TraceFormula

/-! # Euler differences on a possibly singular curve -/

@[expose] public section
noncomputable section

open CategoryTheory Limits AlgebraicGeometry TauCeti.AlgebraicGeometry MonoidalCategory
open AlgebraicGeometry.Scheme.Modules
open TauCeti.AlgebraicGeometry.Scheme.Modules (Cohomology)

universe u

namespace Curves

attribute [local instance] cohomologyBaseModule

attribute [local instance] stalkModule

variable (k : Type u) [Field k] {X : Scheme.{u}} [X.Over (Spec (.of k))] [X.IsCurveOver k]
  {E F : X.Modules} (φ : E ⟶ F) [Mono φ]

omit [Mono φ] in
theorem cokernel_support [E.IsQuasicoherent] [F.IsQuasicoherent] [F.IsFiniteType]
    (h : Subsingleton ((cokernel φ : X.Modules).presheaf.stalk (genericPoint X))) :
    {x : X | Nontrivial ((cokernel φ : X.Modules).presheaf.stalk x)}.Finite := by
  have := Scheme.IsCurveOver.isNoetherian k X
  let Q : X.Modules := cokernel φ
  exact Q.finite_setOf_nontrivial_stalk_of_subsingleton_stalk_genericPoint
    (fun U ↦ finite_sections_of_isAffineOpen Q U U.property)
    (Scheme.IsCurveOver.topologicalKrullDim_eq_one k).le h

theorem euler_cokernel_of_finite [E.IsQuasicoherent] [F.IsQuasicoherent] [F.IsFiniteType]
    (h : Subsingleton ((cokernel φ : X.Modules).presheaf.stalk (genericPoint X)))
    (hf : ∀ n, FiniteDimensional k (Cohomology F n))
    (hv : Subsingleton (Cohomology F 2)) :
    eulerCharBelow k X F 2 - eulerCharBelow k X E 2 =
      eulerCharBelow k X (cokernel φ) 2 := by
  let Q : X.Modules := cokernel φ
  have hs := TauCeti.cokernelSequence_shortExact φ
  have hq := cokernel_support k φ h
  have h₀ : FiniteDimensional k (Cohomology Q 0) := by
    have := finite_globalSections_of_finite_support Q k hq
    exact Module.Finite.equiv (cohomologyZeroBaseLinearEquiv k X Q).symm
  have h₁ (n : ℕ) (hn : n < 2) (hn' : 0 < n) : FiniteDimensional k (Cohomology E n) := by
    have : n = 1 := by omega
    subst n
    have : FiniteDimensional k (Cohomology (ShortComplex.cokernelSequence φ).X₂ 1) := hf 1
    have : FiniteDimensional k (Cohomology (ShortComplex.cokernelSequence φ).X₃ 0) := h₀
    exact finiteDimensional_cohomology_X₁ k X hs 0 1 rfl
  have h₂ : Subsingleton (Cohomology E 2) :=
    TauCeti.AlgebraicGeometry.Scheme.Modules.subsingleton_cohomology_X₁ hs 1 2 rfl
    (subsingleton_cohomology_succ_of_finite_support Q k hq 0) hv
  exact sub_eq_iff_eq_add.mpr ((eulerCharBelow_eq_add k hs 2 h₁
    (fun n _ ↦ hf n) h₂).trans (add_comm _ _))

theorem euler_sub_eq_colength [E.IsQuasicoherent] [F.IsQuasicoherent] [F.IsFiniteType]
    (h : Subsingleton ((cokernel φ : X.Modules).presheaf.stalk (genericPoint X)))
    (hf : ∀ n, FiniteDimensional k (Cohomology F n))
    (hv : Subsingleton (Cohomology F 2)) :
    eulerCharBelow k X F 2 - eulerCharBelow k X E 2 =
      ∑ᶠ x : closedPoints X,
        (Module.finrank k ((cokernel φ : X.Modules).presheaf.stalk x.val) : ℤ) := by
  rw [euler_cokernel_of_finite k φ h hf hv,
    eulerCharBelow_eq_finsum_length _ k (cokernel_support k φ h)]
  refine finsum_congr fun x ↦ ?_
  rw [finrank_stalk, Nat.cast_mul]

end Curves
