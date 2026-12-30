/-
Copyright (c) 2026 The Surfaces contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Surfaces contributors
-/
module

public import Surfaces.Eff.FiberLifting

/-! # Generation on a finite quotient of an adjoint sheaf

A failure of generation yields an intermediate extension whose inclusion
of the dualizing sheaf splits by trace duality. Purity rules out a complement.
The argument applies to a noninvertible dualizing sheaf.
-/

public section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry TauCeti.AlgebraicGeometry
open Scheme.Modules

namespace Surfaces.Eff

universe u

variable {k : Type u} [Field k] {X : Scheme.{u}} [X.Over (Spec (.of k))]

theorem DualizingAt.retraction {W T : X.Modules} [W.IsFinitePresentation]
    [T.IsFinitePresentation] (can : DualizingAt k X 1 W) (j : W ⟶ T)
    (inj : Function.Injective (cohomologyMapBaseLinear k X j 1)) :
    ∃ r : T ⟶ W, j ≫ r = 𝟙 W := by
  obtain ⟨trace, perfect⟩ := can
  obtain ⟨p, hp⟩ := LinearMap.exists_leftInverse_of_injective _
    (LinearMap.ker_eq_bot.mpr inj)
  obtain ⟨r, hr⟩ := (perfect T inferInstance).surjective (trace.comp p)
  refine ⟨r, (perfect W inferInstance).injective ?_⟩
  change trace.comp (cohomologyMapBaseLinear k X (j ≫ r) 1) =
    trace.comp (cohomologyMapBaseLinear k X (𝟙 W) 1)
  change trace.comp (cohomologyMapBaseLinear k X r 1) = _ at hr
  rw [cohomologyMapBaseLinear_comp, ← LinearMap.comp_assoc, hr, LinearMap.comp_assoc,
    hp, cohomologyMapBaseLinear_id]

namespace AdjointGeneration

variable {S : ShortComplex X.Modules}

/-- A complement to the dualizing sheaf would inject into the quotient. -/
private theorem split (ex : S.ShortExact)
    (pure : ∀ (P : X.Modules) (b : P ⟶ S.X₂), Mono (b ≫ S.g) → b = 0)
    {T : X.Modules} (i : T ⟶ S.X₂) [Mono i] (j : S.X₁ ⟶ T) (fac : j ≫ i = S.f)
    (r : T ⟶ S.X₁) (ret : j ≫ r = 𝟙 _) : i ≫ S.g = 0 := by
  have := ex.mono_f
  have mon : Mono ((kernel.ι r ≫ i) ≫ S.g) := by
    refine Preadditive.mono_of_cancel_zero _ fun {A} a h ↦ ?_
    have z : (a ≫ kernel.ι r ≫ i) ≫ S.g = 0 := by simpa only [Category.assoc] using h
    let t := ex.exact.lift _ z
    have ht : t ≫ j = a ≫ kernel.ι r := by
      rw [← cancel_mono i, Category.assoc, fac]
      exact ex.exact.lift_f _ z
    have tz : t = 0 := by
      have h' := congrArg (· ≫ r) ht
      simpa only [Category.assoc, ret, Category.comp_id, kernel.condition, comp_zero] using h'
    rw [← cancel_mono (kernel.ι r), ← ht, tz, zero_comp, zero_comp]
  have ik : kernel.ι r = 0 := by
    rw [← cancel_mono i, zero_comp]
    exact pure _ _ mon
  have mono : Mono r := Abelian.mono_of_kernel_ι_eq_zero _ ik
  have eq : r ≫ j = 𝟙 _ := by rw [← cancel_mono r, Category.assoc, ret, Category.comp_id,
    Category.id_comp]
  rw [← Category.id_comp i, ← eq, Category.assoc, Category.assoc, ← Category.assoc j,
    fac, S.zero, comp_zero]

private theorem inj_of_one {A B : Type u} [AddCommGroup A] [AddCommGroup B]
    [Module k A] [Module k B] (f : A →ₗ[k] B) (one : Module.finrank k A = 1)
    (x : A) (ne : f x ≠ 0) : Function.Injective f := by
  apply (injective_iff_map_eq_zero f).mpr
  intro y hy
  by_contra ny
  obtain ⟨c, rfl⟩ := (finrank_eq_one_iff_of_ne_zero' y ny).mp one x
  exact ne (by rw [f.map_smul, hy, smul_zero])

private theorem dim_contra {A B : Type u} [AddCommGroup A] [AddCommGroup B]
    [Module k A] [Module k B] (one : Module.finrank k B = 1)
    (two : 2 ≤ Module.finrank k A) {f : A →ₗ[k] B} (d : Function.Injective f) : False := by
  have := Module.finite_of_finrank_pos (R := k) (M := B) (by omega)
  have le := LinearMap.finrank_le_finrank_of_injective d
  omega

/-- If an epimorphic quotient of the cut detects no global sections coming
from the middle term, then it detects no sections of the cut at all. -/
theorem cut [IsLocallyNoetherian X] (ex : S.ShortExact)
    [S.X₁.IsFinitePresentation] [S.X₂.IsFinitePresentation]
    (can : DualizingAt k X 1 S.X₁) (one : Module.finrank k (Cohomology S.X₁ 1) = 1)
    (two : 2 ≤ Module.finrank k (Cohomology S.X₃ 0))
    (pure : ∀ (P : X.Modules) (b : P ⟶ S.X₂), Mono (b ≫ S.g) → b = 0)
    {P : X.Modules} [P.IsQuasicoherent] (q : S.X₃ ⟶ P) [Epi q]
    (kill : ∀ s, (S.g ≫ q).app ⊤ s = 0) : ∀ t, q.app ⊤ t = 0 := by
  intro t
  by_contra bad
  obtain ⟨x, rfl⟩ := (cohomologyZeroEquiv S.X₃).surjective t
  let p := S.g ≫ q
  have := ex.epi_g
  have T : (ShortComplex.kernelSequence p).ShortExact :=
    .mk' (ShortComplex.kernelSequence_exact _) inferInstance inferInstance
  let j := kernel.lift p S.f (by unfold p; rw [← Category.assoc, S.zero, zero_comp])
  have fac : j ≫ kernel.ι p = S.f := kernel.lift_ι _ _ _
  let φ : S ⟶ ShortComplex.kernelSequence p :=
    ShortComplex.Hom.mk j (𝟙 _) q (by exact fac.trans (Category.comp_id _).symm)
      (by exact Category.id_comp p)
  have ne : cohomologyMap j 1 (cohomologyδ ex 0 1 rfl x) ≠ 0 := by
    intro h
    have z := (cohomologyδ_naturality ex T φ 0 1 rfl x).symm.trans h
    obtain ⟨y, hy⟩ := (exact_cohomologyMap_cohomologyδ T 0 1 rfl _).mp z
    change cohomologyMap p 0 y = cohomologyMap q 0 x at hy
    apply bad
    rw [← cohomologyZeroEquiv_cohomologyMap, ← hy]
    exact (cohomologyZeroEquiv_cohomologyMap p y).trans (kill _)
  have inj : Function.Injective (cohomologyMapBaseLinear k X j 1) := by
    apply inj_of_one _ one (cohomologyδ ex 0 1 rfl x)
    rw [coe_cohomologyMapBaseLinear]
    exact ne
  have := isFinitePresentation_kernel p
  obtain ⟨r, ret⟩ := can.retraction j inj
  have zero := split ex pure (kernel.ι p) j fac r ret
  have vanish (s : Γ(S.X₂, ⊤)) : S.g.app ⊤ s = 0 := by
    obtain ⟨w, hw⟩ := (exact_sections T s).mp (kill s)
    change (kernel.ι p).app ⊤ w = s at hw
    rw [← hw]
    have hz := congrArg (fun b ↦ b.app ⊤) zero
    rw [Hom.comp_app, Hom.zero_app] at hz
    exact ConcreteCategory.congr_hom hz w
  have d : Function.Injective (cohomologyδBaseLinear k X ex 0 1 rfl) := by
    apply (injective_iff_map_eq_zero _).mpr
    intro a ha
    obtain ⟨b, rfl⟩ := (exact_cohomologyMapBaseLinear_cohomologyδBaseLinear k X ex 0 a).mp ha
    rw [coe_cohomologyMapBaseLinear]
    apply (cohomologyZeroEquiv S.X₃).injective
    rw [cohomologyZeroEquiv_cohomologyMap, vanish, map_zero]
  exact dim_contra one two d

/-- Any evaluation morphism containing all sections generates the quotient.
For a hyperplane cut this is the surjectivity needed along the cut. -/
theorem generate_cut [IsLocallyNoetherian X] (ex : S.ShortExact)
    [S.X₁.IsFinitePresentation] [S.X₂.IsFinitePresentation] [S.X₃.IsQuasicoherent]
    (can : DualizingAt k X 1 S.X₁) (one : Module.finrank k (Cohomology S.X₁ 1) = 1)
    (two : 2 ≤ Module.finrank k (Cohomology S.X₃ 0))
    (pure : ∀ (P : X.Modules) (b : P ⟶ S.X₂), Mono (b ≫ S.g) → b = 0)
    (gen : GeneratedBySections S.X₃) {A : X.Modules} [A.IsQuasicoherent]
    (b : A ⟶ S.X₂) (sur : Function.Surjective (b.app ⊤)) : Epi (b ≫ S.g) := by
  apply Abelian.epi_of_cokernel_π_eq_zero
  apply gen
  have := isQuasicoherent_cokernel (b ≫ S.g)
  apply cut ex can one two pure
  intro s
  obtain ⟨t, rfl⟩ := sur s
  rw [← ConcreteCategory.comp_apply, ← Hom.comp_app, ← Category.assoc,
    cokernel.condition, Hom.zero_app]
  rfl

/-- Enlarging the dualizing sheaf by a nonzero acyclic quotient kills H¹
provided no nonzero subsheaf of the enlargement injects into that quotient. -/
theorem vanish (ex : S.ShortExact) [S.X₁.IsFinitePresentation] [S.X₂.IsFinitePresentation]
    (can : DualizingAt k X 1 S.X₁) (one : Module.finrank k (Cohomology S.X₁ 1) = 1)
    (pure : ∀ (P : X.Modules) (b : P ⟶ S.X₂), Mono (b ≫ S.g) → b = 0)
    (nz : S.g ≠ 0) (acyclic : Subsingleton (Cohomology S.X₃ 1)) :
    Subsingleton (Cohomology S.X₂ 1) := by
  suffices ∀ y : Cohomology S.X₂ 1, y = 0 from ⟨fun x y ↦ (this x).trans (this y).symm⟩
  intro y
  obtain ⟨x, rfl⟩ := (exact_cohomologyMap_cohomologyMap ex 1 y).mp (acyclic.elim _ _)
  by_contra ne
  have inj : Function.Injective (cohomologyMapBaseLinear k X S.f 1) := by
    apply inj_of_one _ one x
    rw [coe_cohomologyMapBaseLinear]
    exact ne
  obtain ⟨r, ret⟩ := can.retraction S.f inj
  exact nz ((Category.id_comp _).symm.trans
    (split ex pure (𝟙 _) S.f (Category.comp_id _) r ret))

end AdjointGeneration

end Surfaces.Eff
