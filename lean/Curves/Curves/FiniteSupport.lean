/-
Copyright (c) 2026 The Curves contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Curves contributors
-/
module

public import Curves.ClosedPoints
public import Mathlib.Topology.Sheaves.SheafCondition.UniqueGluing
public import TauCeti.AlgebraicGeometry.Cohomology.ClosedImmersion.Linear
public import TauCeti.AlgebraicGeometry.Cohomology.Flasque
public import TauCeti.AlgebraicGeometry.Cohomology.Spec
public import TauCeti.AlgebraicGeometry.Curves.Cohomology.Basic
public import TauCeti.AlgebraicGeometry.IdealSheaf.Over
public import TauCeti.AlgebraicGeometry.Modules.SchemeTheoreticSupport
public import TauCeti.RingTheory.Length

/-! # Euler characteristic of a coherent sheaf with finite support -/

@[expose] public section
noncomputable section

open AlgebraicGeometry CategoryTheory TopologicalSpace
open AlgebraicGeometry.Scheme.Modules
open TauCeti.AlgebraicGeometry.Scheme.Modules (Cohomology)

universe u

namespace Curves

variable {X : Scheme.{u}} (M : X.Modules)

/-- Arbitrary germs glue if the nonzero stalks lie at finitely many closed points. -/
theorem exists_section_of_finite_support
    (hf : {x : X | Nontrivial (M.presheaf.stalk x)}.Finite)
    (hc : ∀ x : X, Nontrivial (M.presheaf.stalk x) → IsClosed ({x} : Set X))
    (t : ∀ x : X, M.presheaf.stalk x) :
    ∃ s : Γ(M, ⊤), ∀ x : X, M.presheaf.germ ⊤ x trivial s = t x := by
  let F : TopCat.Sheaf AddCommGrpCat X.toTopCat := (SheafOfModules.toSheaf X.ringCatSheaf).obj M
  have hloc (x : X) : ∃ U : X.Opens, x ∈ U ∧ ∃ s : Γ(M, U),
      ∀ (y : X) (h : y ∈ U), M.presheaf.germ U y h s = t y := by
    let D := {y : X | Nontrivial (M.presheaf.stalk y)} \ {x}
    have hD : IsClosed D := by
      rw [← D.biUnion_of_singleton]
      exact (hf.sdiff (t := {x})).isClosed_biUnion fun y hy ↦ hc y hy.1
    let V : X.Opens := ⟨Dᶜ, hD.isOpen_compl⟩
    have hv : x ∈ V := fun h ↦ h.2 rfl
    obtain ⟨U, hU, hx, s, hs⟩ := M.presheaf.exists_le_germ_eq (t x) hv
    refine ⟨U, hx, s, fun y hy ↦ ?_⟩
    by_cases he : y = x
    · subst y
      exact hs
    have : Subsingleton (M.presheaf.stalk y) :=
      not_nontrivial_iff_subsingleton.mp fun hn ↦ hU hy ⟨hn, he⟩
    exact Subsingleton.elim _ _
  choose U hu s hs using hloc
  have hcov : (⊤ : X.Opens) ≤ iSup U := fun x _ ↦ Opens.mem_iSup.mpr ⟨x, hu x⟩
  have hcomp : TopCat.Presheaf.IsCompatible M.presheaf U s := by
    intro x y
    apply TopCat.Presheaf.section_ext F
    intro z hz
    exact ((M.presheaf.germ_res_apply (Opens.infLELeft _ _) z hz (s x)).trans
      (hs x z hz.1)).trans ((M.presheaf.germ_res_apply (Opens.infLERight _ _) z hz (s y)).trans
        (hs y z hz.2)).symm
  obtain ⟨m, hm, -⟩ := F.existsUnique_gluing' U ⊤ (fun _ ↦ homOfLE le_top) hcov s hcomp
  refine ⟨m, fun x ↦ ?_⟩
  refine (M.presheaf.germ_res_apply (homOfLE (le_top : U x ≤ ⊤)) x (hu x) m).symm.trans ?_
  exact (congrArg (M.presheaf.germ (U x) x (hu x)) (hm x)).trans (hs x x (hu x))

/-- Every section on an open subset extends by zero on the other support points. -/
theorem flasque_of_finite_support
    (hf : {x : X | Nontrivial (M.presheaf.stalk x)}.Finite)
    (hc : ∀ x : X, Nontrivial (M.presheaf.stalk x) → IsClosed ({x} : Set X)) :
    M.presheaf.IsFlasque := by
  classical
  constructor
  intro U V i
  apply (AddCommGrpCat.epi_iff_surjective _).mpr
  intro s
  obtain ⟨m, hm⟩ := exists_section_of_finite_support M hf hc
    (fun x ↦ if h : x ∈ V.unop then M.presheaf.germ V.unop x h s else 0)
  refine ⟨M.presheaf.map (homOfLE (le_top : U.unop ≤ ⊤)).op m, ?_⟩
  apply TopCat.Presheaf.section_ext ((SheafOfModules.toSheaf X.ringCatSheaf).obj M)
  intro x hx
  exact (M.presheaf.germ_res_apply' i x hx _).trans
    ((M.presheaf.germ_res_apply (homOfLE (le_top : U.unop ≤ ⊤)) x _ m).trans
      ((hm x).trans (dite_eq_left hx)))

section

variable (k : Type u) [Field k] [X.Over (Spec (.of k))]
  [LocallyOfFiniteType (X ↘ Spec (.of k))]
  [M.IsQuasicoherent] [M.IsFiniteType]
  (hf : {x : X | Nontrivial (M.presheaf.stalk x)}.Finite)

include hf k in
/-- A finite coherent support over a field consists of closed points. -/
theorem closed_of_finite_support (x : X) (hx : Nontrivial (M.presheaf.stalk x)) :
    IsClosed ({x} : Set X) := by
  have := LocallyOfFiniteType.jacobsonSpace (X ↘ Spec (.of k))
  have h := M.isClosed_setOf_nontrivial_stalk
    (fun U ↦ finite_sections_of_isAffineOpen M U U.property)
  have hc : IsClosed ({x : X | Nontrivial (M.presheaf.stalk x)} ∩ closedPoints X) := by
    rw [← Set.biUnion_of_singleton
      ({y : X | Nontrivial (M.presheaf.stalk y)} ∩ closedPoints X : Set X)]
    exact (hf.inter_of_left _).isClosed_biUnion fun _ hy ↦ hy.2
  have he := hc.closure_eq.symm.trans (closure_inter_closedPoints h)
  change x ∈ {y : X | Nontrivial (M.presheaf.stalk y)} at hx
  rw [← he] at hx
  exact hx.2

include hf in
/-- Global sections are finite dimensional even without properness of the ambient scheme.
The sheaf is pushed forward from the finite subscheme cut out by its annihilator. -/
theorem finite_globalSections_of_finite_support : Module.Finite k Γ(M, ⊤) := by
  have hm (U : X.affineOpens) : Module.Finite Γ(X, U) Γ(M, U) :=
    finite_sections_of_isAffineOpen M U U.property
  let I := M.annihilator hm
  let i := I.subschemeι
  let G := (pullback i).obj M
  have : IsLocallyArtinian (Spec (.of k)) := Scheme.isLocallyArtinianScheme_Spec.mpr inferInstance
  have : IsFinite (I.subscheme ↘ Spec (.of k)) := by
    rw [Scheme.IdealSheafData.over_eq_subschemeι_comp]
    exact M.isFinite_subschemeι_annihilator_comp hm _ hf
  have := isIso_unit_app_of_ker_ideal_le_annihilator i M fun U ↦ by
    rw [show i.ker = I from I.ker_subschemeι]
    exact (M.annihilator_ideal hm U).le
  let e : M ≅ (pushforward i).obj G := asIso ((pullbackPushforwardAdjunction i).unit.app M)
  have : Module.Finite k (Cohomology G 0) :=
    moduleFinite_cohomology_of_isFinite_over_spec k G 0
  have : Module.Finite k (Cohomology ((pushforward i).obj G) 0) :=
    (i.moduleFinite_cohomology_pushforward_iff k G 0).mpr this
  exact Module.Finite.equiv ((cohomologyBaseLinearEquivOfIso k e.symm 0).trans
    (cohomologyZeroBaseLinearEquiv k X M))

end

section

variable (k : Type u) [Field k] [X.Over (Spec (.of k))]

local instance stalkModule (x : X) : Module k (M.presheaf.stalk x) :=
  Module.compHom _ (algebraMap k (X.presheaf.stalk x))

/-- Restricting a section to its germs gives a linear equivalence with the product
over the nonzero stalks. -/
def globalSectionsEquivStalks
    (hf : {x : X | Nontrivial (M.presheaf.stalk x)}.Finite)
    (hc : ∀ x : X, Nontrivial (M.presheaf.stalk x) → IsClosed ({x} : Set X)) :
    Γ(M, ⊤) ≃ₗ[k] ((x : {x : X // Nontrivial (M.presheaf.stalk x)}) → M.presheaf.stalk x.val) := by
  classical
  let g : Γ(M, ⊤) →ₗ[k] ((x : {x : X // Nontrivial (M.presheaf.stalk x)}) →
      M.presheaf.stalk x.val) :=
    { toFun := fun s x ↦ M.presheaf.germ ⊤ x.val trivial s
      map_add' := fun _ _ ↦ funext fun _ ↦ map_add _ _ _
      map_smul' := fun c s ↦ by
        funext x
        rw [base_smul_globalSections]
        refine (M.germ_smul x.val ⊤ trivial (baseRingToGlobalSections k X c) s).trans ?_
        exact congrArg (fun a : X.presheaf.stalk x.val ↦
          a • M.presheaf.germ ⊤ x.val trivial s) (Scheme.baseRingToStalk_apply k X x.val c).symm }
  refine LinearEquiv.ofBijective g ⟨?_, ?_⟩
  · intro s t h
    apply TopCat.Presheaf.section_ext ((SheafOfModules.toSheaf X.ringCatSheaf).obj M)
    intro x _
    rcases subsingleton_or_nontrivial (M.presheaf.stalk x) with hs | hn
    · exact hs.elim _ _
    exact congrFun h ⟨x, hn⟩
  intro t
  obtain ⟨s, hs⟩ := exists_section_of_finite_support M hf hc
    (fun x ↦ if h : Nontrivial (M.presheaf.stalk x) then t ⟨x, h⟩ else 0)
  exact ⟨s, funext fun x ↦ (hs x.val).trans (dite_eq_left x.property)⟩

/-- Each local contribution uses the length over the stalk ring, weighted by residue degree. -/
theorem finrank_stalk (x : X) :
    Module.finrank k (M.presheaf.stalk x) = Module.finrank k (X.residueField x) *
      (Module.length (X.presheaf.stalk x) (M.presheaf.stalk x)).toNat := by
  have : IsScalarTower k (X.presheaf.stalk x) (M.presheaf.stalk x) :=
    IsScalarTower.of_compHom _ _ _
  rw [Nat.mul_comm]
  exact TauCeti.finrank_eq_length_mul_finrank_residueField k (X.presheaf.stalk x) _

variable [LocallyOfFiniteType (X ↘ Spec (.of k))] [M.IsQuasicoherent] [M.IsFiniteType]
  (hf : {x : X | Nontrivial (M.presheaf.stalk x)}.Finite)

include hf in
theorem finite_stalk_of_finite_support (x : X) : Module.Finite k (M.presheaf.stalk x) := by
  rcases subsingleton_or_nontrivial (M.presheaf.stalk x) with hs | hn
  · infer_instance
  have := finite_globalSections_of_finite_support M k hf
  have := Module.Finite.equiv
    (globalSectionsEquivStalks M k hf (closed_of_finite_support M k hf))
  let y : {x : X // Nontrivial (M.presheaf.stalk x)} := ⟨x, hn⟩
  exact Module.Finite.of_surjective
    (LinearMap.proj (R := k) (φ := fun z ↦ M.presheaf.stalk z.val) y)
    (LinearMap.proj_surjective y)

include hf k in
theorem length_stalk_ne_top (x : X) :
    Module.length (X.presheaf.stalk x) (M.presheaf.stalk x) ≠ ⊤ := by
  have := finite_stalk_of_finite_support M k hf x
  let R := X.presheaf.stalk x
  let T := M.presheaf.stalk x
  have : IsScalarTower k R T := IsScalarTower.of_compHom _ _ _
  have : IsArtinian R T := isArtinian_of_tower k inferInstance
  have : IsNoetherian R T := isNoetherian_of_tower k inferInstance
  exact Module.length_ne_top


include hf k in
theorem subsingleton_cohomology_succ_of_finite_support (n : ℕ) :
    Subsingleton (Cohomology M (n + 1)) := by
  have := flasque_of_finite_support M hf (closed_of_finite_support M k hf)
  infer_instance

include hf in
/-- Every positive truncation computes the same Euler characteristic. -/
theorem eulerCharBelow_succ_of_finite_support (n : ℕ) :
    eulerCharBelow k X M (n + 1) = Module.finrank k Γ(M, ⊤) := by
  induction n with
  | zero =>
    rw [eulerCharBelow_succ, eulerCharBelow_zero, pow_zero, one_mul, zero_add,
      finrank_cohomology_zero_eq_finrank_globalSections]
  | succ n ih =>
    have := subsingleton_cohomology_succ_of_finite_support M k hf n
    rw [eulerCharBelow_succ, ih, Module.finrank_zero_of_subsingleton (M := Cohomology M (n + 1)),
      Nat.cast_zero, mul_zero, add_zero]

include hf in
/-- The Euler characteristic of a coherent sheaf of finite support, computed from
its local lengths. This also holds on singular curves. -/
theorem eulerCharBelow_of_finite_support :
    eulerCharBelow k X M 2 =
      ∑ x ∈ hf.toFinset, (Module.finrank k (X.residueField x) : ℤ) *
        (Module.length (X.presheaf.stalk x) (M.presheaf.stalk x)).toNat := by
  have hc := closed_of_finite_support M k hf
  let := hf.fintype
  have (x : {x : X // Nontrivial (M.presheaf.stalk x)}) :
      Module.Finite k (M.presheaf.stalk x.val) := finite_stalk_of_finite_support M k hf x.val
  rw [eulerCharBelow_succ_of_finite_support M k hf 1,
    (globalSectionsEquivStalks M k hf hc).finrank_eq, Module.finrank_pi_fintype]
  simp only [finrank_stalk M k, Nat.cast_sum, Nat.cast_mul]
  symm
  apply Finset.sum_subtype hf.toFinset (p := fun x ↦ Nontrivial (M.presheaf.stalk x))
  exact fun _ ↦ hf.mem_toFinset
include hf in
/-- The same calculation indexed by all closed points, with zero terms off the support. -/
theorem eulerCharBelow_eq_finsum_length :
    eulerCharBelow k X M 2 =
      ∑ᶠ x : closedPoints X, (Module.finrank k (X.residueField x.val) : ℤ) *
        (Module.length (X.presheaf.stalk x.val) (M.presheaf.stalk x.val)).toNat := by
  let w (x : X) := (Module.finrank k (X.residueField x) : ℤ) *
    (Module.length (X.presheaf.stalk x) (M.presheaf.stalk x)).toNat
  rw [eulerCharBelow_of_finite_support M k hf, finsum_subtype_eq_finsum_cond (f := w)]
  symm
  apply finsum_mem_eq_sum_of_subset w
  · intro x hx
    rw [Finset.mem_coe, Set.Finite.mem_toFinset]
    by_contra h
    have : Subsingleton (M.presheaf.stalk x) := not_nontrivial_iff_subsingleton.mp h
    exact hx.2 (by simp [w, Module.length_eq_zero])
  intro x hx
  rw [Finset.mem_coe, Set.Finite.mem_toFinset] at hx
  exact closed_of_finite_support M k hf x hx

end

open CategoryTheory.Limits

/-- For an injection of coherent sheaves on a regular curve which is generically an
isomorphism, the difference of Euler characteristics is the weighted cokernel length. -/
theorem eulerCharBelow_sub_eq_cokernel_length (k : Type u) [Field k]
    [X.Over (Spec (.of k))] [X.IsCurveOver k]
    [∀ x : X, IsRegularLocalRing (X.presheaf.stalk x)]
    {E F : X.Modules} [E.IsQuasicoherent] [E.IsFiniteType] [F.IsQuasicoherent] [F.IsFiniteType]
    (φ : E ⟶ F) [Mono φ]
    (h : Subsingleton ((cokernel φ : X.Modules).presheaf.stalk (genericPoint X))) :
    eulerCharBelow k X F 2 - eulerCharBelow k X E 2 =
      ∑ᶠ x : closedPoints X, (Module.finrank k (X.residueField x.val) : ℤ) *
        (Module.length (X.presheaf.stalk x.val)
          ((cokernel φ : X.Modules).presheaf.stalk x.val)).toNat := by
  have := Scheme.IsCurveOver.isNoetherian k X
  have (x : TauCeti.AlgebraicGeometry.CodimensionOnePoint X) :
      IsDiscreteValuationRing (X.presheaf.stalk x.val) :=
    TauCeti.AlgebraicGeometry.CodimensionOnePoint.isDiscreteValuationRing_stalk x
  let Q : X.Modules := cokernel φ
  have hf := Q.finite_setOf_nontrivial_stalk_of_subsingleton_stalk_genericPoint
    (fun U ↦ finite_sections_of_isAffineOpen Q U U.property)
    (Scheme.IsCurveOver.topologicalKrullDim_eq_one k).le h
  have he : eulerCharBelow k X F 2 = eulerCharBelow k X E 2 + eulerCharBelow k X Q 2 :=
    eulerCharBelow_eq_add k (TauCeti.cokernelSequence_shortExact φ) 2
      (fun i _ _ ↦ finiteDimensional_cohomology_of_isCurveOver k E i)
      (fun i _ ↦ finiteDimensional_cohomology_of_isCurveOver k F i)
      (subsingleton_cohomology_of_two_le_of_isCurveOver k E 2 le_rfl)
  rw [he, add_sub_cancel_left]
  exact eulerCharBelow_eq_finsum_length Q k hf

end Curves
