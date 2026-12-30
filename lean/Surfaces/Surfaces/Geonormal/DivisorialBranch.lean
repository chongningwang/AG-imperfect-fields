/-
Copyright (c) 2026 The Surfaces contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Surfaces contributors
-/
module

public import Surfaces.Geonormal.BranchJacobian
import all Surfaces.Geonormal.BranchJacobian
public import TauCeti.AlgebraicGeometry.Scheme.FunctionField
import Mathlib.FieldTheory.FinTrdeg
import TauCeti.FieldTheory.FunctionField.Differential.Kaehler
import TauCeti.FieldTheory.FunctionField.Basic
import Mathlib.RingTheory.Localization.Integer

/-! # Length bounds for branches dominated by a divisorial valuation -/

public section
open Module KaehlerDifferential IntermediateField
open scoped nonZeroDivisors

namespace Surfaces.Geonormal.Taylor

universe u
variable (K F : Type u) [Field K] [Field F] [Algebra K F]
  {B : Type u} [CommRing B] [Algebra B F]

/-- A family generating a surface function field by fractions contains two
elements whose differentials are part of a basis. -/
theorem surface_derivations [Algebra.EssFiniteType K F] (dim : Algebra.trdeg K F = 2)
    (S : Set B) (frac : ∀ z : F, ∃ a ∈ S, ∃ b ∈ S, algebraMap B F a / algebraMap B F b = z) :
    ∃ (a : B) (_ : a ∈ S) (b : B) (_ : b ∈ S) (δ ε : Derivation K F F),
      δ (algebraMap B F a) = 1 ∧ δ (algebraMap B F b) = 0 ∧
      ε (algebraMap B F a) = 0 ∧ ε (algebraMap B F b) = 1 := by
  classical
  have : Algebra.Transcendental K F := Algebra.transcendental_iff_not_isAlgebraic.mpr fun alg ↦ by
    have h := trdeg_eq_zero_iff.mpr alg
    rw [dim] at h
    norm_num at h
  have two : 2 ≤ finrank F Ω[F⁄K] := by
    apply TauCeti.two_le_finrank_kaehlerDifferential_iff.mpr
    intro x hx sep
    have h : Algebra.trdeg K F = 1 := hx.isFunctionField_adjoin.trdeg_eq_one_of_isAlgebraic
    rw [dim] at h
    norm_num at h
  let s := (fun a : B ↦ D K F (algebraMap B F a)) '' S
  have sp : ⊤ ≤ Submodule.span F s := by
    rw [← span_range_derivation K F]
    apply Submodule.span_le.mpr
    rintro _ ⟨z, rfl⟩
    obtain ⟨a, ha, b, hb, rfl⟩ := frac z
    rw [Derivation.leibniz_div]
    exact Submodule.smul_mem _ _ (Submodule.sub_mem _
      (Submodule.smul_mem _ _ (Submodule.subset_span ⟨a, ha, rfl⟩))
      (Submodule.smul_mem _ _ (Submodule.subset_span ⟨b, hb, rfl⟩)))
  let e := Basis.ofSpan sp
  have indices {ι : Type u} (c : Basis ι F Ω[F⁄K]) : ∃ i j : ι, i ≠ j := by
    let := FiniteDimensional.fintypeBasisIndex c
    rw [finrank_eq_card_basis c] at two
    have : Nontrivial ι := Fintype.one_lt_card_iff_nontrivial.mp two
    exact exists_pair_ne _
  obtain ⟨i, j, ne⟩ := indices e
  obtain ⟨a, ha, ea⟩ := Basis.ofSpan_subset sp (Set.mem_range_self i)
  obtain ⟨b, hb, eb⟩ := Basis.ofSpan_subset sp (Set.mem_range_self j)
  refine ⟨a, ha, b, hb, (e.coord i).compDer (D K F), (e.coord j).compDer (D K F), ?_⟩
  change e.coord i (D K F _) = 1 ∧ e.coord i (D K F _) = 0 ∧
    e.coord j (D K F _) = 0 ∧ e.coord j (D K F _) = 1
  simp only [ea, eb, e, Basis.coord_apply, Basis.repr_self]
  simp [ne, Ne.symm ne]

variable [IsDomain B] [Algebra K B] [IsScalarTower K B F] [Algebra.EssFiniteType K B]
  [IsFractionRing B F]

/-- A single denominator clears a field derivation on all elements of an
essentially finite type model, since its module of differentials is finite. -/
theorem clear_field_derivation (δ : Derivation K F F) :
    ∃ (d : F) (_ : d ≠ 0) (D' : Derivation ℤ B B),
      ∀ x, algebraMap B F (D' x) = d * δ (algebraMap B F x) := by
  let L := (δ.compAlgebraMap B).liftKaehlerDifferential
  obtain ⟨s, hs⟩ := (Module.Finite.fg_top (R := B) (M := Ω[B⁄K]))
  obtain ⟨c, hc⟩ := IsLocalization.exist_integer_multiples B⁰ s L
  let M := (c : B) • L
  have int (x : Ω[B⁄K]) : IsLocalization.IsInteger B (M x) := by
    have hx : x ∈ Submodule.span B (s : Set Ω[B⁄K]) := by rw [hs]; trivial
    induction hx using Submodule.span_induction with
    | mem y hy => exact hc y hy
    | zero => rw [map_zero]; exact IsLocalization.isInteger_zero
    | add a b _ _ ha hb => rw [map_add]; exact IsLocalization.isInteger_add ha hb
    | smul r a _ ha => rw [map_smul]; exact IsLocalization.isInteger_smul ha
  have lift (x : Ω[B⁄K]) : ∃ y : B, algebraMap B F y = M x := int x
  choose g hg using lift
  have inj := IsFractionRing.injective B F
  let G : Ω[B⁄K] →ₗ[B] B :=
    { toFun := g
      map_add' := fun a b ↦ inj (by rw [hg, map_add, map_add, hg, hg])
      map_smul' := fun r a ↦ inj (by
        change algebraMap B F (g (r • a)) = algebraMap B F (r * g a)
        rw [hg, map_smul, map_mul, hg, Algebra.smul_def]) }
  refine ⟨algebraMap B F c, ?_, (G.compDer (D K B)).restrictScalars ℤ, fun x ↦ ?_⟩
  · exact map_ne_zero_of_mem_nonZeroDivisors _ inj c.prop
  change algebraMap B F (g (D K B x)) = _
  rw [hg]
  change (c : B) • (δ.compAlgebraMap B).liftKaehlerDifferential (D K B x) = _
  rw [Derivation.liftKaehlerDifferential_comp_D, Algebra.smul_def]
  rfl

variable [Algebra.EssFiniteType K F]

/-- Any subset generating the common function field by fractions contains
a pair detected by derivations preserving the local model. -/
theorem exists_nonzero_jacobian (dim : Algebra.trdeg K F = 2) (S : Set B)
    (frac : ∀ z : F, ∃ a ∈ S, ∃ b ∈ S, algebraMap B F a / algebraMap B F b = z) :
    ∃ (a : B) (_ : a ∈ S) (b : B) (_ : b ∈ S) (δ ε : Derivation ℤ B B),
      jacobianPair δ ε a b ≠ 0 := by
  obtain ⟨a, ha, b, hb, δ, ε, da, db, ea, eb⟩ := surface_derivations K F dim S frac
  obtain ⟨c, hc, δ', hδ⟩ := clear_field_derivation K F (B := B) δ
  obtain ⟨d, hd, ε', hε⟩ := clear_field_derivation K F (B := B) ε
  refine ⟨a, ha, b, hb, δ', ε', fun eq ↦ ?_⟩
  have h := congrArg (algebraMap B F) eq
  simp only [jacobianPair, map_sub, map_mul, hδ, hε, da, db, ea, eb,
    mul_zero, mul_one, sub_zero, map_zero] at h
  exact mul_ne_zero hc hd h

variable [IsAlgClosed K] {p : ℕ} [CharP K p]

/-- A fixed essentially finite type local model of the surface function field
bounds the length of compatible branches from a fixed birational image. -/
theorem local_model_branch_bound [IsLocalRing B] (hp : 0 < p) (dim : Algebra.trdeg K F = 2)
    (S : Set B)
    (frac : ∀ z : F, ∃ a ∈ S, ∃ b ∈ S, algebraMap B F a / algebraMap B F b = z) :
    ∃ N : ℕ, ∀ (g : ℕ → PointGerm.{u}) (A : ℕ → Set B) (n : ℕ), A 0 = S →
      (∀ i < n, BranchStepOver K B (g (i + 1)) (g i) (A i) (A (i + 1))) → n < N := by
  have := charP_of_injective_ringHom (algebraMap K B).injective p
  have : IsNoetherianRing B := Algebra.EssFiniteType.isNoetherianRing K B
  obtain ⟨a, ha, b, hb, δ, ε, ne⟩ := exists_nonzero_jacobian K F dim S frac
  obtain ⟨N, bound⟩ := branch_length_bound δ ε K hp ne
  exact ⟨N, fun g A n eq ↦ bound g A n (eq.symm ▸ ha) (eq.symm ▸ hb)⟩

/-- A divisorial valuation, presented by its essentially finite type DVR, cannot
dominate an infinite branch with a birational initial stalk. -/
theorem no_divisorial_branch [IsDiscreteValuationRing B] (hp : 0 < p)
    (dim : Algebra.trdeg K F = 2) {R : Type u} [CommRing R] [Algebra R B] [Algebra R F]
    [IsScalarTower R B F] [IsFractionRing R F]
    (g : ℕ → PointGerm.{u}) (A : ℕ → Set B) (start : A 0 = Set.range (algebraMap R B))
    (steps : ∀ i, BranchStepOver K B (g (i + 1)) (g i) (A i) (A (i + 1))) : False := by
  have frac : ∀ z : F, ∃ a ∈ A 0, ∃ b ∈ A 0, algebraMap B F a / algebraMap B F b = z := by
    rw [start]
    intro z
    obtain ⟨a, b, _, eq⟩ := IsFractionRing.div_surjective R z
    exact ⟨_, ⟨a, rfl⟩, _, ⟨b, rfl⟩, by simpa only [IsScalarTower.algebraMap_apply R B F] using eq⟩
  obtain ⟨N, bound⟩ := local_model_branch_bound K F hp dim (A 0) frac
  exact (lt_irrefl N) (bound g A N rfl fun i _ ↦ steps i)

open AlgebraicGeometry TauCeti.AlgebraicGeometry

/-- For a surface, the field dimension and the birationality of the starting
stalk follow from the scheme hypotheses. The DVR must lie in the same function
field and be essentially of finite type over the ground field. -/
theorem no_divisorial_branch_of_surface {X : Scheme.{u}} [IsIntegral X]
    [X.Over (Spec (.of K))] [LocallyOfFiniteType (X ↘ Spec (.of K))]
    [IsDiscreteValuationRing B] [Algebra B X.functionField] [IsFractionRing B X.functionField]
    [IsScalarTower K B X.functionField] (hp : 0 < p) (dim : topologicalKrullDim X = 2)
    (x : X) [Algebra (X.presheaf.stalk x) B] [IsScalarTower (X.presheaf.stalk x) B X.functionField]
    (g : ℕ → PointGerm.{u}) (A : ℕ → Set B)
    (start : A 0 = Set.range (algebraMap (X.presheaf.stalk x) B))
    (steps : ∀ i, BranchStepOver K B (g (i + 1)) (g i) (A i) (A (i + 1))) : False := by
  have td : Algebra.trdeg K X.functionField = 2 := by
    rw [topologicalKrullDim_eq_toNat_trdeg_functionField K] at dim
    rw [← Cardinal.cast_toNat_of_lt_aleph0 (trdeg_lt_aleph0 K X.functionField)]
    exact_mod_cast dim
  exact no_divisorial_branch K X.functionField hp td g A start steps

end Surfaces.Geonormal.Taylor
