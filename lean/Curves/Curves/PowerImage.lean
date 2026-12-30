/-
Copyright (c) 2026 The Curves contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Curves contributors
-/
module

public import Curves.StalkRoots
public import Curves.SquareResidue
public import Curves.TwistDefect

/-! # A universal property of the stalk image in a normalized twist -/

@[expose] public section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry

universe u

namespace Curves

variable {k B F E : Type*} [Field k] [CommRing B] [Field F] [Field E] [Algebra k B]
  [Algebra B F] [Algebra F E]

def PowerImage (F E : Type*) [Field F] [Field E] [Algebra B F] [Algebra F E]
    (q : ℕ) (A : Subalgebra k B) : Prop :=
  ∀ C : Subalgebra k B, A ≤ C ↔
    ∀ b : B, ∀ ξ : E, algebraMap F E (algebraMap B F b) = ξ ^ q → b ∈ C

variable {A : Subalgebra k B} {q : ℕ} (h : PowerImage F E q A)

include h

theorem PowerImage.mem {b : B} {ξ : E}
    (he : algebraMap F E (algebraMap B F b) = ξ ^ q) : b ∈ A :=
  (h A).mp le_rfl b ξ he

theorem PowerImage.pow_mem (b : B) : b ^ q ∈ A :=
  h.mem (ξ := algebraMap F E (algebraMap B F b)) (by rw [map_pow, map_pow])

omit h

open PowerSpan Modification ConstantExtension
attribute [local instance] ConstantExtension.over

variable (K : Type u) [Field K] {X Z : Scheme.{u}}
  [X.Over (Spec (.of K))] [X.IsCurveOver K] [IsRegular X]
  [Z.Over (Spec (.of K))] [Z.IsCurveOver K]
  (p e : ℕ) [Fact p.Prime] [CharP K p]
  [Algebra K K] (hK : HasPowers (p ^ e) (algebraMap K K))
  [(base K K X).IsCurveOver K]
  (π : X ⟶ Z) [π.IsOver (Spec (.of K))] [IsDominant π] [Surjective π]
  (ν : Z ⟶ base K K X) [ν.IsOver (Spec (.of K))] [IsModification ν]
  (hx : (p : Γ(X, ⊤)) = 0)
  (ha : π ≫ ν ≫ projection K K X = X.iterateFrobenius p hx e)

include hK ha in
theorem twist_power_image (w : Z) :
    let _ := π.functionFieldMap.hom.toAlgebra
    PowerImage Z.functionField X.functionField (p ^ e) (stalkAlg K ν w).range := by
  intro _ C
  constructor
  · intro hl b ξ he
    apply hl
    apply regular_power_mem K p e π ν _ hx ha w b ξ
    rw [Scheme.Hom.functionFieldAlgHom_apply]
    exact he
  obtain ⟨x, rfl⟩ := π.surjective w
  intro hc b hb
  let j := stalkAlg K π x
  have hj : Function.Injective j := π.stalkMap_injective_of_isDominant x
  have hl : powers K (p ^ e) (X.presheaf.stalk x) ≤ C.toSubmodule.map j.toLinearMap := by
    apply Submodule.span_le.mpr
    rintro _ ⟨c, rfl⟩
    obtain ⟨a, ha'⟩ := stalk_power_mem K p e π ν _ hx ha x c
    refine ⟨stalkAlg K ν (π x) a, hc _ (algebraMap _ X.functionField c) ?_, ha'⟩
    rw [← map_pow]
    exact (π.functionFieldMap_algebraMap_stalk x _).trans (congrArg
      (algebraMap _ X.functionField) ha')
  have hm : j b ∈ powers K (p ^ e) (X.presheaf.stalk x) := by
    rw [← (twist_range K p e hK π ν hx ha x).1]
    obtain ⟨a, rfl⟩ := hb
    exact ⟨a, rfl⟩
  obtain ⟨d, hd, he⟩ := hl hm
  exact hj he ▸ hd

open IsLocalRing IntermediateField

include h in
theorem PowerImage.constant_square [IsDomain B] [IsDiscreteValuationRing B]
    [IsFractionRing B F] [CharP B 2] [CharP E 2] (hq : q = 2)
    (hd : Module.finrank k (ResidueField B) = 1) {c : B}
    (hc : c ∈ constantMod k (maximalIdeal B ^ 2))
    (hn : ∀ d : ResidueField B, d ^ 2 + residue B c ≠ 0) {y : E}
    (hy : y ^ 2 = algebraMap F E (algebraMap B F c)) (hg : adjoin F {y} = ⊤) :
    A ≤ constantMod k (maximalIdeal B ^ 2) := by
  subst q
  apply (h _).mpr
  intro b ξ he
  obtain ⟨r, s, hξ⟩ := quadratic_span (c := algebraMap B F c) (d := 0)
    (by rw [map_zero, zero_mul, add_zero, hy]) hg ξ
  rw [hξ, add_pow_char, mul_pow, hy, ← map_pow, ← map_pow, ← map_mul, ← map_add] at he
  obtain ⟨u, v, rfl⟩ := integral_coefficients hn ((algebraMap F E).injective he)
  exact Subalgebra.add_mem _ (square_constant hd u)
    (Subalgebra.mul_mem _ (square_constant hd v) hc)

end Curves
