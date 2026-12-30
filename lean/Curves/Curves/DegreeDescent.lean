/-
Copyright (c) 2026 The Curves contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Curves contributors
-/
module

public import TauCeti.FieldTheory.FunctionField.ConstantExtension.LinearDisjoint
public import TauCeti.FieldTheory.IntermediateField.LinearDisjoint
public import TauCeti.FieldTheory.Separable.Regular
public import TauCeti.FieldTheory.RatFunc.Transcendental

/-! # Geometric integrality by preservation of degree over the rational line -/

@[expose] public section

open TauCeti Module IntermediateField
open scoped TensorProduct

universe u

namespace Curves

variable {k E K F : Type u} [Field k] [Field E] [Field K] [Field F] [Algebra k E]
  [Algebra k K] [Algebra k F]

theorem common_field (E K : Type u) [Field E] [Field K] [Algebra k E] [Algebra k K]
    [Algebra.IsAlgebraic k K] :
    ∃ (L : Type u) (_ : Field L) (_ : Algebra k L) (_ : Algebra E L) (_ : Algebra K L)
      (_ : IsScalarTower k E L) (_ : IsScalarTower k K L), constantCompositum E K L = ⊤ := by
  let F := AlgebraicClosure E
  let i : K →ₐ[k] F := IsAlgClosed.lift
  let _ := i.toRingHom.toAlgebra
  let L := constantCompositum E K F
  let _ := constantCompositumAlgebra E K F
  have := isScalarTower_constantCompositum E K F
  have : IsScalarTower k K L := .of_algebraMap_eq fun x ↦ Subtype.ext (i.commutes x).symm
  exact ⟨L, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
    inferInstance, (constantCompositum_eq_top_iff E K F L).mpr rfl⟩

variable [Algebra E F] [Algebra K F] [IsScalarTower k E F] [IsScalarTower k K F]
  [Algebra (RatFunc k) E] [IsScalarTower k (RatFunc k) E]
  [Algebra (RatFunc K) F] [IsScalarTower K (RatFunc K) F]

theorem degree_domain [FiniteDimensional (RatFunc k) E] (hc : constantCompositum E K F = ⊤)
    (hx : algebraMap E F (algebraMap (RatFunc k) E RatFunc.X) =
      algebraMap (RatFunc K) F RatFunc.X)
    (hd : finrank (RatFunc K) F = finrank (RatFunc k) E) : IsDomain (E ⊗[k] K) := by
  have h := linearDisjoint_of_finrank_ratFunc_eq hc hx hd
  exact (productMap_injective_iff_linearDisjoint.mpr h).isDomain _

theorem degree_geometric [FiniteDimensional (RatFunc k) E] [IsAlgClosed K]
    (hc : constantCompositum E K F = ⊤)
    (hx : algebraMap E F (algebraMap (RatFunc k) E RatFunc.X) =
      algebraMap (RatFunc K) F RatFunc.X)
    (hd : finrank (RatFunc K) F = finrank (RatFunc k) E)
    (A : Type*) [CommRing A] [IsDomain A] [Algebra k A] : IsDomain (E ⊗[k] A) := by
  have := degree_domain hc hx hd
  exact isDomain_tensorProduct_of_isDomain_tensorProduct_isAlgClosed K A

omit [Algebra (RatFunc K) F] [IsScalarTower K (RatFunc K) F] in
theorem common_coordinate [Algebra.IsAlgebraic k K] :
    ∃ (_ : Algebra (RatFunc K) F) (_ : IsScalarTower K (RatFunc K) F),
      algebraMap E F (algebraMap (RatFunc k) E RatFunc.X) =
        algebraMap (RatFunc K) F RatFunc.X := by
  have ht := (transcendental_algebraMap_iff (algebraMap (RatFunc k) E).injective).mpr
    RatFunc.transcendental_X
  have ht' := ((transcendental_algebraMap_iff (algebraMap E F).injective).mpr ht).extendScalars K
  exact ⟨ratFuncAlgebraOfTranscendental ht', isScalarTower_ratFuncAlgebraOfTranscendental ht',
    (algebraMap_ratFuncAlgebraOfTranscendental_X ht').symm⟩

theorem common_constant (a : k) :
    algebraMap E F (algebraMap (RatFunc k) E (RatFunc.C a)) =
      algebraMap (RatFunc K) F (RatFunc.C (algebraMap k K a)) := by
  rw [← RatFunc.algebraMap_eq_C, ← RatFunc.algebraMap_eq_C,
    ← IsScalarTower.algebraMap_apply k (RatFunc k) E,
    ← IsScalarTower.algebraMap_apply k E F, ← IsScalarTower.algebraMap_apply K (RatFunc K) F,
    ← IsScalarTower.algebraMap_apply k K F]

end Curves
