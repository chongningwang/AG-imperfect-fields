/-
Copyright (c) 2026 The Ramification contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Ramification contributors
-/
module

public import Ramification.NormalizationLoss
public import Ramification.Diagonal
public import Curves.UniformizerBasis
public import Curves.CuspSpan

/-! # Diagonal basis for a cusp inside a complete rational branch -/

@[expose] public section
noncomputable section

open Module IsLocalRing PowerSeries

namespace Ramification.DVR

theorem diagonal_span {R M : Type*} [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
    [AddCommGroup M] [Module R M] {q : ℕ} (b : Basis (Fin q) R M) (a : Fin q → ℕ)
    {π : R} (hπ : Irreducible π) {V : Submodule R M}
    (he : Submodule.span R (Set.range fun i ↦ π ^ a i • b i) = V) :
    Nonempty (Diagonal V a) := by
  subst V
  have hl : LinearIndependent R (fun i ↦ π ^ a i • b i) :=
    b.linearIndependent.smul_of_isRightRegular (w := fun i ↦ π ^ a i)
      (fun i _ _ h ↦ mul_right_cancel₀ (pow_ne_zero _ hπ.ne_zero) h)
  exact ⟨⟨b, Basis.span hl, fun i ↦ π ^ a i, fun i ↦ by rw [Basis.span_apply],
    fun i ↦ hπ.addVal_pow _⟩⟩

end Ramification.DVR

namespace Ramification.Cusp

open Curves.Cusp Normalization

variable (k : Type*) [Field k] {B : Type*} [CommRing B] [IsDomain B]
  [IsDiscreteValuationRing B] [Algebra k B] [Algebra k⟦X⟧ B] [IsScalarTower k k⟦X⟧ B]
  [FiniteDimensional k (ResidueField B)]
  {u : B} {p q : ℕ} (hu : Irreducible u) (ht : algebraMap k⟦X⟧ B X = u ^ q)
  (hr : finrank k (ResidueField B) = 1) (hpq : p ∣ q) (hq : 0 < q)

include hu ht hr hq

theorem ambient : ∃ b : Basis (Fin q) k⟦X⟧ B, ∀ i, b i = u ^ i.val := by
  have := parameter_finite k hu ht hq
  obtain ⟨hf, hd⟩ := parameter_rank k hu ht hq
  rw [hr, mul_one] at hd
  exact Curves.DVRBasis.powers_of_rank_one k _ _ hu (map_parameter_ideal k hu ht) hr hd

include hpq

theorem diagonal :
    Nonempty (DVR.Diagonal (ring k⟦X⟧ u p q).toSubmodule (fun i : Fin q ↦ i.val % p)) := by
  obtain ⟨b, hb⟩ := ambient k hu ht hr hq
  apply DVR.diagonal_span b _ irreducible_X
  simp only [hb]
  exact Curves.Cusp.diagonal_span ht hpq hq

theorem colength :
    length k⟦X⟧ (B ⧸ (ring k⟦X⟧ u p q).toSubmodule) = ↑(∑ i : Fin q, i.val % p) :=
  (diagonal k hu ht hr hpq hq).some.length

theorem finite :
    Module.Finite k (B ⧸ (ring k⟦X⟧ u p q).toSubmodule) := by
  have : Module.Finite k (ResidueField k⟦X⟧) :=
    Module.finite_of_finrank_pos (by rw [residue_degree_one]; exact one_pos)
  have hn : length k (B ⧸ (ring k⟦X⟧ u p q).toSubmodule) ≠ ⊤ := by
    rw [IsLocalRing.length_restrictScalars k k⟦X⟧, colength k hu ht hr hpq hq,
      ← length_eq_of_surjective (R := ResidueField k) residue_surjective, length_eq_finrank,
      ← Nat.cast_mul]
    exact ENat.natCast_ne_top _
  have := (isFiniteLength_iff_isNoetherian_isArtinian.mp (length_ne_top_iff.mp hn)).1
  infer_instance

end Ramification.Cusp
