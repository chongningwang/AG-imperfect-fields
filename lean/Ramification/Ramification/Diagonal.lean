/-
Copyright (c) 2026 The Curves contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Curves contributors
-/
module

public import Ramification.Composition
public import Ramification.Torsion
public import Mathlib.Data.Fin.Tuple.Sort
public import Mathlib.LinearAlgebra.Dual.Lemmas

/-! # Full-rank Smith presentations and ordered comparison -/

@[expose] public section
noncomputable section

open Module IsDiscreteValuationRing

namespace Ramification.DVR

variable {R M N : Type*} [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
  [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N] {n : ℕ}

/-- A full-rank inclusion with specified Smith orders. Both bases have the same index set. -/
structure Diagonal (E : Submodule R M) (a : Fin n → ℕ) where
  ambient : Basis (Fin n) R M
  inside : Basis (Fin n) R E
  coeff : Fin n → R
  diag : ∀ i, (inside i : M) = coeff i • ambient i
  val : ∀ i, addVal R (coeff i) = a i

namespace Diagonal

variable {E F : Submodule R M} {a b : Fin n → ℕ} (s : Diagonal E a)

def smith : Basis.SmithNormalForm E (Fin n) n where
  bM := s.ambient
  bN := s.inside
  f := Function.Embedding.refl _
  a := s.coeff
  snf := s.diag

@[simp] theorem exponent_smith : exponent s.smith = a := by
  ext i
  change (addVal R (s.coeff i)).toNat = _
  rw [s.val, ENat.toNat_natCast]

include s in
/-- Use the same Smith orders when the inclusion is presented as a linear map. -/
theorem inclusion_smith :
    ∃ u : Basis.SmithNormalForm (LinearMap.range E.subtype) (Fin n) n, exponent u = a := by
  rw [Submodule.range_subtype]
  exact ⟨s.smith, s.exponent_smith⟩

theorem exists_sorted [Free R M] [Module.Finite R M] (E : Submodule R M)
    (h : finrank R E = finrank R M) :
    ∃ a : Fin (finrank R M) → ℕ, Monotone a ∧ Nonempty (Diagonal E a) := by
  let e := Module.finBasis R M
  let c := Submodule.smithNormalFormCoeffs e h
  let v := fun i ↦ (addVal R (c i)).toNat
  let σ := Tuple.sort v
  refine ⟨v ∘ σ, Tuple.monotone_sort v, ⟨⟨
    (Submodule.smithNormalFormTopBasis e h).reindex σ.symm,
    (Submodule.smithNormalFormBotBasis e h).reindex σ.symm, c ∘ σ, ?_, ?_⟩⟩⟩
  · intro i
    rw [Basis.reindex_apply, Basis.reindex_apply, Equiv.symm_symm]
    exact Submodule.smithNormalFormBotBasis_def e h _
  · intro i
    exact (ENat.natCast_toNat (mt addVal_eq_top_iff.mp
      (Submodule.smithNormalFormCoeffs_ne_zero e h (σ i)))).symm

/-- Construct a presentation from an injective parametrization of the submodule. -/
def ofMap (f : N →ₗ[R] M) (hf : Function.Injective f) (he : LinearMap.range f = E)
    (p : Basis (Fin n) R N) (q : Basis (Fin n) R M) (c : Fin n → R)
    (hd : ∀ i, f (p i) = c i • q i) (hv : ∀ i, addVal R (c i) = a i) : Diagonal E a where
  ambient := q
  inside := p.map ((LinearEquiv.ofInjective f hf).trans (LinearEquiv.ofEq _ _ he))
  coeff := c
  diag i := by rw [Basis.map_apply]; exact hd i
  val := hv

include s in
theorem smul_le_iff (z : R) : (∀ x : M, z • x ∈ E) ↔ ∀ i, (a i : ℕ∞) ≤ addVal R z := by
  constructor
  · intro h i
    rw [← s.val, addVal_le_iff_dvd]
    let y : E := ⟨_, h (s.ambient i)⟩
    refine ⟨s.inside.repr y i, ?_⟩
    have he := LinearMap.congr_fun (s.smith.coord_apply_embedding_eq_smul_coord (i := i)) y
    change s.ambient.repr (z • s.ambient i) i = s.coeff i * s.inside.repr y i at he
    simpa using he
  · intro h x
    rw [← s.ambient.sum_repr x, Finset.smul_sum]
    apply Submodule.sum_mem
    intro i _
    obtain ⟨w, hw⟩ := addVal_le_iff_dvd.mp ((s.val i).trans_le (h i))
    rw [smul_comm, hw, mul_comm, mul_smul, ← s.diag]
    exact E.smul_mem _ (E.smul_mem _ (s.inside i).property)

include s in
theorem length : Module.length R (M ⧸ E) = ↑(∑ i, a i) := by
  have ht : Submodule.torsion R (M ⧸ E) = ⊤ := by
    obtain ⟨π, hπ⟩ := exists_irreducible R
    let m := Finset.univ.sup a
    apply top_unique
    intro x _
    obtain ⟨y, rfl⟩ := Submodule.Quotient.mk_surjective E x
    refine (Submodule.mem_torsion_iff _).mpr
      ⟨⟨π ^ m, mem_nonZeroDivisors_of_ne_zero (pow_ne_zero m hπ.ne_zero)⟩, ?_⟩
    change π ^ m • E.mkQ y = 0
    rw [← map_smul, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
    apply (s.smul_le_iff _).mpr _ y
    intro i
    rw [hπ.addVal_pow]
    exact_mod_cast (Finset.le_sup (f := a) (Finset.mem_univ i))
  have h := length_torsion s.smith
  rw [ht, Module.length_top, exponent_smith] at h
  exact h

include s in
theorem compare (u : Diagonal F b) (ha : Monotone a) (hb : Monotone b)
    (h : E ≤ F) (i : Fin n) : b i ≤ a i := by
  have : Module.Free R M := Free.of_basis s.ambient
  have : Module.Finite R M := Module.Finite.of_basis s.ambient
  have count (k : ℕ) := below_comp F.subtype LinearMap.id (Submodule.inclusion h) k
  have card {D : Submodule R M} {v : Fin n → ℕ} (d : Diagonal D v) (k : ℕ) :
      below D.subtype k = (Finset.univ.filter fun j ↦ v j < k).card := by
    obtain ⟨t, ht⟩ := d.inclusion_smith
    rw [below_eq_count D.subtype t, ht]
  have hc : below E.subtype (a i + 1) ≤ below F.subtype (a i + 1) := count _
  rw [card s, card u] at hc
  exact Nat.le_of_lt_succ ((Tuple.lt_card_lt_iff_apply_lt_of_monotone hb).mp
    (lt_of_lt_of_le ((Tuple.lt_card_lt_iff_apply_lt_of_monotone ha).mpr (Nat.lt_succ_self _)) hc))

end Diagonal
end Ramification.DVR
