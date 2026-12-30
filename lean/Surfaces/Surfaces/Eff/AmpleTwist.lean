/-
Copyright (c) 2026 The Surfaces contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Surfaces contributors
-/
module

public import Surfaces.Eff.ProductVanishing

/-! # An ample twist from affine nonvanishing loci over a projective base -/

public section

open CategoryTheory MonoidalCategory AlgebraicGeometry TauCeti.AlgebraicGeometry Surfaces.Red Filter
open Scheme.Modules TauCeti.AlgebraicGeometry.LineBundleClass

namespace Surfaces.Eff

universe u

open Ample LinearSystem Serre

variable {X Y : Scheme.{u}} [IsNoetherian X]

/-- Twisting a local section by high powers and multiplying by the
cutting section once more preserves its precise nonvanishing locus. -/
theorem eventually_twist_locus (F L : InvertibleSheaf X) (s : Γ(L.obj, ⊤))
    (t : Γ(F.obj, L.obj.nonvanishingLocus s)) :
    ∀ᶠ n : ℕ in atTop, let M := product (product F (power L n)) L
      letI := M.property
      ∃ z : Γ(M.obj, ⊤), M.obj.nonvanishingLocus z =
        F.obj.nonvanishingLocus t := by
  let U := L.obj.nonvanishingLocus s
  let j : U ⟶ ⊤ := homOfLE (L.obj.nonvanishingLocus_le s)
  filter_upwards [eventually_gt_atTop 0,
    eventually_exists_map_eq_tmulRight_tensorPowSection F.obj
      isCompact_univ isQuasiSeparated_univ s t] with n hn h
  obtain ⟨z, hz⟩ := h
  let B := product F (power L n)
  refine ⟨tmulRight B.obj s z, ?_⟩
  have := inv_pow L n
  have := B.property
  rw [tensor_locus B L, inf_comm, ← nonvanishingLocus_map j z]
  change (F.obj ⊗ (power L n).obj).nonvanishingLocus
    ((F.obj ⊗ TauCeti.tensorPow L.obj n).presheaf.map j.op z) = _
  rw [hz, tensor_locus F (power L n)]
  have ns : (power L n).obj.nonvanishingLocus
      (tensorPowSection (L.obj.presheaf.map j.op s) n) = U := by
    rw [← map_tensorPowSection, nonvanishingLocus_map, power_locus L s hn]
    exact inf_idem (a := U)
  rw [ns, inf_eq_left.mpr (F.obj.nonvanishingLocus_le t)]

theorem ample_from_local_sections (f : X ⟶ Y) (amp : HasAmpleLine Y)
    (F : InvertibleSheaf X)
    (localSections : ∀ (U : Y.Opens), IsAffineOpen U → ∀ x ∈ f ⁻¹ᵁ U,
      ∃ t : Γ(F.obj, f ⁻¹ᵁ U), x ∈ F.obj.nonvanishingLocus t ∧
        IsAffineOpen (F.obj.nonvanishingLocus t)) : HasAmpleLine X := by
  classical
  obtain ⟨A, hA⟩ := amp
  obtain ⟨P, ι, _, s, cov, aff⟩ := Ample.common hA
  let L := (InvertibleSheaf.pullback f).obj P
  have data (x : X) : ∃ (l : Γ(L.obj, ⊤)) (t : Γ(F.obj, L.obj.nonvanishingLocus l)),
      x ∈ F.obj.nonvanishingLocus t ∧ IsAffineOpen (F.obj.nonvanishingLocus t) := by
    obtain ⟨i, hi⟩ := TopologicalSpace.Opens.mem_iSup.mp
      (show f x ∈ ⨆ i, P.obj.nonvanishingLocus (s i) by rw [cov]; trivial)
    obtain ⟨l, el⟩ := pull_section f P (s i) (aff i)
    refine ⟨l, ?_⟩
    rw [show L.obj.nonvanishingLocus l = _ from el]
    exact localSections _ (aff i) x hi
  choose l t mem af using data
  obtain ⟨S, cover⟩ := isCompact_univ.elim_finite_subcover
    (fun x ↦ (F.obj.nonvanishingLocus (t x) : Set X))
    (fun x ↦ (F.obj.nonvanishingLocus (t x)).isOpen)
    (fun x _ ↦ Set.mem_iUnion.mpr ⟨x, mem x⟩)
  obtain ⟨n, hn⟩ := ((eventually_all_finset S).mpr
    (fun x _ ↦ eventually_twist_locus F L (l x) (t x))).exists
  let M := product (product F (power L n)) L
  refine ⟨mk M, inferInstance, fun y ↦ ?_⟩
  obtain ⟨x, hx⟩ := Set.mem_iUnion.mp (cover (Set.mem_univ y))
  obtain ⟨xs, hy⟩ := Set.mem_iUnion.mp hx
  obtain ⟨z, hz⟩ := hn x xs
  exact ⟨1, one_pos, M, (pow_one _).symm, z, hz.symm ▸ hy, hz.symm ▸ af x⟩

end Surfaces.Eff
