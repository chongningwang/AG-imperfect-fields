/-
Copyright (c) 2026 The Surfaces contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Surfaces contributors
-/
module

public import Surfaces.Eff.ChartSpecialization

/-! # Coordinates on the exceptional plane of a regular threefold -/

public section

open IsLocalRing MvPolynomial TauCeti.IsRegularLocalRing

namespace Surfaces.Eff

namespace DoublePoint

open QuadraticTransform

variable {R : Type*} [CommRing R]

open TauCeti.Localization in
theorem chart_ratios [IsLocalRing R] {x y z : R}
    (gen : Ideal.span {x, y, z} = maximalIdeal R) :
    let i := algebraMap R (Chart x)
    ∃ u v : Chart x, i x * u = i y ∧ i x * v = i z ∧ Algebra.adjoin R {u, v} = ⊤ := by
  intro i
  have hy : y ∈ maximalIdeal R := gen ▸ Ideal.subset_span (by simp)
  have hz : z ∈ maximalIdeal R := gen ▸ Ideal.subset_span (by simp)
  let u : Chart x := ⟨divBy y x, Ideal.divBy_mem_affineBlowup hy⟩
  let v : Chart x := ⟨divBy z x, Ideal.divBy_mem_affineBlowup hz⟩
  refine ⟨u, v, ?_, ?_, ?_⟩
  · ext; simp [i, u]
  · ext; simp [i, v]
  apply Subalgebra.map_injective (f := (Chart x).val) Subtype.val_injective
  rw [AlgHom.map_adjoin, Set.image_pair, Algebra.map_top, Subalgebra.range_val]
  change Algebra.adjoin R {(divBy y x : Localization.Away x), divBy z x} =
    (maximalIdeal R).affineBlowup x (Localization.Away x)
  rw [Ideal.affineBlowup_eq_adjoin_of_span_eq gen, Set.image_insert_eq,
    Set.image_pair, divBy_self]
  exact le_antisymm (Algebra.adjoin_mono (Set.subset_insert _ _))
    (Algebra.adjoin_le_iff.mpr (Set.insert_subset (one_mem _) Algebra.subset_adjoin))

abbrev Plane (R : Type*) [CommRing R] [IsLocalRing R] :=
  MvPolynomial (Fin 2) (ResidueField R)

private theorem plane_of_projection [IsLocalRing R] {B : Type*} [CommRing B] [Algebra R B]
    (u v : B) (gen : Algebra.adjoin R {u, v} = ⊤)
    (p : B →+* Plane R) (pc : ∀ a, p (algebraMap R B a) = C (residue R a))
    (pu : p u = X 0) (pv : p v = X 1)
    (J : Ideal B) (eq : J = (maximalIdeal R).map (algebraMap R B)) :
    ∃ e : (B ⧸ J) ≃+* Plane R, ∀ b, e (Ideal.Quotient.mk J b) = p b := by
  let q := Ideal.Quotient.mk J
  let c : ResidueField R →+* B ⧸ J := Ideal.Quotient.lift (maximalIdeal R) (q.comp (algebraMap R B))
    (fun a ha ↦ Ideal.Quotient.eq_zero_iff_mem.mpr (eq.symm ▸ Ideal.mem_map_of_mem _ ha))
  let g : Plane R →+* B ⧸ J := eval₂Hom c ![q u, q v]
  have le : J ≤ RingHom.ker p := by
    rw [eq, Ideal.map_le_iff_le_comap]
    intro a ha
    rw [Ideal.mem_comap, RingHom.mem_ker, pc, (residue_eq_zero_iff a).mpr ha, map_zero]
  let l := Ideal.Quotient.lift J p (fun _ h ↦ le h)
  have inv : l.comp g = RingHom.id _ := by
    apply MvPolynomial.ringHom_ext
    · intro a
      obtain ⟨b, rfl⟩ := residue_surjective a
      rw [RingHom.comp_apply, show g = _ from rfl, eval₂Hom_C]
      exact pc b
    · intro j
      rw [RingHom.comp_apply, show g = _ from rfl, eval₂Hom_X']
      fin_cases j
      · exact pu
      · exact pv
  have sur : Function.Surjective g := by
    intro a
    obtain ⟨b, rfl⟩ := Ideal.Quotient.mk_surjective a
    have hb : b ∈ Algebra.adjoin R {u, v} := gen.symm ▸ Algebra.mem_top
    change q b ∈ g.range
    induction hb using Algebra.adjoin_induction with
    | mem z hz =>
      rcases hz with rfl | hz
      · exact ⟨X 0, eval₂Hom_X' ..⟩
      · obtain rfl := Set.mem_singleton_iff.mp hz
        exact ⟨X 1, eval₂Hom_X' ..⟩
    | algebraMap a => exact ⟨C (residue R a), eval₂Hom_C ..⟩
    | add _ _ _ _ h k => rw [map_add]; exact add_mem h k
    | mul _ _ _ _ h k => rw [map_mul]; exact mul_mem h k
  have left : Function.LeftInverse l g := fun a ↦ DFunLike.congr_fun inv a
  have right := left.rightInverse_of_surjective sur
  exact ⟨RingEquiv.ofBijective l ⟨right.injective, left.surjective⟩, fun _ ↦ rfl⟩

variable [IsRegularLocalRing R] {x y z : R}

private theorem list_gen (gen : Ideal.span {x, y, z} = maximalIdeal R) :
    Ideal.ofList [x, y, z] = maximalIdeal R := by
  rw [← gen, Ideal.ofList]
  congr 1
  ext
  simp

private theorem list_len (x y z : R) (dim : ringKrullDim R = 3) :
    [x, y, z].length ≤ (maximalIdeal R).spanFinrank := by
  rw [← IsRegularLocalRing.spanFinrank_maximalIdeal (R := R)] at dim
  have three : (maximalIdeal R).spanFinrank = 3 := by exact_mod_cast dim
  simp [three]

/-- Evaluate the homogeneous initial form at (1,U,V). -/
noncomputable def dehomogenize (dim : ringKrullDim R = 3)
    (gen : Ideal.span {x, y, z} = maximalIdeal R) :
    (maximalIdeal R).AssociatedGraded →+* Plane R :=
  (eval₂Hom C (![1, X 0, X 1] : Fin 3 → Plane R)).comp
    (associatedGradedEquiv (list_gen gen) (list_len x y z dim)).symm.toRingEquiv.toRingHom

open Ideal.AssociatedGraded in
/-- In the x-chart the closed fibre is the affine plane. For every numerator
of order at least n the reduction after division by x^n is its degree-n
form evaluated at (1,U,V). -/
theorem exceptional_plane (dim : ringKrullDim R = 3)
    (gen : Ideal.span {x, y, z} = maximalIdeal R) (nz : x ≠ 0) :
    let i := algebraMap R (Chart x)
    let J := Ideal.span {i x}
    ∃ e : (Chart x ⧸ J) ≃+* Plane R,
      (∀ a, e (Ideal.Quotient.mk J (i a)) = C (residue R a)) ∧
      (∀ u, i x * u = i y → e (Ideal.Quotient.mk J u) = X 0) ∧
      (∀ v, i x * v = i z → e (Ideal.Quotient.mk J v) = X 1) ∧
      ∀ (n : ℕ) (f : ↥(maximalIdeal R ^ n)) (t : Chart x),
        i f = i x ^ n * t →
        e (Ideal.Quotient.mk J t) = dehomogenize dim gen (mk (maximalIdeal R) n f) := by
  intro i J
  have hx : x ∈ maximalIdeal R := gen ▸ Ideal.subset_span (by simp)
  let d := dehomogenize dim gen
  have coord (j : Fin 3) :
      d (mk (maximalIdeal R) 1 ⟨[x,y,z][j.val], by
        rw [pow_one, ← list_gen gen]; exact Ideal.subset_span (List.getElem_mem _)⟩) =
        (![1, X 0, X 1] : Fin 3 → Plane R) j := by
    unfold d dehomogenize
    rw [RingHom.comp_apply]
    change eval₂Hom _ _ ((associatedGradedEquiv _ _).symm _) = _
    rw [associatedGradedEquiv_symm_mk_one (list_gen gen) (list_len x y z dim) j, eval₂Hom_X']
  obtain ⟨p, hp⟩ := specialize_chart hx nz d (coord 0)
  have pc (a : R) : p (i a) = C (residue R a) := by
    rw [hp 0 ⟨a, (maximalIdeal R).mem_pow_zero a⟩ _ (by simp [i]), mk_zero]
    let E := associatedGradedEquiv (list_gen gen) (list_len x y z dim)
    have eq : algebraMap R (maximalIdeal R).AssociatedGraded a = E (C (residue R a)) :=
      (associatedGradedEquiv_C (list_gen gen) (list_len x y z dim) (residue R a)).symm
    rw [eq]
    change eval₂Hom _ _ (E.symm (E _)) = _
    rw [AlgEquiv.symm_apply_apply, eval₂Hom_C]
  have pu (u : Chart x) (hu : i x * u = i y) : p u = X 0 := by
    exact (hp 1 _ u (by rw [pow_one]; exact hu)).trans (coord 1)
  have pv (v : Chart x) (hv : i x * v = i z) : p v = X 1 := by
    exact (hp 1 _ v (by rw [pow_one]; exact hv)).trans (coord 2)
  obtain ⟨u, v, hu, hv, mono⟩ := chart_ratios gen
  obtain ⟨e, he⟩ := plane_of_projection u v mono p pc (pu u hu) (pv v hv) J
    (Ideal.map_algebraMap_affineBlowup (S := Localization.Away x) hx).symm
  exact ⟨e, fun a ↦ (he _).trans (pc a), fun t h ↦ (he _).trans (pu t h),
    fun t h ↦ (he _).trans (pv t h), fun n f t h ↦ (he _).trans (hp n f t h.symm)⟩

end DoublePoint
end Surfaces.Eff
