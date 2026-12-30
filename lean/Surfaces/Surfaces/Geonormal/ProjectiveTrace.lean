/-
Copyright (c) 2026 The Surfaces contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Surfaces contributors
-/
module

public import Surfaces.Eff.CanonicalChange
public import Surfaces.Eff.ProductVanishing
import all Surfaces.Eff.CanonicalChange
import all Surfaces.Eff.TraceExtension
import Surfaces.Red.Duality.Representing

/-! # Extending the canonical trace of a projective integral surface

The contracted surface may be singular. A finite map to projective space
supplies the three affine opens and the finiteness used in Eff's trace proof.
-/

public section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry Surfaces.Red
open Scheme.Modules TauCeti.AlgebraicGeometry.LineBundleClass

open Surfaces.Eff

namespace Surfaces.Geonormal

universe u

open Surfaces.Eff.TraceExtension

variable {k K : Type u} [Field k] [Field K] [Algebra k K]
  {X Y : Scheme.{u}} [X.Over (Spec (.of k))] [Y.Over (Spec (.of K))]
  {g : Y ⟶ X} (sq : IsPullback g (Y ↘ Spec (.of K)) (X ↘ Spec (.of k))
    (Spec.algebraMap k K))

variable [IsProper (X ↘ Spec (.of k))]

include k in
private theorem vanish [IsIntegral X] (amp : HasAmpleLine X)
    (dim : topologicalKrullDim X = 2) (g : Y ⟶ X) [IsAffineHom g]
    [Scheme.IsSeparated Y] (M : Y.Modules) [M.IsQuasicoherent] :
    Subsingleton (Cohomology M 3) := by
  obtain ⟨_, _, f, _, hf⟩ := amp.finite_map (k := k)
  obtain ⟨_, ⟨U, hu, rfl⟩, hx, -⟩ := X.isBasis_affineOpens.exists_subset_of_mem_open
    (Set.mem_univ (genericPoint X)) isOpen_univ
  have : Nonempty U := ⟨⟨_, hx⟩⟩
  obtain ⟨V, W, hv, hw, cov⟩ := RegularSurface.two_more_of_finite dim f U
  refine subsingleton_cohomology_of_isAffineOpen_of_card_le M
    (s := (Finset.univ : Finset (Fin 3))) Finset.univ_nonempty
    ![g ⁻¹ᵁ U, g ⁻¹ᵁ V, g ⁻¹ᵁ W] ?_ ?_ 3 (by simp)
  · intro i _
    fin_cases i
    · exact hu.preimage g
    · exact hv.preimage g
    · exact hw.preimage g
  · rw [show (Finset.univ : Finset (Fin 3)) = {0, 1, 2} from rfl,
      Finset.sup_insert, Finset.sup_insert, Finset.sup_singleton]
    change g ⁻¹ᵁ U ⊔ (g ⁻¹ᵁ V ⊔ g ⁻¹ᵁ W) = ⊤
    rw [← sup_assoc, ← Scheme.Hom.preimage_sup, ← Scheme.Hom.preimage_sup, cov,
      Scheme.Hom.preimage_top]

private theorem projective_perfect [CompactSpace X] [QuasiSeparatedSpace X]
    {ω : InvertibleSheaf X}
    (tr : Cohomology ω.obj 2 →ₗ[k] k) (amp : HasAmpleLine X)
    (ht : ∀ M : X.Modules, M.IsFinitePresentation →
      Function.Bijective (fun f : M ⟶ ω.obj ↦ tr.comp (cohomologyMapBaseLinear k X f 2)))
    (L : InvertibleSheaf X) :
    Function.Bijective (fun f : (Scheme.Modules.pullback g).obj L.obj ⟶
      (Scheme.Modules.pullback g).obj ω.obj ↦
      (extend sq tr).comp (cohomologyMapBaseLinear K Y f 2)) := by
  let M := ω.tensorProduct L.dual
  have eq : mk L * mk M = mk ω := by
    rw [mk_tensorProduct, ← inv_mk, mul_comm (mk ω), mul_inv_cancel_left]
  have := amp.finite (k := k) L.obj 2
  have := amp.finite (k := k) M.obj 0
  let P := InvertibleSheaf.pullback g
  have : FiniteDimensional K (Cohomology (P.obj L).obj 2) :=
    finiteDimensional_cohomology_pullback_of_isPullback sq L.obj 2
  have : FiniteDimensional K (Cohomology (P.obj M).obj 0) :=
    finiteDimensional_cohomology_pullback_of_isPullback sq M.obj 0
  refine perfect_of_lift (P.obj L) (P.obj M) (P.obj ω) (extend sq tr)
    (cohomologyBaseChangeLinearEquiv sq L.obj 2) ?_ ?_ ?_
  · simp only [P, ← pullback_mk, ← pullback_mul, eq]
  · exact (finrank_cohomology_pullback_eq_of_isPullback sq L.obj 2).trans
      ((Trace.ranks_of_trace L M (n := 2) ⟨tr, ht⟩ eq).trans
        (finrank_cohomology_pullback_eq_of_isPullback sq M.obj 0).symm)
  · intro φ
    obtain ⟨f, rfl⟩ := (ht L.obj inferInstance).2 φ
    exact ⟨(Scheme.Modules.pullback g).map f, extend_natural sq tr L f⟩

include sq in
/-- Eff's trace base change for a possibly singular projective integral surface. -/
theorem projective_canonical [IsIntegral X] (dim : topologicalKrullDim X = 2)
    (proj : HasAmpleLine X) {ω : InvertibleSheaf X} (can : IsCanonical k X ω) :
    IsCanonical K Y ((InvertibleSheaf.pullback g).obj ω) := by
  have : IsProper (Y ↘ Spec (.of K)) := MorphismProperty.of_isPullback sq inferInstance
  have : IsAffineHom g := MorphismProperty.of_isPullback sq.flip inferInstance
  have := Scheme.IsSeparated.of_isSeparated (Y ↘ Spec (.of K))
  have := isNoetherian_of_finiteType (Y ↘ Spec (.of K))
  have := isNoetherian_of_finiteType (X ↘ Spec (.of k))
  obtain ⟨tr, ht⟩ := can
  have ⟨_, amp⟩ := proj
  obtain ⟨L, ι, fin, s, cov, aff⟩ := Ample.common amp
  let P := (InvertibleSheaf.pullback g).obj L
  refine of_powers (extend sq tr) P ?_ (fun n ↦ ?_) ?_
  · intro y
    obtain ⟨i, hi⟩ := TopologicalSpace.Opens.mem_iSup.mp (cov.ge (show g y ∈ ⊤ from trivial))
    have loc : ∃ t : Γ(P.obj, ⊤), P.obj.nonvanishingLocus t =
        g ⁻¹ᵁ L.obj.nonvanishingLocus (s i) :=
      ⟨g.pullbackSections L.obj ⊤ (s i), Ample.locus g L.obj (s i) (aff i)⟩
    obtain ⟨t, ht⟩ := loc
    exact ⟨t, ht.symm ▸ (show y ∈ g ⁻¹ᵁ L.obj.nonvanishingLocus (s i) from hi),
      ht.symm ▸ (aff i).preimage g⟩
  · have eq : mk (Ample.power P n).dual =
        mk ((InvertibleSheaf.pullback g).obj (Ample.power L n).dual) := by
      rw [← pullback_mk, ← inv_mk, ← inv_mk, Ample.power_mk, Ample.power_mk,
        pullback_inv, pullback_pow, pullback_mk]
    obtain ⟨e⟩ := mk_eq_mk_iff.mp eq
    exact perfect_iso _ e (projective_perfect sq tr proj ht (Ample.power L n).dual)
  · intro M N _ _ q _
    have : (ShortComplex.kernelSequence q).X₁.IsQuasicoherent := isQuasicoherent_kernel q
    have : Epi (ShortComplex.kernelSequence q).g := ‹Epi q›
    exact cohomologyMap_surjective (S := ShortComplex.kernelSequence q)
      (.mk' (ShortComplex.kernelSequence_exact q) inferInstance inferInstance) 2 3 rfl
      (vanish (k := k) proj dim g _)

omit [Algebra k K] in
/-- Allow any field map, including a composition with Frobenius. -/
theorem trivial_canonical_change [IsIntegral X] {a : Spec (.of K) ⟶ Spec (.of k)}
    (pb : IsPullback g (Y ↘ Spec (.of K)) (X ↘ Spec (.of k)) a)
    (dim : topologicalKrullDim X = 2) (proj : HasAmpleLine X)
    {ω : InvertibleSheaf X} (can : IsCanonical k X ω) (triv : mk ω = 1) :
    IsCanonical K Y (InvertibleSheaf.trivial Y) := by
  obtain ⟨φ, rfl⟩ := Spec.map_surjective a
  let _ := φ.hom.toAlgebra
  have dual := projective_canonical (k := k) (K := K) (g := g) pb dim proj can
  have eq : mk (InvertibleSheaf.trivial Y) = mk ((InvertibleSheaf.pullback g).obj ω) := by
    rw [mk_trivial, ← pullback_mk, triv, pullback_one]
  obtain ⟨e⟩ := mk_eq_mk_iff.mp eq
  exact TraceDuality.iso (i := 2) dual e

end Surfaces.Geonormal
