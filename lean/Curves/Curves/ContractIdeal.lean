/-
Copyright (c) 2026 The Curves contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Curves contributors
-/
module

public import Curves.GenericInjection
public import TauCeti.AlgebraicGeometry.Scheme.GenericPoint.Basic
public import TauCeti.AlgebraicGeometry.IdealSheaf.Stalk

/-! # Contraction of an ideal at the generic point -/

@[expose] public section
noncomputable section

open CategoryTheory AlgebraicGeometry IsLocalRing

universe u

namespace Curves.GenericFiltration

variable (T : Scheme.{u}) [IrreducibleSpace T] (J : Ideal (genericRing T))

def sections (U : T.Opens) : Ideal Γ(T, U) :=
  ⨅ h : genericPoint T ∈ U, J.comap (T.presheaf.germ U _ h).hom

theorem sections_eq {U : T.Opens} (h : genericPoint T ∈ U) :
    sections T J U = J.comap (T.presheaf.germ U _ h).hom := by
  simp [sections, h]

theorem sections_basic (U : T.affineOpens) (f : Γ(T, U)) :
    (sections T J U.val).map (T.presheaf.map (homOfLE (T.basicOpen_le f)).op).hom =
      sections T J (T.basicOpen f) := by
  by_cases h : genericPoint T ∈ T.basicOpen f
  · have := U.property.isLocalization_basicOpen f
    rw [sections_eq T J h, sections_eq T J (T.basicOpen_le f h),
      ← T.presheaf.germ_res (homOfLE (T.basicOpen_le f)) _ h,
      CommRingCat.hom_comp, ← Ideal.comap_comap]
    exact IsLocalization.map_under (Submonoid.powers f) _ _
  · have := TauCeti.AlgebraicGeometry.Scheme.subsingleton_of_genericPoint_notMem h
    exact Subsingleton.elim _ _

def contract : T.IdealSheafData where
  ideal U := sections T J U.val
  map_ideal_basicOpen := sections_basic T J

theorem stalk_contract (x : T) :
    (contract T J).stalkIdeal x = J.comap (toGeneric T x) := by
  obtain ⟨U, hu, hx, -⟩ := exists_isAffineOpen_mem_and_subset (TopologicalSpace.Opens.mem_top x)
  rw [Scheme.IdealSheafData.stalkIdeal_eq_map _ ⟨U, hu⟩ x hx]
  change (sections T J U).map _ = _
  let _ := T.presheaf.algebra_section_stalk (⟨x, hx⟩ : U)
  have := hu.isLocalization_stalk ⟨x, hx⟩
  rw [sections_eq T J ((genericPoint_specializes x).mem_open U.isOpen hx),
    ← T.presheaf.germ_stalkSpecializes hx (genericPoint_specializes x),
    CommRingCat.hom_comp, ← Ideal.comap_comap, ← T.presheaf.stalk_open_algebraMap (⟨x, hx⟩ : U)]
  exact IsLocalization.map_under (hu.primeIdealOf ⟨x, hx⟩).asIdeal.primeCompl _ _

end Curves.GenericFiltration
