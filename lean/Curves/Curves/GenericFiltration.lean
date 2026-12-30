/-
Copyright (c) 2026 The Curves contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Curves contributors
-/
module

public import Curves.ReducedExtension
public import TauCeti.AlgebraicGeometry.Scheme.StalkSpecializes
public import Mathlib.RingTheory.Noetherian.Nilpotent

/-! # Contracted powers of the generic maximal ideal -/

@[expose] public section
noncomputable section

open AlgebraicGeometry IsLocalRing
open TauCeti.AlgebraicGeometry.Scheme

universe u

namespace Curves.GenericFiltration

variable (T : Scheme.{u}) [IrreducibleSpace T]

abbrev genericRing := T.presheaf.stalk (genericPoint T)

theorem prime_eq (P : Ideal (genericRing T)) [P.IsPrime] :
    P = maximalIdeal (genericRing T) := by
  obtain ⟨y, _, h, rfl⟩ := exists_specializes_and_comap_stalkSpecializes_maximalIdeal_eq P
  have hy := h.antisymm (genericPoint_specializes y)
  have := hy.eq
  subst y
  rw [TopCat.Presheaf.stalkSpecializes_refl]
  rfl

theorem radical_eq : nilradical (genericRing T) = maximalIdeal (genericRing T) := by
  rw [nilradical_eq_sInf]
  refine le_antisymm (sInf_le (show (maximalIdeal (genericRing T)).IsPrime from inferInstance))
    (le_sInf fun P (h : P.IsPrime) ↦ ?_)
  exact (prime_eq T P).ge

def depth := nilpotencyClass (maximalIdeal (genericRing T))

theorem depth_spec [IsLocallyNoetherian T] :
    maximalIdeal (genericRing T) ^ depth T = ⊥ := by
  have h := IsNoetherianRing.isNilpotent_nilradical (genericRing T)
  rw [radical_eq] at h
  exact pow_nilpotencyClass h

variable (x : T)

abbrev toGeneric := (T.presheaf.stalkSpecializes (genericPoint_specializes x)).hom

def contracted (j : ℕ) : Ideal (T.presheaf.stalk x) :=
  (maximalIdeal (genericRing T) ^ j).comap (toGeneric T x)

theorem contracted_zero : contracted T x 0 = ⊤ := by
  simp [contracted]

theorem contracted_last [IsLocallyNoetherian T] :
    contracted T x (depth T) = RingHom.ker (toGeneric T x) := by
  rw [contracted, depth_spec]
  rfl

end Curves.GenericFiltration
