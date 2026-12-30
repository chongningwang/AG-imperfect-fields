/-
Copyright (c) 2026 The Surfaces contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Surfaces contributors
-/
module

public import Surfaces.Geonormal.ContractedSurface
public import Surfaces.Red.Frobenius.Cartier
import Surfaces.Red.Models.Projective.ContractCurve

/-! # Cartier doubles on a contraction of a negative curve -/

public section
noncomputable section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry Surfaces.Red
open TauCeti.AlgebraicGeometry.SchemeWeilDivisor

namespace Surfaces.Geonormal.BadContraction

universe u
variable {k : Type u} [Field k] {X : Scheme.{u}} [X.Over (Spec (.of k))]
  {h : RegularSurface k X} (c : BadContraction h)

/-- The local index bound of Lemma 2.4(4), only for primes through the image point. -/
def LocalDoubles : Prop :=
  ∀ t : CodimensionOnePoint c.W, (t : c.W) ⤳ c.π (c.i : X) →
    ∃ g : Additive c.W.functionFieldˣ, ∀ y : CodimensionOnePoint c.W,
      (y : c.W) ⤳ c.π (c.i : X) → orderAt y g = (Finsupp.single t (2 : ℤ)) y

theorem prime_double (idx : c.LocalDoubles) (t : CodimensionOnePoint c.W) :
    IsLocallyPrincipal (Finsupp.single t (2 : ℤ) : SchemeWeilDivisor c.W) := by
  apply Frobenius.of_germs
  intro z
  by_cases sp : (t : c.W) ⤳ z
  · by_cases ez : z = c.π (c.i : X)
    · subst z
      exact idx t sp
    have := h.integral
    have := c.modification
    have onto := surjective_of_isDominant_of_isClosed_range c.π c.π.isClosedMap.isClosed_range
    obtain ⟨x, rfl⟩ := c.π.surjective z
    obtain ⟨U, mem, j⟩ := c.away
    have hx : x ∈ U := mem x fun inside ↦ ez
      (((LinearSystem.prime_mem c.i x).mp inside).map c.π.continuous |>.mem_closed c.contracted rfl)
    let u : U.toScheme := ⟨x, hx⟩
    let e := (asIso (U.ι.stalkMap u)).commRingCatIsoToRingEquiv.trans
      (asIso ((U.ι ≫ c.π).stalkMap u)).commRingCatIsoToRingEquiv.symm
    have := h.factorial (U.ι u)
    exact Frobenius.local_orders (p := 2) t sp e.toRingHom e.injective (by decide)
      (fun b ↦ e.surjective (b ^ 2))
  refine ⟨0, fun y hy ↦ ?_⟩
  have ne : y ≠ t := by rintro rfl; exact sp hy
  rw [map_zero, Finsupp.single_eq_of_ne ne]

/-- Gluing the local equations and extending additively gives Lemma 2.4(4). -/
theorem twice (idx : c.LocalDoubles) (D : SchemeWeilDivisor c.W) :
    ∃ Q : Scheme.CartierDivisor c.W, Q.toWeilDivisor = (2 : ℤ) • D := by
  apply ExistsUnique.exists
  apply Frobenius.glue
  apply mem_locallyPrincipalSubgroup.mp
  induction D using Finsupp.induction_linear with
  | zero => simp
  | add D E ih jh => rw [smul_add]; exact add_mem ih jh
  | single t n =>
    rw [Finsupp.smul_single, smul_eq_mul, mul_comm, ← smul_eq_mul, ← Finsupp.smul_single]
    exact (locallyPrincipalSubgroup c.W).zsmul_mem
      (mem_locallyPrincipalSubgroup.mpr (c.prime_double idx t)) n

end Surfaces.Geonormal.BadContraction
