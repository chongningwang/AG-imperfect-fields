/-
Copyright (c) 2026 The Surfaces contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Surfaces contributors
-/
module

public import Surfaces.Geonormal.NormalizedTransport
public import Surfaces.Geonormal.GenusOneCases
public import Surfaces.Eff.PlaneVanishing
public import Surfaces.Eff.BlowupCohomology
public import Surfaces.Eff.Powers
import all Surfaces.Red.Statements

/-! # First cohomology in Proposition 3.3(4) -/

public section
noncomputable section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry Surfaces.Red Surfaces.Eff
open TauCeti.AlgebraicGeometry.LineBundleClass
open Scheme.Modules CanonicalExistence
open scoped MonoidalCategory

namespace Surfaces.Geonormal

universe u
variable {k F : Type u} [Field k] [Field F] {X S : Scheme.{u}}

theorem plane_h1 (F : Type u) [Field F] :
    Subsingleton (Cohomology (unit (plane F)) 1) := by
  have hz := (Pi.basisFun F Index.{u}).subsingleton_cohomology_twistingSheaf_of_lt_card
    0 (q := 1) one_pos (by simp [Index])
  let e := (cohomologyFunctor (plane F) 1).mapIso (Proj.unitIsoTwistingSheafZero (grading F))
  exact ⟨fun _ _ ↦ (ConcreteCategory.bijective_of_isIso e.hom).injective (hz.elim _ _)⟩

/-- A common resolution of a normal surface and the plane, obtained by
blowing up points on the plane. -/
def PlaneDomination (F : Type u) [Field F] (S : Scheme.{u}) : Prop :=
  IsIntegral S ∧ IsNormalScheme S ∧
    ∃ (T : Scheme.{u}) (_ : IsIntegral T) (q : T ⟶ S) (r : T ⟶ plane F),
      IsModification q ∧ BlowupTower r

theorem PlaneDomination.h1 (dom : PlaneDomination F S) :
    Subsingleton (Cohomology (unit S) 1) := by
  obtain ⟨_, _, T, _, q, r, _, tower⟩ := dom
  have := plane_proper F
  have := isNoetherian_of_finiteType (plane F ↘ Spec (.of F))
  exact dominated_h1 q (tower.h1_of_base (plane_h1 F))

theorem PlaneDomination.descend [S.Over (Spec (.of k))] [IsProper (S ↘ Spec (.of k))]
    [Algebra k F] (dom : PlaneDomination F (Extend k F S)) :
    Module.finrank k (Cohomology (𝟙_ S.Modules) 1) = 0 := by
  have : CompactSpace S := compactSpace_of_universallyClosed (S ↘ Spec (.of k))
  have : QuasiSeparatedSpace S := quasiSeparatedSpace_of_quasiSeparated (S ↘ Spec (.of k))
  let _ := Extend.over k F S
  rw [← finrank_cohomology_pullback_eq_of_isPullback (K := F) (Y := Extend k F S)
      (Extend.square k F S),
    finrank_cohomology_congr F (pullbackObjUnitIso (Extend.fst k F S))]
  have := dom.h1
  exact Module.finrank_zero_of_subsingleton

variable [X.Over (Spec (.of k))] {ω : InvertibleSheaf X} {p : ℕ}

/-- A finite normalization of the base change to the full field of p^e-th roots. -/
structure RootModel (k : Type u) [Field k] (X : Scheme.{u}) [X.Over (Spec (.of k))]
    (p : ℕ) where
  e : ℕ
  pos : 0 < e
  F : Type u
  [field : Field F]
  [alg : Algebra k F]
  roots : Set.range (algebraMap k F) = Set.range (fun x : F ↦ x ^ (p ^ e))
  S : Scheme.{u}
  [integral : IsIntegral S]
  [normal : IsNormalScheme S]
  ν : S ⟶ Extend k F X
  [finite : IsFinite ν]
  [modification : IsModification ν]

attribute [instance] RootModel.field RootModel.alg RootModel.integral RootModel.normal
  RootModel.finite RootModel.modification

abbrev RootModel.over (M : RootModel k X p) : M.S.Over (Spec (.of M.F)) :=
  ⟨M.ν ≫ Extend.base k M.F X⟩

def RootModel.Rational (M : RootModel k X p) : Prop :=
  let _ := M.over
  PlaneDomination (AlgebraicClosure M.F) (Extend M.F (AlgebraicClosure M.F) M.S)

theorem RootModel.h1 (M : RootModel k X p) (h : RegularSurface k X) (rat : M.Rational) :
    let _ := M.over
    Module.finrank M.F (Cohomology (𝟙_ M.S.Modules) 1) = 0 := by
  let _ := M.over
  have : IsProper (Extend.base k M.F X) := Extend.proper M.F h
  have : IsProper (M.S ↘ Spec (.of M.F)) := inferInstanceAs (IsProper (M.ν ≫ Extend.base k M.F X))
  exact PlaneDomination.descend rat

/-- The consequences of the generic αₚ-torsor construction in Lemma 2.2
used in Proposition 3.3. The line is pulled back along the composite to X. -/
def GenericCover (k : Type u) [Field k] (X : Scheme.{u}) [X.Over (Spec (.of k))]
    (ω : InvertibleSheaf X) : Prop :=
  ∃ (V : Scheme.{u}) (_ : V.Over (Spec (.of (RatFunc k)))) (π : V ⟶ Extend k (RatFunc k) X),
    π ≫ Extend.base k (RatFunc k) X = V ↘ Spec (.of (RatFunc k)) ∧
    RegularSurface (RatFunc k) V ∧ ¬ GeometricallyReduced (V ↘ Spec (.of (RatFunc k))) ∧
    IsCanonical (RatFunc k) V ((InvertibleSheaf.pullback (π ≫ Extend.fst k (RatFunc k) X)).obj ω)

variable [CharP k p]

theorem GenericCover.impossible (cover : GenericCover k X ω) (hp : 7 ≤ p)
    (triv : mk ω = 1) : False := by
  obtain ⟨V, over, π, -, reg, bad, can⟩ := cover
  have : CharP (RatFunc k) p := charP_of_injective_ringHom (algebraMap k (RatFunc k)).injective p
  apply bad
  apply reg.integral_iff_reduced.mp
  refine regularCase hp reg _ can (NumTrivial.nef_neg ?_)
  rw [← pullback_mk, triv, pullback_one]
  exact numTrivial_one

/-- The geometric inputs from 3.3(2–3) and Lemma 2.2. -/
structure VanishingInputs (h : RegularSurface k X) (ω : InvertibleSheaf X) (p : ℕ) : Prop where
  rational : Nonnormal h ω → ∃ M : RootModel k X p, M.Rational
  torsor : GeometricallyIntegral (X ↘ Spec (.of k)) → IsCanonical k X ω →
    Module.finrank k (Cohomology (𝟙_ X.Modules) 1) ≠ 0 → ∀ M : RootModel k X p,
      let _ := M.over
      Module.finrank M.F (Cohomology (𝟙_ M.S.Modules) 1) = 0 → GenericCover k X ω

variable {h : RegularSurface k X}

/-- Proposition 3.3(4) under the root model and generic torsor inputs. -/
theorem Nonnormal.vanishing (nn : Nonnormal h ω) (hp : 7 ≤ p)
    (I : VanishingInputs h ω p) :
    Module.finrank k (Cohomology (𝟙_ X.Modules) 1) = 0 := by
  by_contra nz
  obtain ⟨M, rat⟩ := I.rational nn
  have cover := I.torsor nn.integral nn.canonical nz M (M.h1 h rat)
  exact cover.impossible hp (nn.picard _ nn.numerical)

open RegularSurface

/-- Proposition 3.3(5) follows from the canonical class and first cohomology. -/
theorem Nonnormal.euler (nn : Nonnormal h ω)
    (van : Module.finrank k (Cohomology (𝟙_ X.Modules) 1) = 0) :
    chi k (1 : LineBundleClass X) = 2 := by
  have := h.integral
  have := h.proper
  let U := InvertibleSheaf.trivial X
  have u : LineBundleClass.mk U = 1 := rfl
  have one : Module.finrank k (Cohomology U.obj 0) = 1 :=
    finrank_cohomology_zero_trivial_eq_one_of_surjective k h.constants.2
  have middle : Module.finrank k (Cohomology U.obj 1) = 0 :=
    (finrank_cohomology_congr k (InvertibleSheaf.trivialObjIsoUnit X) 1).trans van
  have top := h.serreRanks nn.canonical U U (by rw [u, mul_one, nn.picard _ nn.numerical])
    2 le_rfl
  rw [← u, chi, eulerCharBelow_mk, Scheme.Modules.eulerCharBelow_succ,
    Scheme.Modules.eulerCharBelow_two, top, middle, one]
  norm_num [one]


/-- The Riemann–Roch formula used for the even lattice in Proposition 3.3(6). -/
theorem Nonnormal.square (nn : Nonnormal h ω)
    (van : Module.finrank k (Cohomology (𝟙_ X.Modules) 1) = 0)
    (D : SchemeWeilDivisor X) :
    h.pairing D D = 2 * chi k (h.line D) - 4 := by
  have dual : SerreRanks k (h.line 0) := by
    rw [h.line_zero, ← nn.picard _ nn.numerical]
    exact h.serreRanks nn.canonical
  have rr := h.riemannRoch h.cohomologyBounds dual D
  rw [sub_zero, nn.euler van] at rr
  omega

/-- Proposition 3.3 supplies the numerical data used by the dichotomy. -/
structure BranchInputs (h : RegularSurface k X) (ω : InvertibleSheaf X) (p : ℕ)
    [Fact p.Prime] [CharP k p] : Prop
    extends VanishingInputs h ω p where
  dichotomy : Nonnormal h ω → chi k (1 : LineBundleClass X) = 2 →
    (∀ D, h.pairing D D = 2 * chi k (h.line D) - 4) →
    GenusOneFibration k X ∨ AnisotropicCase h
  genusOne : GeometricallyIntegral (X ↘ Spec (.of k)) → mk ω = 1 →
    Module.finrank k (Cohomology (𝟙_ X.Modules) 1) = 0 → GenusOne.FibreInputs k h p
  contraction : Nonnormal h ω → AnisotropicCase h → ContractionInputs h
  transport : Nonnormal h ω → AnisotropicCase h → ∀ c : BadContraction h, TransportInputs c ω p

theorem BranchInputs.toCaseInputs [Fact p.Prime] [IsSepClosed k] (I : BranchInputs h ω p)
    (large : 13 ≤ p) (fin : (frobenius k p).Finite)
    (resolve : SurfaceResolution (AlgebraicClosure k)) : CaseInputs h ω p := by
  have hp : 7 ≤ p := by omega
  have van := fun nn : Nonnormal h ω ↦ nn.vanishing hp I.toVanishingInputs
  exact ⟨fun nn ↦ I.dichotomy nn (nn.euler (van nn)) (nn.square (van nn)),
    van, fun gi triv zero ↦ GenusOne.normal_of_fibration large gi (I.genusOne gi triv zero),
    fun nn ani ↦ corollary_7_2 hp nn ani (I.contraction nn ani),
    fun nn ani c ↦ lemma_7_3 c hp fin resolve nn ani (I.transport nn ani c)⟩

end Surfaces.Geonormal
