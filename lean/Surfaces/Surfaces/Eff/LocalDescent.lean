/-
Copyright (c) 2026 The Surfaces contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Surfaces contributors
-/
module

public import Surfaces.Eff.SingularSet
public import Mathlib.Data.Multiset.DershowitzManna
public import Mathlib.SetTheory.Ordinal.Rank
import TauCeti.FieldTheory.IsSepClosed

/-! # From individual branches of double points to a global resolution -/

public section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry Surfaces.Red TauCeti.Excellence

namespace Surfaces.Eff

universe u

/-- Isomorphism classes of stalks, forgetting the choice of ambient surface. -/
abbrev StalkClass := Quot (fun A B : CommRingCat.{u} ↦ Nonempty (A ≅ B))

@[expose] noncomputable def stalkClass (X : Scheme.{u}) (x : X) :
    StalkClass.{u} :=
  Quot.mk _ (X.presheaf.stalk x)

variable (k : Type u) [Field k]

/-- One step along a branch follows a singular point over the centre. -/
inductive DoublePointStep : StalkClass.{u} → StalkClass.{u} → Prop
  | over {X : Scheme.{u}} [X.Over (Spec (.of k))] (h : RationalModel (X ↘ Spec (.of k)))
      (L : InvertibleSheaf X) (can : IsCanonical k X L)
      (x : X) (sing : x ∈ singularSet X) (three : embeddingDim x = 3)
      (z : (X.fromSpecResidueField x).ker.blowup)
      (above : (X.fromSpecResidueField x).ker.blowupToBase z = x)
      (bad : z ∈ singularSet (X.fromSpecResidueField x).ker.blowup) :
      DoublePointStep (stalkClass _ z) (stalkClass X x)

/-- Finiteness is needed only for the models with an invertible dualizing sheaf. -/
@[expose] def FiniteDoublePoints : Prop :=
  ∀ (X : Scheme.{u}) [X.Over (Spec (.of k))], RationalModel (X ↘ Spec (.of k)) →
    ∀ L : InvertibleSheaf X, IsCanonical k X L → (singularSet X).Finite

theorem finiteDoublePoints_of_isJ2 [IsJ2 k] : FiniteDoublePoints k :=
  fun _ _ h _ _ ↦ h.singular_finite

variable {k}

private noncomputable def points (X : Scheme.{u}) : Finset X := by
  classical
  exact if h : (singularSet X).Finite then h.toFinset else ∅

private theorem mem_points {X : Scheme.{u}} (fin : (singularSet X).Finite) (x : X) :
    x ∈ points X ↔ x ∈ singularSet X := by
  classical
  simp [points, fin]

/-- Each occurrence counts separately even if several stalks are isomorphic. -/
noncomputable def singularRanks (r : StalkClass.{u} → Ordinal.{u + 1}) (X : Scheme.{u}) :=
  (points X).val.map (r ∘ stalkClass X)

theorem singularRanks_lt {X : Scheme.{u}} {f : X ⟶ Spec (.of k)} (h : RationalModel f)
    (x : X) (sing : x ∈ singularSet X) (fin : (singularSet X).Finite)
    (r : StalkClass.{u} → Ordinal.{u + 1}) :
    let J := (X.fromSpecResidueField x).ker
    let g := J.blowupToBase
    (singularSet J.blowup).Finite →
    (∀ z ∈ singularSet J.blowup, g z = x → r (stalkClass _ z) < r (stalkClass X x)) →
    Multiset.IsDershowitzMannaLT (singularRanks r J.blowup) (singularRanks r X) := by
  classical
  intro J g fin' lt
  obtain ⟨bij, iso⟩ := singular_blowup_away h x (h.singular_closed x sing)
  let A := (points J.blowup).filter fun z ↦ g z ≠ x
  let B := (points J.blowup).filter fun z ↦ ¬ g z ≠ x
  have mem (z : J.blowup) : z ∈ A ↔ z ∈ singularSet J.blowup ∧ g z ≠ x := by
    simp only [A, Finset.mem_filter, mem_points fin']
  have inj : Set.InjOn g (↑A : Set J.blowup) :=
    fun z hz w hw e ↦ bij.injOn ((mem z).mp hz) ((mem w).mp hw) e
  have eq : A.image g = (points X).erase x := by
    ext y
    simp only [Finset.mem_image, mem, Finset.mem_erase, mem_points fin]
    exact ⟨fun ⟨z, hz, e⟩ ↦ e ▸ ⟨hz.2, (bij.mapsTo hz).1⟩, fun hy ↦ bij.surjOn ⟨hy.2, hy.1⟩⟩
  let a := r ∘ stalkClass J.blowup
  let b := r ∘ stalkClass X
  have same : A.val.map a = ((points X).erase x).val.map b := by
    rw [← eq, Finset.image_val_of_injOn inj, Multiset.map_map]
    apply Multiset.map_congr rfl
    intro z hz
    have := iso z ((mem z).mp hz)
    exact congrArg r (Quot.sound ⟨(asIso (g.stalkMap z)).symm⟩)
  refine ⟨A.val.map a, B.val.map a, {b x}, by simp, ?_, ?_, ?_⟩
  · rw [← Multiset.map_add]
    exact congrArg (Multiset.map a) (Multiset.filter_add_not _ _).symm
  · rw [same, add_comm, Multiset.singleton_add, Finset.erase_val, ← Multiset.map_cons,
      Multiset.cons_erase (show x ∈ (points X).val from (mem_points fin x).mpr sing)]
    rfl
  · intro y hy
    obtain ⟨z, hz, rfl⟩ := Multiset.mem_map.mp hy
    have hz' := Finset.mem_filter.mp (show z ∈ B from hz)
    exact ⟨b x, by simp, lt z ((mem_points fin' z).mp hz'.1) (not_not.mp hz'.2)⟩

/-- A local decrease suffices even if many new singular points appear over the centre. -/
theorem doublePointDescent_of_wellFounded [Infinite k] (fin : FiniteDoublePoints k)
    (wf : WellFounded (DoublePointStep k)) : DoublePointDescent k := by
  let r := WellFounded.rank (DoublePointStep k)
  refine ⟨_, InvImage.wf (singularRanks r) Multiset.wellFounded_isDershowitzMannaLT, ?_⟩
  intro X over h L can info bad
  obtain ⟨x, sing⟩ := bad
  obtain ⟨cl, three⟩ := info x sing
  let J := (X.fromSpecResidueField x).ker
  let g := J.blowupToBase
  let _ : J.blowup.Over (Spec (.of k)) := ⟨g ≫ X ↘ Spec (.of k)⟩
  have fin' := fin J.blowup (h.point x cl).2 _ (h.crepant_point L can x cl sing)
  refine ⟨x, sing, singularRanks_lt h x sing (fin X h L can) r fin' ?_⟩
  intro z hz eq
  exact WellFounded.rank_lt_of_rel (DoublePointStep.over h L can x sing three z eq hz)

/-- It suffices to rule out a single infinite sequence of local isomorphism classes. -/
theorem doublePointDescent_of_no_branch [Infinite k] (fin : FiniteDoublePoints k)
    (stop : ∀ s : ℕ → StalkClass.{u}, (∀ n, DoublePointStep k (s (n + 1)) (s n)) → False) :
    DoublePointDescent k :=
  doublePointDescent_of_wellFounded fin
    (wellFounded_iff_isEmpty_descending_chain.mpr ⟨fun s ↦ stop s.val s.property⟩)

theorem regularCase_of_no_double_point_branch {p : ℕ} [CharP k p]
    {X : Scheme.{u}} [X.Over (Spec (.of k))]
    (fin : ∀ (K : Type u) [Field K] [CharP K p] [IsSepClosed K], FiniteDoublePoints K)
    (stop : ∀ (K : Type u) [Field K] [CharP K p] [IsSepClosed K],
      ∀ s : ℕ → StalkClass.{u}, (∀ n, DoublePointStep K (s (n + 1)) (s n)) → False) :
    RegularCase k X p :=
  regularCase_of_double_point_descent fun K _ _ _ ↦
    doublePointDescent_of_no_branch (fin K) (stop K)

end Surfaces.Eff
