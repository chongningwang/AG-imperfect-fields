# Surfaces

This Lean project uses [TauCeti](https://github.com/TauCetiProject/TauCeti) to formalize
[Red, Theorem 1.2](../../papers/red/main.tex#L99) for regular surfaces. It shares
Lean 4.37.0-rc1 and the same mathlib revision with the [example project](../).
Its Lake manifest also pins TauCeti.

The [effective nonvanishing library](Surfaces/Eff.lean) proves the three
canonical bounds of [eff](../../papers/eff/main.tex#L139), the uniform
corollary, the nef and Picard bounds, and the Albanese structure theorem
subject to explicit geometric inputs. [Case C in odd characteristic](Surfaces/Eff/CaseCOdd.lean#L90)
is proved without extra hypotheses. [For primes at least five](Surfaces/Eff/CaseCFive.lean#L200)
the proof also omits the Albanese condition. The twisted cover works in all
dimensions without extra mathematical hypotheses. See the [checked results
and mathematical inputs](EFF_STATUS.md), [strict assumption audit](EFF_ASSUMPTIONS.md)
and [formalization plan](EFF_PLAN.md).

The conditional proofs of [Geonormal, Theorem A(1)](Surfaces/Geonormal/MainResults.lean#L243)
and [Theorem B(1–2)](Surfaces/Geonormal/MainResults.lean#L259) use the local genus bound below.
The [smoothness proof for $p\ge23$](Surfaces/Geonormal/MainResults.lean#L213)
only needs the exceptional chain types and curve count after crepancy.

[Geonormal, Theorem 8.3](Surfaces/Geonormal/Theorem83.lean#L64) is checked with one extra hypothesis.
The spectrum of the local ring at the singular point must admit a regular modification.
Lean proves that the completed singularity has a type A equation or that
the geometric genus is at least $\lfloor p/6\rfloor$.

The [geometric normality proof](Surfaces/Geonormal/Theorem76.lean#L211) for p ≥ 13
and [classification of geometric singularities](Surfaces/Geonormal/Smoothness.lean#L66)
are conditional on the [Phase 9 inputs](../../papers/geonormal/lean-blueprint/Global.md).
Lean proves smoothness for p ≥ 23 under those inputs.

[Geonormal, Proposition 7.5](../../papers/geonormal/ranktwo.tex#L176) has a
[conditional proof from a contraction sequence](Surfaces/Geonormal/PicardNumber.lean#L123).
For p ≥ 13, [Lemma 7.4](Surfaces/Geonormal/RulingAlternatives.lean#L134) gives the unique horizontal
section and the possible fibre degrees under the hypotheses of Lemma 7.3.
[The numerical proof](Surfaces/Geonormal/RankOneSetup.lean#L217) derives both divisibilities and the slope bound from resolved conductor data.
For a genus-zero ruling on the canonical resolution, Lean [constructs the section tower](Surfaces/Geonormal/HirzebruchTower.lean#L99) under resolution theory.
Lean [constructs the exceptional lattice](Surfaces/Geonormal/LatticeExclusion.lean#L60) and proves the
[determinant identity](Surfaces/Geonormal/LocalKernels.lean#L222) from modular kernel conditions.
[Exclusion](Surfaces/Geonormal/CoverExclusion.lean#L98) derives the long-chain configuration and lifted
columns under [local square-root and comparison hypotheses](Surfaces/Geonormal/CoverExclusion.lean#L34).
For p ≥ 7, [the first assertion of Proposition 7.5](Surfaces/Geonormal/SuppliedRuling.lean#L99)
uses the conclusions of Lemma 7.4. For p ≥ 13, [the second assertion](Surfaces/Geonormal/RankOneExclusion.lean#L108)
derives the ruling under the [Phase 8 hypotheses](../../papers/geonormal/lean-blueprint/Assumptions.md#checked-in-phase-8).
With numerical generation by the section and fibre downstairs, Lean proves
[transversality at each blowup](Surfaces/Geonormal/NormalCrossings.lean#L96).
The [rank equality from Picard number one](Surfaces/Geonormal/PicardNumber.lean#L112) gives one surviving
component per closed fibre. Lean constructs the total transforms, [groups the centres by fibre](Surfaces/Geonormal/FibreIncidence.lean#L608)
and derives the
[intersection formulas](Surfaces/Geonormal/RulingGeometry.lean#L318) used in the
[numerical exclusion](Surfaces/Geonormal/Ruling.lean#L392). The
[blueprint](../../papers/geonormal/lean-blueprint/README.md#1-exceptional-lattices-and-the-ruling)
lists the geometric inputs needed to apply it to a ruling.

The [normality criterion](Surfaces/Inseparable/Normality/Scheme.lean#L70) is proved
without external geometric inputs. It applies to any scheme over a field of
positive characteristic. The [proof note](NORMALITY.md) explains how a
single Frobenius pullback detects geometric normality, even over fields of
infinite imperfection degree.

[Example 8.4](Surfaces/Eff/DiagonalCanonical.lean) gives four diagonal
quotients with canonical orders $4,3,2,3$ without external hypotheses.
The proof [descends dualizing lines](FINITE_DUALITY.md#pd8-canonical-lines-on-the-diagonal-quotients)
along the diagonal torsors.
Together with the order-five example and the uniform upper bound, these
give the [least canonical exponent of 60](OrderFive/Optimal.lean).

The [order-five example](OrderFive.lean) uses the original construction
with a comparison of duality theories, ample lines, and Albanese targets.
[`order_five_unconditional`](OrderFive.lean) uses
[duality on the cover](OrderFive/Upper.lean), [finite descent](OrderFive/Descent.lean)
and the [comparison with the explicit determinant](OrderFive/Comparison.lean).
It supplies the characteristic-five lower bound. Together
with [products of cuspidal cubics](Surfaces/Eff/CuspExample.lean) and the uniform upper bound it gives
the [least Picard exponent of 30](OrderFive/Optimal.lean). Build these
results separately with the commands below.

**Red, Theorem 6.1.** [`Eff.theorem_6_1_unconditional`](OrderFive/Red61.lean)
gives a regular projective surface over $\mathbb F_5(s_1,s_2)$ with the prescribed
global constants and $K_S\sim0$ that is geometrically non-reduced. Import
`OrderFive.Red61` for this unconditional counterexample in characteristic five.

**Red, Theorem 1.2.** [Surfaces.Eff.regularCase](Surfaces/Eff/BranchTermination.lean)
proves geometric integrality for a regular projective surface with exact
constants and $-K_X$ nef over any field of characteristic $p\ge7$.
The [proof record](RED_PLAN.md) covers R1–R8, including
[termination of double-point branches](DOUBLE_POINT_TERMINATION.md).
Lean constructs a [canonical line with trace](CANONICAL_EXISTENCE.md)
over every field.

**Earlier proof by numerical cases.** Let $X$ be a regular projective surface over a field $k$ of
characteristic $p\ge 7$, with $H^0(X,\mathcal O_X)=k$ and $-K_X$ nef. Then $X$ is
geometrically integral under the [four assumptions](ASSUMPTIONS.md#consolidated-inputs)
of [`regularCase_of_projective_line_bundle`](Surfaces/Red/Main.lean#L169).
[Statements.lean](Surfaces/Red/Statements.lean) specifies the canonical line bundle by
top-degree Serre duality and tests its degree on all integral closed curves.

| Field of [`ProjectiveLineHypotheses`](Surfaces/Red/Main.lean#L158) | Where it enters |
| --- | --- |
| `numerical` | For $K_X\equiv0$, the image of the intersection pairing on $X_{k^{\rm sep}}$ is finitely generated. |
| `canonical` | The extended surface admits a canonical line bundle with a trace. |
| `geometry` | [Seven geometric inputs](PROOF.md#seven-resolution-inputs) over the separable closure give the resolution argument. |
| `model` | For $K_X\not\equiv0$, one [birational model](Surfaces/Red/Models/Contractions/ProjectiveLineRuling.lean#L101) $B$ over $k$ has Frobenius normality or a $\mathbb P^1$-bundle $g$ with a section $S$ and nonnegative canonical square. |

Lean [derives the pullback identity](Surfaces/Red/Models/Contractions/FiberDescent.lean#L106)
for $K_B+2S$ from the bundle charts and section. It
[constructs a vertical representative](Surfaces/Red/Intersection/Vertical.lean#L73),
[constructs the dualizing trace](Surfaces/Red/Duality/CurvePresentation.lean#L65)
on the base curve, and [derives the curve formula](Surfaces/Red/Canonical/Curve.lean#L140).
The section inherits regularity, exact constants and an ample class from the model.
See the [proof guide](PROOF.md#numerically-nontrivial-canonical-class)
and the [assumption audit](VALIDATION.md#m18f-projective-line-bundles).

**Finite splitting covers.** [`regularCase_of_smooth_splitting_cover`](Surfaces/Red/Main.lean#L228)
keeps the first three inputs. Its [model alternative](Surfaces/Red/Models/Contractions/SmoothSplitting.lean#L91)
allows the section and bundle charts to appear after a finite dominant
cover $C'\to C$, even if the covering surface has a larger constant field.
Lean [proves relative canonical base change](Surfaces/Red/Models/Contractions/SmoothSplitting.lean#L33)
and obtains $(K_{B/C})^2=0$ and $K_B^2=-4\deg_k K_C$ on the original model.
The [remaining inputs](ASSUMPTIONS.md#finite-splitting-covers) include
the two surface models, the square bound downstairs and the splitting square.
The [proof guide](PROOF.md#relative-canonical-base-change) explains why the
argument works for inseparable extensions of constants.

**Constructing the cover.** [`regularCase_of_generic_conic`](Surfaces/Red/Main.lean#L247)
starts with a smooth ruling whose generic fiber is a smooth geometrically
irreducible curve of genus zero. Lean [constructs the finite cover and section](Surfaces/Red/Models/Contractions/ConicRuling.lean#L26)
using a separable extension of degree at most two. The
[remaining inputs on normalized pullbacks](ASSUMPTIONS.md#generic-conic)
give the regular surface and duality data and the implication from a
section to local projective line charts.

**Scope of the reduction.** The resolution field of [`MainHypotheses`](Surfaces/Red/Hypotheses.lean)
is equivalent to the
numerically trivial branch under numerical finiteness.
[`FiberGeometry`](Surfaces/Red/FiberGeometry.lean#L40) splits that field into
statements that apply without assuming nonreducedness. Lean uses local intersection
equations to deduce horizontal degree one and multiplicity two. It then
[proves the section isomorphism, weight one and contraction of the other indexed
primes](Surfaces/Red/Models/Resolution/RulingFiber.lean#L100).
The [assumption register](ASSUMPTIONS.md) identifies the remaining geometric inputs.
The direct theorem `regularCase_of_fiber_geometry` over $k$, the earlier
`regularCase_of_intersection_geometry` and `regularCase_of_resolution_geometry`
remain available.
See the [validation report](VALIDATION.md) and [Lean checks](RedValidation.lean).

**Separably closed fields.** [`regularCase_of_closed_fiber_geometry`](Surfaces/Red/Main.lean#L59)
takes the closed image of the prime fiber and its residue degree as part of
[`ClosedFiberGeometry`](Surfaces/Red/ClosedFiberGeometry.lean#L38). Lean proves
the degree is odd, including over the finite extensions in the resolution
argument.

**Earlier route via classification.**
[`regularCase_of_separable_closure`](Surfaces/Red/Main.lean#L92) uses the
[conversion](Surfaces/Red/Main.lean#L76) with $K=k^{\rm sep}$. It takes
`ClassGroupFiniteness` and `ClosedFiberGeometry` over $K$, classification over
$k$, and [existence of a canonical bundle](Surfaces/Red/Separable/Reduction.lean#L48)
on $X_K$. Its classification still includes the curve formula in the ruling case.
See the [proof guide](PROOF.md#passage-to-a-separable-closure) and the
[checked example](RedAudit.lean#L45).

## Using the theorem

```lean
import Surfaces
open AlgebraicGeometry Surfaces.Red Surfaces.Eff

universe u

example {k : Type u} [Field k] {X : Scheme.{u}} [X.Over (Spec (.of k))]
    {p : ℕ} [CharP k p] : RegularCase k X p :=
  Surfaces.Eff.regularCase

example {k : Type u} [Field k] {X : Scheme.{u}} [X.Over (Spec (.of k))]
    {p : ℕ} [CharP k p] [ExpChar k p]
    (H : ProjectiveLineHypotheses k X p (SeparableClosure k)) : RegularCase k X p :=
  regularCase_of_projective_line_bundle H

example {k : Type u} [Field k] {X : Scheme.{u}} [X.Over (Spec (.of k))]
    {p : ℕ} [CharP k p] [ExpChar k p]
    (H : SmoothSplittingHypotheses k X p (SeparableClosure k)) : RegularCase k X p :=
  regularCase_of_smooth_splitting_cover H

example {k : Type u} [Field k] {X : Scheme.{u}} [X.Over (Spec (.of k))]
    {p : ℕ} [CharP k p] [ExpChar k p]
    (H : ConicHypotheses k X p (SeparableClosure k)) : RegularCase k X p :=
  regularCase_of_generic_conic H
```

- [Proof guide](PROOF.md) follows the two branches and identifies where each hypothesis enters.
- [Development history](DEVELOPMENT.md) records the milestones,
  [module layout](DEVELOPMENT.md#module-layout), alternative reductions and
  the [separate Chow pairing project](DEVELOPMENT.md#riemannroch).

## Building and checking

Run these commands from `lean/Surfaces` with the toolchain in [lean-toolchain](lean-toolchain)
and the dependency revisions in [lake-manifest.json](lake-manifest.json).

```bash
lake build
lake env lean -DautoImplicit=false -DwarningAsError=true RedAudit.lean
lake env lean -DautoImplicit=false -DwarningAsError=true RedValidation.lean
lake env lean -DautoImplicit=false -DwarningAsError=true EffAudit.lean
```

The [finite duality audit](FINITE_DUALITY.md) maps the note to the available
Lean declarations. Its [standalone checks](FINITE_DUALITY.md#reproduce) include
the affine adjunction and the finite-map trace argument.

The order-five example imports the parent project's libraries through the
local Lake dependency `red61`. Lake builds those libraries in the parent
project and reuses the resulting files. Run the following commands for the
example and its audit.

```bash
lake build OrderFive OrderFive.Optimal
lake env lean -DautoImplicit=false -DwarningAsError=true OrderFiveAudit.lean
```

[EffAudit](EffAudit.lean) checks the public eff theorems, audits all declarations in
`Surfaces.Eff` and `Surfaces.Inseparable.Normality`, and generates
`.lake/build/eff-imports.dot`. [OrderFiveAudit](OrderFiveAudit.lean) checks
Red 6.1, the order-five example over the rational function field, the comparison
proofs and the optimality argument. Both enforce the same axiom policy as Red.

The [Red audit](RedAudit.lean) applies the public theorems to their hypotheses and checks
the resulting geometric integrality statements. It compares the files in `Surfaces/Red`
with the modules loaded by `import Surfaces` and checks every Red declaration, including
generated declarations. Only `propext`, `Classical.choice` and `Quot.sound` are allowed.
The [example](RedAudit.lean#L77) applies the theorem with all four assumptions explicit.

The audit writes the direct import graph to `.lake/build/red-imports.dot`. Each arrow
points from a module to one of its imports. To render it with Graphviz, run

```bash
dot -Tsvg .lake/build/red-imports.dot -o .lake/build/red-imports.svg
```

For a fresh checkout, the following optional cache commands can speed up the first build.
Run them before the commands above. Lake can compile missing artifacts from source.

```bash
lake exe cache get
export LAKE_CONFIG=$PWD/lake-cache.toml
lake cache get --package=TauCeti --repo=TauCetiProject/TauCeti --mappings-only
```
