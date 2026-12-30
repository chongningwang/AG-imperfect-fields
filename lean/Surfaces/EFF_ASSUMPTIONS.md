# Strict assumption audit for eff

**Verdict.** Lean proves the implications in Theorems 1.1 and 1.5. I found
no input asserting the nonnormal bounds or the large-characteristic
geometric integrality theorem. Case A imports the exponent **12** for
smooth surfaces over an algebraically closed field. That is a genuine
classical special case of the conclusion. The proof of the reduction to it
is part of this project. Several other inputs combine classical results with
comparisons specific to the Lean definitions. A blanket claim that all
such comparisons have been verified would be premature.

[StrictInputs.lean](Surfaces/Eff/StrictInputs.lean) proves narrower versions
of both results. [EffAudit.lean](EffAudit.lean#L635) checks that these have
the paper targets, reconstructs the current input structures from their
fields, and checks characteristics three and five separately. The audit
[spells out all three conclusions](EffAudit.lean#L666)
and [tests the nef bound on a dimension-zero Albanese map](EffAudit.lean#L683).
[The odd-characteristic tests](EffAudit.lean#L734) apply Case C to an arbitrary
numerically trivial line and to the canonical class at 3, 5 and 7 without G.
The full nef bound at three uses G alone.

**Lean proves canonical base change for every field extension.**
Two finitely presented representatives of the same cohomology dual admit a
[unique isomorphism preserving the chosen traces](Surfaces/Eff/CanonicalUnique.lean#L30).
In particular [the canonical line class is unique](Surfaces/Eff/CanonicalUnique.lean#L59).
The [base change proof](Surfaces/Eff/CanonicalChange.lean#L113) works directly
with any supplied trace. Extend the trace on $H^2$ by flat base change.
On each pulled-back line bundle, the ground-field functionals span the
extended dual. Comparing the dimensions of $H^0$ and $H^2$ then gives
[a perfect pairing](Surfaces/Eff/TraceExtension.lean#L119).
[Negative powers of one ample line](Surfaces/Eff/TracePowers.lean#L72)
give presentations of arbitrary coherent sheaves upstairs. Pulling back a
three-affine cover gives vanishing of $H^3$, so the pairing extends through
these presentations. [The audit](EffAudit.lean#L793) checks the full former
hypothesis, including extensions for which the surface becomes nonreduced.
[Canonical existence](Surfaces/Eff/CanonicalExists.lean) also holds for
every regular projective surface with exact constants. The
[finite projection proof](CANONICAL_EXISTENCE.md) combines plane duality
with invertibility of the finite algebra duals on the three affine charts.

**Lean proves Stein factorization for the maps used in Eff.**
For a nonconstant proper map $f$ from a normal integral proper scheme to a
proper target of dimension at most one over a field, the
[relative normalization](Surfaces/Eff/SteinProof.lean) gives $f=v\circ g$.
Red proves [finiteness of $v$ and the calculation on affine charts](Surfaces/Red/Models/Projective/FiniteImage.lean).
Passing to a basis gives the [canonical isomorphism](Surfaces/Eff/SteinModification.lean)
$\mathcal O_B\simeq g_*\mathcal O_X$.

For [connectedness over a closed point](Surfaces/Eff/SteinConnected.lean),
shrink to an affine chart where that point is the zero locus of one
function $r$. Chow's lemma gives a projective modification of the inverse
image. Its reduction is still a modification, and normality preserves
global functions. On the projective cover, $H^1(\mathcal O)$ is Noetherian.
If the fiber splits, the complements of the pieces cover the scheme and
$r$ is invertible on their overlap. The [Mayer–Vietoris boundary](Surfaces/Eff/SteinBoundary.lean)
of $1/r$ is killed by $r$ and divisible by every power of $r$. Stabilization
of the kernels of multiplication by $r^n$ forces this boundary to vanish.
Splitting $1/r$ then produces a [global function taking values zero and one](Surfaces/Eff/SteinFiber.lean)
on the two pieces. This contradicts descent of every global function to the base.
Connectedness descends along the surjective modification.

Lean proves that $g$ is a proper contraction. Sections over nonempty opens of
the source give [normality of the target](Surfaces/Eff/SteinFactorization.lean#L47).
Surjectivity gives irreducibility, and finiteness of $v$ and nonconstancy of
$f$ force [dimension one](Surfaces/Eff/SteinFactorization.lean#L62).
The two-chart model of the function field gives a finite map to the projective
line, whose [ample class pulls back](Surfaces/Eff/SteinFactorization.lean#L81).
This works over the original field without choosing a rational point.
[The audit](EffAudit.lean#L783) checks the entire former `SteinCurve` input.

## Bounded blowdowns

For each starting model $A$, [BoundedBlowdowns](Surfaces/Eff/SurfaceProgram.lean#L52)
asks for some $n$ such that every chain from $A$ has length strictly less than $n$.
The [negative program](Surfaces/Eff/SurfaceProgram.lean#L113) and the
[relative program](Surfaces/Eff/RelativeProgram.lean#L39) decrease $n$ at every step.
The bound can vary with $A$. Lean proves the unconditional estimate
$$
  \text{length of any chain from }X\ \leq\ \dim_k H^1(X,\Omega^1_{X/k}).
$$

1. [Extract a finite family](Surfaces/Eff/BlowdownDetection.lean) of conormal
   bundles pulled back to the starting surface. Each exceptional projective
   line lifts isomorphically through earlier contractions. On that lift its
   conormal bundle restricts to $\mathcal O(1)$, and all subsequent bundles
   restrict trivially.
2. On a common affine cover take the [logarithmic differential](Surfaces/Eff/LogDifferential.lean)
   of each transition unit. The [resulting Čech cocycles](Surfaces/Eff/LogCocycle.lean)
   give classes in the same finite-dimensional cohomology space.
3. [Restrict](Surfaces/Eff/LogRestriction.lean) by the adjoint cotangent map
   to each line over its own constant field $K$. A trivial bundle gives a
   coboundary. If the positive twist did too, its [local potentials](Surfaces/Eff/FramePotential.lean)
   would give potentials on the two standard charts. This contradicts the
   [trace computation](Surfaces/Eff/LineObstruction.lean) for $dt/t$, which
   gives $1$ in $K$ even when the characteristic divides $[K:k]$.
4. Each restriction kernel contains all later classes and excludes the current
   one. [Dimension counting](Surfaces/Eff/BoundedBlowdowns.lean) gives the bound.

The following alternative sufficient conditions are also verified.

* If $K_B^2 \le M_A$ for every reachable $B$, each blowdown raises the square
  by at least one, so there are [at most $M_A-K_A^2$ steps](Surfaces/Eff/SurfaceProgram.lean#L67).
  The [audit](EffAudit.lean#L804) uses this directly for Theorem 1.5 at $p\ge5$.
* Suppose $r$ integer-valued additive tests on divisors have a common kernel
  on which every square is nonnegative. [Lean proves](Surfaces/Eff/BlowdownBounds.lean#L27)
  that an orthogonal family of negative classes maps to linearly independent
  vectors in $\mathbb Z^r$. Thus at most $r$ blowdowns are possible.
* A nonempty factorial affine open on the [original model](Surfaces/Eff/BlowdownBounds.lean#L69)
  or the [normalized geometric reduction](Surfaces/Eff/BlowdownBounds.lean#L92)
  suffices in every characteristic by Red's Picard results. Local factoriality
  of the stalks alone does not supply such an open.
* For $p>2$, [Red's Kummer injection](Surfaces/Eff/BlowdownBounds.lean#L102)
  reduces the bound to finiteness of étale $H^2(-,\mathbb Z/2)$ on the normalized
  geometric reductions. This cohomological finiteness remains an input.

**Geometric Néron–Severi finiteness still suffices.**
The [geometric Néron–Severi group](Surfaces/Eff/AlgebraicEquivalence.lean#L43)
is the Picard group modulo differences of fibers in connected affine families
of finite type. Lean proves [constancy of the Euler characteristic](Surfaces/Eff/FamilyEuler.lean#L86)
by comparing ranks in a two-term complex. Twisting the family by a fixed line
bundle gives [invariance under algebraic equivalence](Surfaces/Eff/AlgebraicEquivalence.lean#L72).
The [degree test](Surfaces/Eff/FamilyDegree.lean#L90) uses the entire base change
of each prime curve, even when it becomes nonreduced. The subgroup of classes
represented by ground-field divisors therefore [maps onto the pairing image](Surfaces/Eff/NeronSeveri.lean#L68).
[The audit](EffAudit.lean#L766) recovers the former input from Néron–Severi
finiteness alone.

**Lean proves the geometric fiber conditions for point blowups.**
[PointElimination](Surfaces/Eff/BlowupTower.lean#L67) still assumes that the
rational lift can be resolved by a sequence of blowups over the source field.
At each step the center is a reduced closed point with a regular local ring of
dimension two on an integral normal surface. Lean proves that each blowup is
[an integral modification](Surfaces/Eff/BlowupModification.lean#L27) and that
[flat base change preserves the contraction](Surfaces/Eff/GeometricFiber.lean#L25).
The two regular parameters give a [graded presentation](Surfaces/Eff/TwoGenerators.lean#L25)
and a [closed embedding of the fiber](Surfaces/Eff/BlowupStalk.lean#L60)
in the projective line. A finite fiber of a proper contraction has at most
one point. An infinite closed fiber fills the line. This proves
[RationalFibers](Surfaces/Eff/PointBlowup.lean#L54) even for inseparable
residue fields. The argument does not require the base-changed center to be reduced.
[Induction on the tower](Surfaces/Eff/BlowupTower.lean#L48) supplies the former
`Elimination K` input for every algebraically closed $K$, as
[checked by the audit](EffAudit.lean#L755).

**Lean derives the sheaf comparison from degree-two excision.**
For a resolution $\sigma:X\to Y$, let $U$ be its isomorphism locus and set
$P_M:H^2(Y,M)\to H^2(X,\sigma^*M)$ equal to pullback.
Lean [proves ProperExcision](Surfaces/Eff/RelativeSerre.lean#L54) over every field.
For every coherent $M$ it supplies a coherent $N$ and a map $a:N\to M$
invertible on $U$ such that
$$
H^2(a)(\ker P_N)=0.
$$
This condition mentions neither canonical sheaves nor traces.

Lean proves coherence of [the Weil sheaf](Surfaces/Eff/WeilCoherence.lean#L138)
$R=\mathcal O_Y(D)$ and [the direct image](Surfaces/Eff/CoherentImage.lean#L43)
$T=\sigma_*\Omega$. Pullback followed by the adjunction counit and the
upstairs trace defines a functional on $H^2(Y,T)$. The downstairs trace
represents it by $\varphi:T\to R$. The [proof](Surfaces/Eff/TraceExcision.lean#L94)
uses excision with $M=R$ to factor $a$ through $\varphi$, giving
surjectivity on $U$. The map is therefore nonzero. After choosing a Cartier
representative upstairs, [Lean proves injectivity](Surfaces/Eff/WeilInjection.lean#L29)
by comparing rational sections in the common function field. This works on
all of $Y$ and needs no condition on the cokernel of pullback. It gives
[OpenDuality](Surfaces/Eff/TraceExcision.lean#L129), as
[checked by the audit](EffAudit.lean#L731).

**Lean derives the divisor comparison from the sheaf isomorphism.**
Choose a Cartier representative $Q$
of $\Omega$ on $X$. At the generic point the isomorphism acts by
[one rational multiplier](Surfaces/Eff/StrictOrders.lean#L52) $c$.
[Local sections attain the order bound](Surfaces/Eff/OpenComparison.lean#L74)
on both sides. Comparing those bounds gives
$Q_{\tilde j}+\operatorname{ord}_{\tilde j}(c)=D_j$
[for every strict transform](Surfaces/Eff/StrictOrders.lean#L143).
Thus $Q+\operatorname{div}(c)$ represents the same line and matches all
coefficients at once. The [audit](EffAudit.lean#L735) checks
[OpenDuality.weil](Surfaces/Eff/CanonicalOpen.lean#L59) against the former
input type `WeilRestriction`, even for non-Cartier $D$. It also checks the
[Cartier comparison for case A](EffAudit.lean#L739).

**The genus-one Abel map is proved.** For a smooth proper integral curve $B$
of genus one with exact constants, [Lean constructs a Weierstrass model](Surfaces/Eff/GenusOneAbel.lean#L39)
over the algebraic closure. The function field isomorphism extends to an
isomorphism of proper smooth curves. This supplies the geometric group law
in [ParaAbelian](Surfaces/Eff/Statements.lean#L52). The [identity on $B$](Surfaces/Eff/GenusOneAbel.lean#L93)
is the required nonconstant map over $k$, even without a $k$-point. The
[ruling argument](Surfaces/Eff/RulingAbel.lean#L43) now excludes smoothness
in genus one with no Abel map input. The [fixed bisection branch](Surfaces/Eff/FlatOnly.lean#L45)
is the only remaining use of an Abel map assumption in Theorems 1.1 and 1.5.

**The normality criterion is proved.** [The scheme theorem](Surfaces/Inseparable/Normality/Scheme.lean#L70)
shows that normality after adjoining all $p$th roots implies geometric normality.
[The audit](EffAudit.lean#L829) checks the former input type `RootNormality k p`
for arbitrary fields, including the auxiliary fields in characteristics two and
three. The [direct proof](NORMALITY.md) allows infinite imperfection degree.
The `normality` fields of `SurfaceInputs`, `PowerInputs` and `Strict.SmallInputs`
and the separate normality arguments have been removed.

**Curve duality is proved in the cases used here.** The former `CurveDuality k`
input covered all normal proper integral curves over $k$. For Theorem 1.5 the
[ruling base](Surfaces/Eff/NegativeRuling.lean#L28) already has an ample class and
[exact constants](Surfaces/Eff/HorizontalGenus.lean#L55). The
[trace construction](Surfaces/Eff/CurveTraceExistence.lean#L90) adapts Red's
[line bundle argument](Surfaces/Red/Duality/CurveLines.lean#L54) and
[extension to coherent sheaves](Surfaces/Red/Duality/CurvePresentation.lean#L65).
[Finite adjunction](Surfaces/Eff/CurveCorrection.lean#L49) supplies the duality
on the normalization even if its constants grow. The same trace construction
applies to the [binary covers](Surfaces/Eff/BinaryDual.lean#L56) in the examples.

## What the checks establish

* The kernel checks terms with the stated parameters. The axiom audits allow
  only `propext`, `Classical.choice` and `Quot.sound`. An explicit hypothesis,
  even an inconsistent one, would pass that test. The source review below
  is separate from that check.
* [RegularSurface and IsCanonical](Surfaces/Red/Statements.lean) require
  integrality, dimension two, regular stalks, properness, an ample class and
  exact constants, then a trace representing top cohomology duality on
  **every** finitely presented module. The target quantifies over any such
  line. Its existence is a separate input when needed on auxiliary surfaces.
* [MainTheorem and NefBound](Surfaces/Eff/Statements.lean#L68) use actual
  line bundle classes and test degrees on all integral closed curves.
  Nonpositivity of the canonical degrees means nefness of the anticanonical
  class. [Albanese.dim_zero_iff](Surfaces/Eff/Albanese.lean#L144) explains
  the use of the unpointed universal property for a trivial Albanese.
  For a given Albanese map the dimension equivalence is proved. General
  existence of such a map is a separate question.
* [MainInputs](Surfaces/Eff/Main.lean#L29) has 11 leaf fields and
  [NonnormalInputs](Surfaces/Eff/CaseC.lean#L30) has eight. Lean supplies
  canonical existence, excision, Stein factorization and bounded blowdowns in both,
  leaving **seven and four external inputs**
  respectively. The [checked equivalence](Surfaces/Eff/CanonicalExists.lean)
  reduces the five fields of surface geometry to resolution alone.

## Sufficient inputs by branch

Write **G** for `SurfaceResolution` over every field of characteristic
$p$ in the same universe. [SmallInputs](Surfaces/Eff/StrictInputs.lean#L31)
uses point elimination over the original fields. In characteristic two it
also requires the higher-genus Abel map over auxiliary fields.
$K$ denotes the chosen algebraic closure of $k$. These are sufficient sets.
No minimality claim is made.

| Branch | Verified sufficient inputs | Lean proof |
| --- | --- | --- |
| 1.1 A | Point elimination over the source fields, resolution over $K$, ruled classification, rational Euler characteristic and the smooth exponent over $K$ | [caseA](Surfaces/Eff/CaseA.lean#L40) with [ResolutionInputs](Surfaces/Eff/NormalResolution.lean#L34) assembled in [StrictInputs](Surfaces/Eff/StrictInputs.lean#L103) |
| 1.1 B | G and smooth rational curve existence over algebraically closed fields | [caseB](Surfaces/Eff/CaseB.lean#L105) |
| 1.1 C, $p=2$ | G, elimination and the Abel map for genus at least two | [caseC_power](Surfaces/Eff/Power.lean) |
| 1.1 C, $p=3$ | No extra inputs. Trivial Albanese is a hypothesis of C. | [line_power_odd](Surfaces/Eff/CaseCOdd.lean#L74) |
| 1.1 C, $p=5$ | No extra inputs. The proof also omits the Albanese hypothesis. | [line_power_ge_five](Surfaces/Eff/CaseCFive.lean#L85) |
| 1.1 C, $p≥7$ | No extra inputs. Every numerically trivial line is trivial even without the Albanese hypothesis. | [line_trivial_ge_seven](Surfaces/Eff/CaseCFive.lean#L164) |
| 1.5, $K_X$ numerically trivial | Same four C branches | [Strict.trivial_case_of_two](Surfaces/Eff/StrictInputs.lean#L36) |
| 1.5, $K_X$ numerically nontrivial | G alone gives both the power bound and triviality for $p≥5$. | [Strict.nef_power](Surfaces/Eff/StrictInputs.lean#L60) and [nef_nontrivial](Surfaces/Eff/NefNontrivial.lean) |

**Consequences.** [Strict.nef_of_two](Surfaces/Eff/StrictInputs.lean#L86) drops
`SmoothRationalCurve` entirely. It requires elimination and the higher-genus Abel map only if $p=2$. For every odd prime,
all of 1.5 uses G alone.
The extra proof for the power bound descends the line to the ruling base
and applies `curve_power` directly. Bounding the characteristic of a
nonsmooth genus-one curve would need more duality than this step requires.

[Strict.main_of_points](Surfaces/Eff/StrictInputs.lean#L122) uses one
`PointElimination` hypothesis for case A and the small-prime branch of case C.
The three classification inputs concern the chosen algebraic closure.
The case-B package still quantifies across fields. The smooth exponent
remains an assumption.

## Review of the individual inputs

**Classical** means a standard external statement or its direct
specialization. **Bridge** means a classical route is identifiable but
the stated interface also needs a mathematical comparison or extra
construction. **Close** flags an imported special case near the target.
**Removable** records a narrower proof here. These labels do not claim
that a Lean proof of the input exists.

| Input and exact type | Assessment and scope |
| --- | --- |
| [SurfaceResolution](Surfaces/Eff/BoundaryResolution.lean#L33) | **Classical.** [Lipman, Stacks 54.14.5](https://stacks.math.columbia.edu/tag/0BGJ) applies to excellent surfaces of finite type over a field. Use normalized blowups for projectivity, and normality of the target for preservation of constants. The [Desingularization](Surfaces/Red/Models/Resolution/Minimal.lean) returned here need not be minimal. |
| [CanonicalExists](Surfaces/Eff/NormalInputs.lean#L54) | **Proved.** [Finite projection and duality](Surfaces/Eff/CanonicalExists.lean) give a canonical line over every field. |
| [BoundedBlowdowns](Surfaces/Eff/SurfaceProgram.lean#L52) | **Proved.** The [cohomological bound](#bounded-blowdowns) works over every field. |
| [SmoothRationalCurve](Surfaces/Eff/PositiveAlbanese.lean#L31) | **Classical, removable from 1.5.** The [negative test](Surfaces/Eff/NegativeTest.lean) rules out effective pluricanonical multiples. [Liedtke, Thms. 4.4–4.5](https://arxiv.org/pdf/0912.4291#page=21) give the ruled alternatives. Use an exceptional curve, a ruling fiber, or a line on the plane. The smoothness here follows from regularity over an algebraically closed field. |
| [HigherGenusAbel](Surfaces/Eff/RulingAbel.lean#L27) | **Bridge.** Use the degree-one Picard torsor of the smooth proper curve of genus at least two and the diagonal divisor. Nonconstancy can be checked after extension to a pointed curve by [Milne, Jacobian Varieties, §2](https://www.jmilne.org/math/xnotes/JVs.pdf#page=7). A rational point over the original field is not given. |
| [PointElimination](Surfaces/Eff/BlowupTower.lean#L67) | **Classical.** The remaining input is elimination of the rational lift on a regular projective surface by point blowups over the source field, as in [Stacks 54.4.3](https://stacks.math.columbia.edu/tag/0BFS). It quantifies over all source fields in the same universe. The [tower](Surfaces/Eff/BlowupTower.lean#L23) uses the actual blowup of the kernel of the closed point inclusion. Lean derives the geometric conditions for [descent](Surfaces/Eff/RationalCurves.lean#L80). |
| [RuledClassification](Surfaces/Eff/NormalInputs.lean#L75) | **Bridge.** [Liedtke §4.5](https://arxiv.org/pdf/0912.4291#page=21) plus [point blowup factorization](https://stacks.math.columbia.edu/tag/0C5Q) gives the required infinite family of square-zero rational fibers by avoiding the finitely many affected fibers. A positive-genus smooth base admits no nonconstant map from the projective line. |
| [SmoothClassification](Surfaces/Eff/NormalInputs.lean#L82) | **Close, classical.** The exact exponent 12 is assumed on smooth surfaces over an algebraically closed field. Numerical triviality rules out exceptional curves and negative Kodaira dimension by the ruled alternatives. A nonzero effective pluricanonical divisor has positive ample degree, so the Kodaira dimension is zero. [Enriques classification survey, Example 4.1](https://www.numdam.org/item/SB_1976-1977__19__237_0.pdf#page=14) supplies the exponent. This does not cover the singular geometric fiber in 1.1 A. |
| [RationalEuler](Surfaces/Eff/NormalInputs.lean#L88) | **Classical.** On smooth proper rational surfaces compute on the plane and use birational invariance of the structure-sheaf Euler characteristic under point blowups, with [Stacks 54.17](https://stacks.math.columbia.edu/tag/0C5Q) for factorization. |

## Scope of the revised intermediate results

[The proof comparison](EFF_STATUS.md#december-revision-of-the-proof) separates
the following additional data from the hypotheses of 1.1 and 1.5.

| Result | Data used by the new Lean proof |
| --- | --- |
| [3.8(2)](Surfaces/Eff/CanonicalTorsorHeight.lean#L41) | A resolved surface change, a modification with effective discrepancy, positive twist index, effective correction and an additive cover with root data. Descent of a given line also needs the pullback identity and its trivialization upstairs. |
| [3.14](Surfaces/Eff/RuledEquality.lean#L64) | Negative ruling, nef anticanonical class, positive base genus, base dualizing sheaf and a divisor representing its pullback. The cover consequence also uses surface geometry, a canonical model and a nontrivial numerically trivial line. |
| [3.15](Surfaces/Eff/RuledEquality.lean#L42) | Split boundary, compatible contraction sequence, relatively minimal endpoint and Serre theory there. |
| [5.1, Step 1](Surfaces/Eff/CaseBComponent.lean#L28) | A resolved change, a negative ruling, nontrivial Albanese and a numerically trivial canonical class. The existing public Case B theorem still uses surface inputs to produce the change and ruling. |

## Other results and claims to keep separate

| Result | Additional assumptions and assessment |
| --- | --- |
| [Corollary 1.2](Surfaces/Eff/Main.lean#L63) | In positive characteristic use the same inputs after changing constants. In characteristic zero the wrapper requests only smooth classification over the algebraic closures of finite extensions of the constant field. |
| [Theorem 1.3](OrderFive.lean) | **Proved.** `order_five_unconditional` combines [the geometry and determinant order](../Eff/YExample.lean#L23), [rigidity](Surfaces/Eff/AffineRigidity.lean) and [top duality for the determinant](OrderFive/Comparison.lean). The general classical adjunction theorem is unnecessary for this surface. |
| [Theorem 1.4](Surfaces/Eff/AlbaneseStructure.lean#L57) | Takes a given Albanese map, MainInputs, the five entries below and irregular classification. The group action and finite flat quotient are constructed. |
| [Corollary 1.6](Surfaces/Eff/Picard.lean#L82) | **Classical plus comparisons.** In the normal case add [NoetherFormula](Surfaces/Eff/NormalInputs.lean#L94), combining [Noether's formula and Betti numbers](https://arxiv.org/pdf/0912.4291#page=19) with trivial Albanese, and [AlbaneseChange](Surfaces/Eff/CaseA.lean#L75). [ACMV preprint, Thm. 2.2](https://arxiv.org/pdf/2210.05017#page=12) covers proper geometrically connected, geometrically reduced schemes. Translate its Albanese torsor to the unpointed universal property. The [lower bound 30](OrderFive/Optimal.lean) is unconditional. [PD6](Surfaces/Eff/DoubleExamples.lean) proves the examples for primes two and three. The least-exponent result is in universe zero. |
| [Theorem 1.7](Surfaces/Eff/TwistedCover.lean) | No extra classical argument. [Datum](Surfaces/Eff/TwistDatum.lean#L34) exists by the power relation. The theorem transfers a supplied top dualizing line to its pullback. It does not assert existence of dualizing lines for every dimension. The [cover](Surfaces/Eff/CyclicCover.lean#L28) is specified through a finite map and a function-field power basis. A comparison with every alternative presentation of a twisted torsor is outside this statement. |

### Further inputs for 1.4

* [FirstBlowup](Surfaces/Eff/FirstBlowup.lean#L33) is classical by
  [Stacks 54.17.1](https://stacks.math.columbia.edu/tag/0C5Q).
  The exceptional line is over the residue field of the center.
* [GenusOneActions](Surfaces/Eff/JacobianAction.lean#L34) is a bridge from the
  Jacobian torsor theorem. Lean proves [GenusOneTorsors](Surfaces/Eff/SteinFibration.lean#L39),
  which supplies a group law over the algebraic closure. The stronger
  `GenusOneActions` input requires a simply transitive action over the
  ground field on scheme-valued points, even for a curve with no chosen origin. See [Milne §§2, 6](https://www.jmilne.org/math/xnotes/JVs.pdf#page=20).
* [JacobianDimension](Surfaces/Eff/ParaCurve.lean#L58) uses the classical
  pointed Albanese property and dimension of the Jacobian. Identify the
  pointed group using the supplied point and uniqueness.
* [WeierstrassModels](Surfaces/Eff/WeierstrassBase.lean#L42) requires a
  pointed atlas in the library's sense. The [Weierstrass equation theorem](https://www.math.ens.psl.eu/~obenoist/refs/Silverman.pdf#page=67)
  gives the classical model. Checking the atlas is a bridge.
* [AbelianImageQuotients](Surfaces/Eff/AlbaneseSpan.lean#L33) follows from
  quotienting by the abelian image after choosing origins over the separably
  closed field, or [Poincaré reducibility](https://www.jmilne.org/math/xnotes/AVs.pdf#page=19).
  The last three inputs are only requested over separably closed fields.
* [IrregularClassification](Surfaces/Eff/IrregularResolution.lean#L45) is
  **close**. It already provides the abelian alternative or two fibrations
  on a smooth geometric surface. [Bombieri–Mumford II, Prop. 5](https://www.dam.brown.edu/people/mumford/alg_geom/papers/1976d--EnrClass-II-NC.pdf#page=9)
  treats **every** Albanese fiber in the two hyperelliptic cases.
  [Theorem 3 and its proof](https://www.dam.brown.edu/people/mumford/alg_geom/papers/1976d--EnrClass-II-NC.pdf#page=10)
  give a transverse second pencil. The generic point of a horizontal
  component in a closed member gives the point demanded by Lean.
  Identifying the Albanese in these results with the library's universal
  property and the full classification dichotomy remain external.

### Sharpness and excluded assumptions

The [torsor proof of Lemma 8.1](Surfaces/Eff/TorsorIndependence.lean)
constructs the comparison and action from the finite torsor, the two
top dualizing properties and a bi-invariant integral. The three group
cases supply the integral. With exact constants upstairs and finite
canonical order, it gives a unique character independent of these choices.
The [order formula](Surfaces/Eff/TorsorAgreement.lean) requires no frame
duality hypothesis. The earlier theorems taking
[FiniteFrameDuality](Surfaces/Eff/SplitDuality.lean) remain available
for the examples. This interface does not enter Theorems 1.1 or 1.5.

### Example 8.4

[example_8_4_unconditional](Surfaces/Eff/DiagonalCanonical.lean) has no
external hypotheses. [PD8](FINITE_DUALITY.md#pd8-canonical-lines-on-the-diagonal-quotients)
descends a dualizing trace to each quotient and proves the representing
bundle has rank one. Lean also proves [general canonical existence](CANONICAL_EXISTENCE.md).

#### Earlier reductions

[example_8_4_of_canonical](Surfaces/Eff/DoubleExamples.lean) requires
only `CanonicalExists` over the four ground fields.
[PD6](FINITE_DUALITY.md#pd6-bijectivity-of-the-double-boundary) proves the
comparison for each product using the ample lines of its two factors.
The earlier reductions below remain available.

[example_8_4_of_doubleComparison](Surfaces/Eff/BoxExamples.lean) assumes
`CanonicalExists` and `HasDoubleComparison` for the fixed binary model
paired with each elliptic curve over its field. This asks for one pair
of two-affine covers on which the [PD4 map](Surfaces/Eff/MVExterior.lean)
is bijective for all test lines. [PD5](FINITE_DUALITY.md#pd5-evaluation-on-a-rectangle)
proves the required multiplication square.

[example_8_4_of_pureTop](Surfaces/Eff/PureExamples.lean) uses
[PD3](FINITE_DUALITY.md#pd3-products-of-pulled-back-sections). Each row
needs canonical existence and the top comparison with its multiplication
square on explicit products of pulled-back sections. The square includes
the choice of identification of the two Hom lines.

[example_8_4_of_topComparison](Surfaces/Eff/TopComparisonExamples.lean)
uses [PD2](FINITE_DUALITY.md#pd2-degree-zero-künneth). Each row assumes
`CanonicalExists` and a top-degree Künneth isomorphism compatible with
the proved degree-zero map for the binary model and each elliptic curve
over that field. The compatibility includes choosing the identification
of the Hom lines to make the multiplication square commute.

[example_8_4_of_kunneth](Surfaces/Eff/ProductReduction.lean) assumes
`CanonicalExists` and [compatible Künneth comparisons](Surfaces/Eff/ProductKunneth.lean)
in degrees zero and two for each fixed binary model paired with any
elliptic curve over its field. Lean supplies both ample lines, constructs
the product trace and proves duality for all finitely presented modules.

[example_8_4_of_duality](Surfaces/Eff/ProductWitness.lean) assumes only
`CanonicalExists` and `ProductDuality` over each of the four parameter
fields. [PD7](Surfaces/Eff/CurveAmple.lean) proves `ProductDuality` over
every field. Thus `diagonal_witnesses_of_canonical` uses only the four
canonical existence assumptions. The earlier interfaces below record
alternative proofs.

[DiagonalInputs](Surfaces/Eff/DiagonalExample.lean#L125) requires only
[DiagonalDuality](Surfaces/Eff/DiagonalDuality.lean#L61) over each of the
four parameter fields. Its five components are finite frame duality,
compatibility of frame actions with restriction and exterior products,
the [local determinant formula](Surfaces/Eff/FixedAdjunction.lean) for
the dualizing fiber at a fixed point of a binary hypersurface, product
duality and existence of canonical lines on regular surfaces.

[Scaling.chart_symbol](Surfaces/Eff/FixedAdjunction.lean#L106) proves
weight one for the explicit hypersurface adjunction symbol over arbitrary
test schemes. [SymbolFiber](Surfaces/Eff/SymbolFiber.lean) constructs
the identification of frames after choosing a generator on the dualizing
fiber. [fixedAdjunction_iff](Surfaces/Eff/FixedAdjunction.lean#L83) proves
that equivariance of this identification is equivalent to the existing
fixed-point hypothesis. The [finite duality interface](Surfaces/Eff/SplitDuality.lean)
specifies changes of split charts preserving a Frobenius functional.
[FD2](FINITE_DUALITY.md#fd2-base-change-for-coextension) proves the
affine base change and counit laws.
[FD3](FINITE_DUALITY.md#fd3-global-adjunction) proves the adjunction on
quasi-coherent sheaves for affine maps to quasi-compact separated targets.
For finite maps in this setting over a locally Noetherian target,
[coherence](Surfaces/Eff/FiniteCoherence.lean#L68) follows from the
[chart isomorphism](Surfaces/Eff/FiniteRestriction.lean#L130).
[FD4](FINITE_DUALITY.md#fd4-canonical-trace-and-base-change) constructs
the unique trace-normalized comparison, proves the counit square under
base change and verifies trace preservation through the direct image.
[FD5](FINITE_DUALITY.md#fd5-fixed-base-dual-action) proves the fixed-base
action on coextension. [FD6](FINITE_DUALITY.md#fd6-canonical-frames-on-finite-torsors)
constructs `PairingFrames` for the induced action of a finite torsor.
[FD7](FINITE_DUALITY.md#fd7-moving-base-on-the-binary-models) compares
the binary Čech action with the hypersurface symbol on affine tests.
The alternative [DiagonalProductInputs](Surfaces/Eff/DiagonalExample.lean#L131)
requires canonical existence, product duality and the exterior product
law for the constructed actions in each row. It supplies no general
action on dualizing lines.

[FD8](FINITE_DUALITY.md#fd8-exterior-products-and-top-cohomology)
proves [splitting for quasi-coherent modules](Surfaces/Eff/MuSplitting.lean)
on the relevant quotients, also in characteristics two and three.
[Model.chartProducts](Surfaces/Eff/ProductWitness.lean) constructs the
required nonzero class from [a product of overlap functions](Surfaces/Eff/ProductGrid.lean).
[Duality and exact constants](Surfaces/Eff/BoundaryWitness.lean) extend
the weight calculation to all classes. The exterior product comparison
therefore follows from product duality.

[Model.eigen_of_test](Surfaces/Eff/FixedAdjunction.lean#L114) isolates
the single test needed for the character of each model.

[DiagonalDuality.ofMonogenic](Surfaces/Eff/DiagonalDuality.lean#L72)
offers an alternative input. [MonogenicDuality](Surfaces/Eff/MonogenicComparison.lean#L110)
requires a comparison between generators of the linear dual of the
monogenic fiber and dualizing frames at the marked point, compatible
with scaling and transport along changes of coordinates. Lean derives
both the fixed-point law and equivariance from this comparison.
The comparison for arbitrary actions remains external. In particular, the
[top-coefficient functional](Surfaces/Eff/MonogenicDual.lean#L112)
is preserved by $y\mapsto b y$ with $b^r=1$ exactly when $b=1$.
The change law in `SplitDuality` therefore does not apply directly to
this functional for nontrivial dilations.

Lean constructs the four finite flat surjective isogenies over any
extension of the corresponding prime field. It proves the
[connected](Surfaces/Eff/ConnectedKernels.lean) and
[étale](Surfaces/Eff/EtaleKernels.lean) kernel identifications as
pullback squares of group schemes. The general point-count criterion
`CyclotomicIsogenies` is unused and remains unproved.

[Elliptic.top](Surfaces/Eff/EllipticDual.lean#L73) proves that the trivial
line on an elliptic curve carries a dualizing trace in degree one over any
field. It requires only the elliptic curve. [EffAudit](EffAudit.lean#L555)
checks this statement and the four kernel theorems. It constructs
`DiagonalDuality` from its five remaining inputs.

[diagonal_witnesses_unconditional](Surfaces/Eff/DiagonalCanonical.lean) supplies all
four `ExampleB` arguments of [the sharpness theorems](Surfaces/Eff/Optimal.lean).
[Upper](OrderFive/Upper.lean) proves duality on the covering surface.
[Descent](OrderFive/Descent.lean) gives a canonical line on the quotient,
and [Comparison](OrderFive/Comparison.lean) identifies it with `yOmega`.
The [lower bounds](OrderFive/Optimal.lean) `canonical_necessary_unconditional`
and `picard_necessary_unconditional` have no classification or duality hypotheses.
The least positive exponent results retain the upper-bound assumptions.
`canonical_least_of_upper` uses `UniformInputs`, and `picard_least_of_upper`
also uses `NoetherFormula` and `AlbaneseChange` over the indicated fields.

## Progress on degree-two excision

The [fiber product proof](Surfaces/Eff/ResolutionExcision.lean#L37) reduces
[ProperExcision](Surfaces/Eff/TraceExcision.lean#L34) to the existence of
auxiliary coherent sheaves upstairs. The existing resolution package retains its
excision field for compatibility. Lean fills it with
[`resolutionExcision`](Surfaces/Eff/RelativeSerre.lean#L54).

1. Lean proves [injectivity on $H^2$](Surfaces/Eff/ExceptionalSupport.lean#L148)
   of the unit $u:M\to\sigma_*\sigma^*M$. Its kernel and cokernel are
   supported on finitely many closed points. [Extension by zero](Surfaces/Eff/ExceptionalSupport.lean#L68)
   gives flasqueness, so the two long exact sequences give injectivity.
2. [ResolutionApproximation](Surfaces/Eff/ResolutionExcision.lean#L27)
   follows from relative Serre vanishing. For every coherent $G$ upstairs, it supplies
   a coherent $B$ and a map $e:B\to G$ invertible above $U$, with
   $H^1(\sigma^{-1}(V),B)=0$ for each affine open $V\subseteq Y$.
   Lean proves [compatibility with connecting maps](Surfaces/Eff/DirectImageEdge.lean#L89)
   and [injectivity in degree one](Surfaces/Eff/EdgeVanishing.lean#L39)
   without a vanishing assumption. The local vanishing then gives
   [injectivity in degree two](Surfaces/Eff/EdgeVanishing.lean#L76) of
   $H^2(Y,\sigma_*B)\to H^2(X,B)$. No flatness assumption on $\sigma$ is needed.
3. Apply step 2 with $G=\sigma^*M$. Lean takes the
   [fiber product](Surfaces/Eff/ExcisionSquare.lean#L51)
   $N=M\times_{\sigma_*\sigma^*M}\sigma_*B$ with projections $a,b$.
   The first projection is invertible on $U$. Naturality identifies the
   image of $H^2(b)x$ under the comparison with the image of $P_N x$
   under the adjoint of $b$. Thus $P_N x=0$ implies $H^2(b)x=0$. The
   fiber product identity gives $H^2(u)H^2(a)x=0$, so $H^2(a)x=0$.

Lean proves [relative Serre vanishing in degree one](Surfaces/Eff/RelativeSerre.lean#L25).
For an ample $L$ on the resolution and coherent $G$, a single exponent $n$
makes $P=G\otimes L^n$ have vanishing first cohomology above every affine open.

1. Choose a power of $L$ whose sections give a finite affine cover. Over
   [one affine chart downstairs](Surfaces/Eff/SerreChart.lean), the first
   cohomology of the structure sheaf is finite over the coordinate ring.
   On each affine nonvanishing locus Red's [supported-class lemma](Surfaces/Red/Models/Local/ChartExtension.lean#L80)
   yields a twist killing one class. [Iterating over generators](Surfaces/Eff/SerreShift.lean)
   kills the whole module while preserving sections on that locus.
2. [Combine these maps](Surfaces/Eff/SerrePowers.lean) into an epimorphism
   from a finite free sheaf onto a common high power. The dimension bound
   below makes its map on first cohomology surjective. That map is zero,
   so the target vanishes. [Global generation](Surfaces/Eff/SerreGeneration.lean)
   and the same dimension bound extend the result to coherent twists.
3. Take one sufficiently large exponent for a finite affine cover of the base.
   [Quasi-coherence of the first higher direct image](Surfaces/Eff/SerreCover.lean)
   gives vanishing on all affine opens for that exponent.

Lean proves [relative vanishing](Surfaces/Eff/ResolutionDimension.lean#L97)
$H^q(\sigma^{-1}(V),K)=0$ for every affine open $V$, every quasi-coherent
$K$ on its preimage and every $q\geq 2$. The proof uses
[Red's two additional affine opens](Surfaces/Red/Duality/SurfaceTrace.lean#L30)
to cover the complement of $\sigma^{-1}(U)$. Properness makes the image
of the complement of their union closed. Outside this image the two charts
suffice, and on $U$ the map is an isomorphism. Refining this cover of $V$
by principal opens allows Mayer–Vietoris on each preimage. Localization
of cohomology then gives vanishing over all of $V$.

Set $B=P\otimes\sigma^*(\sigma_*L^{-n})$. The
[evaluation map](Surfaces/Eff/ResolutionEvaluation.lean) cancels the twists
on the isomorphism locus. On each affine $V$, take a finite free cover of
$\sigma_*L^{-n}|_V$. Pullback and tensoring give a surjection from a finite
sum of copies of $P$ onto $B$ over $\sigma^{-1}(V)$. The dimension bound kills
$H^2$ of its kernel, so relative Serre vanishing gives
[vanishing of $H^1$ for $B$](Surfaces/Eff/ResolutionVanishing.lean).

## Reproduction and next checks

The [December 29 milestone 2 audit](EFF_STATUS.md#audit) passed for 8,233 declarations in 835 Eff and normality modules in the working tree.
The order-five audit passed for 7,044 declarations in 114 example and comparison modules.
These counts include generated declarations.

From this directory run the [build and audit commands](README.md#building-and-checking).
The Eff audit checks the strict theorems. The separate order-five audit
also checks the example libraries imported from the parent project.
The [Red assumption register](ASSUMPTIONS.md) pertains to another theorem.
The earlier [caseC_large](Surfaces/Eff/CaseCLarge.lean) uses the local
[large_integral](Surfaces/Eff/Separable.lean#L128) proof twice through
the surface and its twisted cover. Its type does not take the Red theorem
or its projective-line bundle package.

The local library search covered mathlib and TauCeti's algebraic geometry
files, including TauCeti's line-bundle and Weil-divisor Serre duality and
pointed Albanese modules. Eff extends line bundle duality to a single trace
on all finitely presented modules for the curves above. The pointed
Albanese API requires an origin. I did not locate a direct implementation
of the all-fields surface resolution or geometric
Néron–Severi finiteness interfaces. This is a search result, not a proof of absence.
