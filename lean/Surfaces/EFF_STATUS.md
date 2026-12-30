# Effective nonvanishing in Lean

The entry point is [Surfaces.Eff](Surfaces/Eff.lean). The public definitions
in [Statements](Surfaces/Eff/Statements.lean) use the same scheme, canonical
sheaf, and degree tests as [Red](Surfaces/Red/Statements.lean). The
[plan](EFF_PLAN.md) gives the manuscript targets. Each conditional result
takes its mathematical inputs as arguments. A structure whose fields are
such inputs is a conjunction of hypotheses.

The [strict assumption audit](EFF_ASSUMPTIONS.md) separates classical inputs
from comparisons that still need justification. [Strict.main_of_points and Strict.nef_of_two](Surfaces/Eff/StrictInputs.lean)
give characteristic-dependent sufficient hypotheses for Theorems 1.1 and 1.5.
In particular the nef theorem needs neither smooth surface classification
nor a smooth rational curve input.

## Public results

**Case C in odd characteristic.** [`caseC_odd`](Surfaces/Eff/CaseCOdd.lean#L90)
proves Eff 1.1(C) with the manuscript hypotheses for all odd primes.
[`line_power_odd`](Surfaces/Eff/CaseCOdd.lean#L74) gives the power bound
for any numerically trivial line. At five and above the
[power bound](Surfaces/Eff/CaseCFive.lean#L85) and at seven and above
[triviality](Surfaces/Eff/CaseCFive.lean#L164) omit the Albanese condition.
[Resolution of the specific covers](Surfaces/Eff/OddCoverResolution.lean)
uses double point descent in odd characteristic. [The positive endpoint](Surfaces/Eff/OddIndex.lean)
and [the ruling](Surfaces/Eff/OddCoverRuling.lean) then require no general
resolution theorem. In the flat case the modification is an isomorphism,
so trivial Albanese transfers without point elimination. The older
conditional interfaces below remain available.

* [`canonicalExists`](Surfaces/Eff/CanonicalExists.lean) proves canonical existence
  unconditionally for `RegularSurface` over any field. [Red 1.2](Surfaces/Eff/BranchTermination.lean)
  is proved unconditionally for the entire anti-nef case in characteristic $p\ge7$.

* [`main_theorem`](Surfaces/Eff/Main.lean) proves all three cases of
  [the main theorem](../../papers/eff/main.tex#L139) from `MainInputs p`.
  Its only hypothesis about the characteristic is primality. The exact
  field of constants, regularity and numerical hypotheses appear in
  `MainTheorem k X p`.
* [`uniform_bound`](Surfaces/Eff/Main.lean) proves $60K_X\sim0$ and
  $12K_X\sim0$ for $p\ne5$, including the case of a larger constant field.
  Use `uniform_positive` with the same inputs as the main theorem.
  `uniform_zero` needs only smooth classification
  over the algebraic closures of finite extensions of the ground field.
* [`caseC` and `nef_bound`](Surfaces/Eff/CaseC.lean) apply to arbitrary
  numerically trivial lines. Both take the same `NonnormalInputs` package.
  Lean constructs the dualizing line needed on the ruling base.
  The [strict form of Theorem 1.5](Surfaces/Eff/StrictInputs.lean#L86)
  uses only surface geometry for every odd prime.
* [`picard_bound`](Surfaces/Eff/Picard.lean) gives the possible orders
  $1,2$ (also $p$ when $p=3,5$) and kills every such line by $30$ in
  all characteristics under the trivial Albanese hypothesis. It adds
  Noether's formula and Albanese base change. In the geometrically normal
  case `normal_card` bounds the whole group by two. In characteristic
  zero Lean proves the canonical base change used over the algebraic closure.
* [`Twist.twisted_cover`](Surfaces/Eff/TwistedCover.lean) works in arbitrary
  dimension. It takes no additional classical results as parameters.
* [`albanese_structure`](Surfaces/Eff/AlbaneseStructure.lean) proves
  [the fibration and both dimension clauses](../../papers/eff/main.tex#L177)
  for a given Albanese map over a separably closed field. It uses
  `MainInputs p`, `AlbaneseInputs p` and `IrregularClassification` over
  the algebraic closure. The [diagonal quotient](Surfaces/Eff/TorsionQuotient.lean)
  specifies a finite flat torsor and an action on all scheme-valued points.
* [`canonical_character_descent_independent`](Surfaces/Eff/TorsorIndependence.lean)
  proves [Lemma 8.1](../../papers/eff/main.tex#L2426) in arbitrary dimension
  for finite $n=\operatorname{ord}(K_Y)$, using the torsor comparison of FD6.
  It gives $\operatorname{ord}(K_X)=n\operatorname{ord}(\chi)$.
  [`canonical_character_descent`](Surfaces/Eff/CanonicalCharacter.lean)
  retains the original statement for $n=1$.
* [`example_8_4_unconditional`](Surfaces/Eff/DiagonalCanonical.lean) constructs the four
  [diagonal quotients](../../papers/eff/main.tex#L2509) without external hypotheses.
  Their canonical orders are $4,3$ in characteristic two and $2,3$ in
  characteristic three. With the corresponding upper bounds,
  `diagonal_exponents_of_surface_inputs` gives the least Case B exponents $12,6$.
  [`canonical_least_of_upper`](OrderFive/Optimal.lean) combines these examples
  with the order-five example and the uniform upper bound to give $60$.
* [`order_five_unconditional`](OrderFive.lean) exhibits the surface over
  $\mathbf F_5(s_1,s_2)$ with canonical order five and trivial Albanese.
  The [example audit](OrderFiveAudit.lean) checks the full statement.
* [`picard_least_of_upper`](OrderFive/Optimal.lean) gives the least positive
  uniform Picard exponent $30$ in universe zero using the upper bound above.
  Both lower bounds, $30$ and $60$, are unconditional.

`MainInputs p` consists of [`SurfaceInputs p`](Surfaces/Eff/PositiveAlbanese.lean),
the Abel map in genus at least two when $p=2$, elimination of indeterminacy by point
blowups over the source fields, and the three facts `SmoothClassification`,
`RuledClassification` and `RationalEuler` on smooth surfaces over algebraic
closures. The first three groups of hypotheses form
[`NonnormalInputs p`](Surfaces/Eff/CaseC.lean). The proof constructs
the inputs for case A using resolution, canonical existence and excision. Lean proves the latter two.
None of the theorems requires a separate assumption of the conclusion of
Red, Theorem 1.2.

## December revision of the proof

The comparison below concerns the [December 28 paper](../../papers/eff/main.tex)
at `a8ca400`. The hypotheses of each proof matter separately from the
hypotheses of the final bounds.

### Height of the second cover

[Proposition 3.8(2)](../../papers/eff/main.tex#L1291) is formalized for a
resolved surface change, a modification to a regular model $Z$ with
effective discrepancy and an `AlphaCover`. The latter records the
[generic equation and local order bounds](Surfaces/Eff/AlphaClass.lean#L30)
and a [power basis for the extension](Surfaces/Eff/AlphaCover.lean#L49).
For $\mathcal L=\mathcal O_Z(jK_Z-D)$ the order bounds on the root
equation use the opposite divisor $j(-K_Z)+D$.

1. [`AlphaClass.drop_effective`](Surfaces/Eff/CanonicalTorsorHeight.lean#L22)
   retains the same equation and weakens its bounds by $pD$ for $D\ge0$.
   [`canonical_root`](Surfaces/Eff/CanonicalRoot.lean#L64) then puts its
   right-hand side in $K(X)$ for every $j>0$.
2. [`canonical_torsor_height`](Surfaces/Eff/CanonicalTorsorHeight.lean#L41)
   constructs the embedding $K(X)\to K(Z)$ using the inverse function-field
   isomorphism of the modification. The composite to the field of the
   cover has height one. The proof checks $p$th powers of coefficients
   and of the generator and uses [adjoin induction](Surfaces/Eff/RootDescent.lean#L24).
3. [`via_canonical_effective`](Surfaces/Eff/CanonicalTorsorHeight.lean#L71)
   descends a line $L$ with $L^p=1$ when the corresponding line on $Z$
   pulls back trivially. [`via_twist`](Surfaces/Eff/RulingRoot.lean#L33)
   specializes this to $j=1$ in the ruling branch of [6.1](../../papers/eff/main.tex#L2005).
   In characteristic two the exponent is two.

Open work for the full proposition includes arbitrary dimension, an arbitrary
regular birational model, passage from the paper's torsor to the local root
data, and the plurigenus alternative 3.8(1). In particular, the extension
of the determinant section and the finite-duality bound on $P_{pj}$ in
[the revised proof](../../papers/eff/main.tex#L1346) are separate obligations.

### Relative intersection and the ruling

| Manuscript | Verified scope and remaining hypotheses |
| --- | --- |
| [3.13](../../papers/eff/main.tex#L1452) | Lean uses an alternative construction. [`cover_of_relative_positive`](Surfaces/Eff/RuledEquality.lean#L85) takes positive relative intersection, a nontrivial numerically trivial line, a canonical model, the base dualizing data, nefness and surface geometry. It gives $p=2$ and a normalized additive cover killing every numerically trivial line. It uses [`alternative`](Surfaces/Eff/RuledTwist.lean#L37). The general nonsmooth-conic construction, the prescribed relative twist, the Stein factor Euler identity and the vanishing on the Stein factor remain open. |
| [3.14](../../papers/eff/main.tex#L1509) | [`relative_intersection`](Surfaces/Eff/RuledEquality.lean#L64) proves the intersection identity, nonnegativity and the exact equality criterion for a negative ruling with nef anticanonical class and positive base genus. Supply the base dualizing line and a divisor representing its pullback. The implication from strict positivity to nonsmoothness and geometric genus zero remains open. |
| [3.15](../../papers/eff/main.tex#L1539) | [`ruled_equality`](Surfaces/Eff/RuledEquality.lean#L42) assumes a split boundary, a chain preserving fiber degrees, relative minimality and Serre theory at the endpoint. It derives anti-nefness of the canonical class. If $K_Z^2=0$, the composite is an isomorphism, $V=0$, $H^2=0$ and every divisor orthogonal to $K_Z$ has square zero. [`ruling_down`](Surfaces/Eff/RulingStep.lean#L86) supplies the degree comparison for a vertical step. Constructing such a chain from an arbitrary manuscript MMP remains separate. |
| [6.2](../../papers/eff/main.tex#L2236) | [`nef_of_two`](Surfaces/Eff/StrictInputs.lean#L86) still uses surface geometry in the numerically nontrivial branch. In this branch [`nef_bound`](Surfaces/Eff/RuledTwist.lean#L63) descends through a single cover of the endpoint. |

### Horizontal components in Case B

[Step 1 of Proposition 5.1](../../papers/eff/main.tex#L1918) can be checked
without the second fibration. [`caseB_component`](Surfaces/Eff/CaseBComponent.lean#L28)
assumes a resolved change and a negative ruling. It selects a horizontal
prime of the strict boundary and retains its multiplicity $m$ and degree
$d$. [`RulingExponent`](Surfaces/Eff/RulingBound.lean#L74) is applied to
$\omega_X^p$ on the original surface. Reading the four alternatives gives
the [four bounds](EFF_PLAN.md#case-b-and-the-albanese-morphism).

The [component proof](Surfaces/Eff/RulingBound.lean#L94) uses the norm
for coefficient one, including the bisection. Only coefficient two in
$(p-1)\mathfrak C$ calls [the isolated section argument](Surfaces/Eff/RulingBound.lean#L83).
It supplies the genus, square zero and separation used by
[`section_powers`](Surfaces/Eff/CaseB.lean#L78). In particular, the
[normal-bundle alternative](../../papers/eff/main.tex#L1756) is used
only for degree one. These local conditions suffice for the exponent.
The full simultaneous assertions of [5.2](../../papers/eff/main.tex#L1697)
about all components and the original model have not been established here.

For [Step 2](../../papers/eff/main.tex#L1937), compare the
[transverse pencil](Surfaces/Eff/TransversePencil.lean#L50),
[second fibration](Surfaces/Eff/SecondFibration.lean#L60) and
[quotient](Surfaces/Eff/AlbaneseCurve.lean#L41). The geometrically normal
branch uses [its own pencil](Surfaces/Eff/AlbaneseStructure.lean#L35).
[Theorem 1.4](Surfaces/Eff/AlbaneseStructure.lean#L57) requires a given
Albanese map, `MainInputs`, `AlbaneseInputs` and irregular classification.
The exponent proof [`caseB`](Surfaces/Eff/CaseB.lean#L105) uses
`SurfaceInputs` independently of the quotient.

## Checked results

| Lean result | Scope |
| --- | --- |
| [`PointBlowup.rational`](Surfaces/Eff/PointBlowup.lean#L54) | After any algebraically closed field extension, the blowup remains a contraction. Every nontrivial fiber is the image of a projective line. The proof allows inseparable residue fields. |
| [`BlowupTower.geometric`](Surfaces/Eff/BlowupTower.lean#L48) | A sequence of point blowups over the source field gives a geometric tower by pulling back one step at a time. |
| [`norm_descent`, `height_descent`](Surfaces/Eff/Descent.lean) | Proper dominant maps of integral schemes with normal target. A trivial pullback gives an exponent equal to the field degree or the exponent of the power containment on function fields. |
| [`Root.factor`, `Root.alb`, `Root.descend`](Surfaces/Eff/Root.lean) | The normalized Frobenius change, comparison of both Albanese dimensions given the universal maps, and the exponent on descent. These results allow infinite imperfection degree. |
| [`spreadModification`](Surfaces/Eff/Spread.lean) and [`NumTrivial.over`](Surfaces/Eff/Numerical.lean) | Descend a modification to a finite stage. Pull numerical triviality along a morphism over an algebraic extension. |
| [`correction_effective`](Surfaces/Eff/Discrepancy.lean) | A signed exceptional correction on a minimal resolution has nonnegative coefficients. No class group assumption on the target. |
| [`rational_or_crepant`](Surfaces/Eff/Dichotomy.lean) | Rules out a positive-genus ruling by adjunction on a fiber avoiding the correction. Uses the ruled part of smooth classification and constancy along exceptional fibers. |
| [`caseA`](Surfaces/Eff/CaseA.lean) | Conditional proof of the geometrically normal case in every characteristic. |
| [`canonical_unique`](Surfaces/Eff/CanonicalUnique.lean#L59) | A trace representing the cohomology dual determines the canonical line up to isomorphism. The isomorphism is unique for fixed traces. |
| [`canonicalBaseChange`](Surfaces/Eff/CanonicalChange.lean#L113) | For every field extension, extend a given canonical trace by flat base change. Duality on pulled-back lines extends to arbitrary coherent sheaves by presentations using negative powers of one ample bundle. The geometric surface may be nonreduced. |
| [`casePerfect`](Surfaces/Eff/CaseA.lean) | The perfect-field case including characteristic zero needs only smooth classification. |
| [`normal_alternatives`, `normal_picard`](Surfaces/Eff/CaseA.lean) | With trivial Albanese in case A, every numerically trivial line is trivial or canonical, and has square one. |
| [`finite_cover`](Surfaces/Eff/HeightCover.lean) | From failure of geometric normality, construct a finite universal homeomorphism of height one, with exact constants, a canonical Weil divisor formula, the local determinant and, in the geometrically nonreduced case, a nonzero moving part. |
| [`resolved_change`](Surfaces/Eff/ResolvedChange.lean) | Produce a minimal resolution and a nonnegative exceptional error for the strict transform of the boundary. |
| [`steinFactorization` and `steinCurve`](Surfaces/Eff/SteinProof.lean) | Relative normalization gives the finite factor and the structure-sheaf isomorphism. [Connectedness of closed fibers](Surfaces/Eff/SteinConnected.lean) follows by Chow's lemma and Mayer–Vietoris. The ruling curve is normal and projective. |
| [`NegativeRuling.degree`, `NegativeRuling.descent`, `NegativeRuling.image`](Surfaces/Eff/NegativeRuling.lean) | For a contraction to a normal projective curve with connected closed fibers and negative canonical fiber degree, the degree equals $-2$, numerically trivial line bundles descend, and every horizontal component has the full image in a para-abelian target. |
| [`caseB_characteristic`, `caseB_exclusion`, `caseB_image`](Surfaces/Eff/AlbaneseImage.lean) | A nonconstant map in the geometrically nonnormal case forces $p=2,3$ and a curve image. A two-dimensional image forces geometric normality. |
| [`ParaAbelian.genus_one_smooth`](Surfaces/Eff/SmoothSection.lean) | A proper integral curve of genus one with exact constants mapping nontrivially to a para-abelian variety is smooth. This includes degree-one horizontal curves with equality in the genus bound. |
| [`symbol_normal_power`](Surfaces/Eff/SymbolNormal.lean) | For an isolated genus-one section of square zero the normal line is killed by $m$ or $m+1$. The proof uses the Jacobian of pole order $m$. |
| [`caseB`](Surfaces/Eff/CaseB.lean) | The four horizontal configurations give the exponent twelve in characteristic two or six in characteristic three, conditional on [`SurfaceInputs`](Surfaces/Eff/PositiveAlbanese.lean). |
| [`surface_program`](Surfaces/Eff/SurfaceProgram.lean) | If the canonical class has negative intersection with a positive effective test divisor, construct a negative ruling or a sequence of point contractions ending with all prime squares positive and numerical rank one. |
| [`large_integral`](Surfaces/Eff/Separable.lean) | Geometric integrality in characteristic at least seven for a numerically trivial canonical class over an arbitrary field with exact constants. The argument eliminates the specialized resolution hypothesis of Red in this case. |
| [`PositiveEnd.picard`, `PositiveEnd.large_trivial`](Surfaces/Eff/PositivePicard.lean) | For a positive endpoint of the surface program, every numerically trivial line is killed by $p$ and is trivial for $p\ge5$. |
| [`ResolvedChange.positive_case`](Surfaces/Eff/PositiveCase.lean) | For a positive endpoint after the normalized change, the exponent on the original surface is $p$ in every positive characteristic. |
| [`caseC_large_power`](Surfaces/Eff/LargePicard.lean) | For $K_X\equiv0$, geometric nonnormality and $p\ge5$, every numerically trivial line is killed by $p$. Its pullback to the finite normalized change is trivial. |
| [`caseC_power`](Surfaces/Eff/Power.lean) | For $K_X\equiv0$, geometric nonnormality and trivial Albanese, every numerically trivial line is killed by $p$ in arbitrary positive characteristic. No restriction on the imperfection degree. |
| [`caseC_large`](Surfaces/Eff/CaseCLarge.lean) | For $K_X\equiv0$, geometric nonnormality and $p\ge7$, every numerically trivial line is trivial, without an Albanese hypothesis. |
| [`nef_nontrivial`](Surfaces/Eff/NefNontrivial.lean) | For $-K_X$ nef with $K_X\not\equiv0$ and trivial Albanese, every numerically trivial line is killed by $p$ and is trivial for $p\ge5$. |
| [`uniform_of_main`](Surfaces/Eff/Constants.lean) | Reduction of the uniform statement to fields of exact constants, including the characteristic-zero branch. The reduction proves the change of constants even for inseparable extensions. |

### Two details of the normal proof

For a modification of the geometric fiber, [finite-stage descent](Surfaces/Eff/FieldLimit.lean)
uses TauCeti's limit theorem. A common power of Frobenius moves its finite
set of coefficients into a finite separable extension. Resolve the rational
lift from that regular surface. [The height argument](Surfaces/Eff/Height.lean)
proves directly that maps to targets without rational curves factor through
the resolution map on points. This is the consequence of rationality of
exceptional fibers used in both proofs. [Descent](Surfaces/Eff/NormalResolution.lean)
then gives a morphism when needed for the Albanese.

For the order bound, apply [Riemann–Roch and duality](Surfaces/Eff/Euler.lean)
on the resolution. Write the pulled-back canonical class as $K_S+E$ with
$E$ effective. If $L$ is numerically trivial and $K_S-L$ has an effective
representative $D$, then $D+E$ is effective and numerically trivial. Hence
$D=E=0$. This avoids an Euler-characteristic comparison on the singular surface.

## Inputs for the normal case

The full types are in [NormalInputs](Surfaces/Eff/NormalInputs.lean),
[Height](Surfaces/Eff/Height.lean) and [CaseA](Surfaces/Eff/CaseA.lean).
In this table $K$ is an algebraic closure of $k$ in the same Lean universe.
Each link identifies the theorem used or its place in the manuscript.

| Argument | Scope and use |
| --- | --- |
| `ResolutionExists K` | Projective resolution of an integral normal projective surface over $K$, [Stacks, Theorem 54.14.5](https://stacks.math.columbia.edu/tag/0BGJ). Used by `normal_resolution`. Minimality is then obtained from Red. |
| [`PointElimination`](Surfaces/Eff/BlowupTower.lean#L67) | Resolve the rational lift on the original regular surface by point blowups, as in [Stacks, Lemma 54.4.3](https://stacks.math.columbia.edu/tag/0BFS). Lean [derives `Elimination K`](Surfaces/Eff/BlowupTower.lean#L75), including the geometric tower used in `height_exceptional`. |
| `CanonicalExists K` | Lean constructs a dualizing line on a regular projective surface. Used by `normal_resolution`. See the [finite projection and plane duality](CANONICAL_EXISTENCE.md) and the [duality comparison references](../SurfaceLib/Canonical/README.md). |
| `CanonicalRestriction K` | On a modification of a normal projective surface with invertible dualizing sheaf, the canonical lines agree on the isomorphism locus. The ratio gives a signed exceptional divisor, as in the [canonical comparison](../../papers/eff/main.tex#L1576). Used by `normal_resolution`. Lean [proves the comparison](Surfaces/Eff/RelativeSerre.lean#L57) via open duality and Weil restriction. |
| `RuledClassification K` | Smooth projective surfaces with negative canonical intersection against an ample divisor are rational or admit a ruling over a curve without rational curves. The latter has infinitely many genus-zero fibers of square zero. Used by `rational_or_crepant`, compare the [MMP step](../../papers/eff/main.tex#L1579). |
| `SmoothClassification K` | The exponent twelve for a smooth projective surface over $K$ with numerically trivial canonical line. Used by `caseA` and `casePerfect`, [Bombieri–Mumford II and III, as cited in eff](../../papers/eff/main.tex#L1598). |
| `RationalEuler K` | The structure sheaf has Euler characteristic one on a smooth rational projective surface. Lean uses this in `rational_trivial` and `normal_picard` to handle the [rational case of Corollary 1.6](../../papers/eff/main.tex#L219). |
| `NoetherFormula K` | Noether's formula for smooth projective surfaces with trivial Albanese, with the nonnegative second Betti number left existential. Used by `noether_positive`, [eff, proof of Corollary 1.6](../../papers/eff/main.tex#L222). |
| `AlbaneseChange k K` | The trivial-Albanese specialization for proper geometrically integral schemes with exact constants. Used by `normal_picard`, [Achter–Casalaina-Martin–Vial, preprint Theorem 2.2](https://arxiv.org/pdf/2210.05017#page=12). |

The first four arguments form [`ResolutionInputs`](Surfaces/Eff/NormalResolution.lean).
The order calculation uses the last two arguments and does not require the
smooth exponent. The library search covered mathlib and TauCeti's algebraic
geometry modules and the Red library in this checkout. Red proves
Castelnuovo contraction, Riemann–Roch, the use of top-degree duality, and
minimality given a resolution. TauCeti supplies proper birational geometry,
limits, base change of degrees, and rational-curve rigidity for abelian
varieties. The searches for surface resolution, canonical duality and
classification found no proof of the listed general inputs with these types.
The pointed Albanese API alone does not supply the unpointed base-change theorem.

## The nonnormal case

### The finite witness and the ruling

[Geometric normality](Surfaces/Inseparable/Normality/Scheme.lean#L70) follows from
normality after adjoining all $p$th roots. The [direct proof](NORMALITY.md)
works for schemes over arbitrary fields of positive characteristic.
[Eff.rootNormality](Surfaces/Eff/FiniteWitness.lean#L40) specializes it to
the finite-type statement of [Tanaka, Proposition 2.10(3)](https://arxiv.org/pdf/1903.10113#page=11).
Both the surface argument and the [curve argument](Surfaces/Eff/CurveWitness.lean)
now apply this theorem directly.

[FiniteWitness](Surfaces/Eff/FiniteWitness.lean) finds a finite extension
inside the height-one change. In the geometrically reduced case it spreads
the finite normalization and descends finiteness by faithful flatness.
In the nonreduced case Red detects a nilpotent using finitely many constants.
The [divisor calculation](Surfaces/Eff/WitnessFormula.lean) uses Red's
finite duality and the highest nonzero product in the diagonal ideal.
In the reduced case vanishing of the boundary would force the normalization
to be an isomorphism. The proof first recovers local generators at prime
divisors and then [extends the coordinates](Surfaces/Eff/CoordinateExtension.lean)
over closed points by normality. The argument allows infinite imperfection degree.

For the ruling, [Riemann–Roch](Surfaces/Eff/FiberCanonical.lean) and
[parity over the residue field](Surfaces/Eff/FiberParity.lean) give degree
$-2$. Twisting by a pullback from the base gives a vertical representative.
The [intersection calculation](Surfaces/Eff/FiberMultiple.lean) shows that
the part on each closed fiber is an integral multiple of that fiber.
[VerticalDescent](Surfaces/Eff/VerticalDescent.lean) then descends the
line bundle, including in the absence of a section.

The proof of the characteristic restriction works directly on the resolution.
Every exceptional curve is vertical because the para-abelian image of a
horizontal curve is nonconstant. The total degree of the corrected boundary
is two. For a component with coefficient two, comparing the exceptional
error to the [total transform](Surfaces/Eff/PrimeTransform.lean) of the
downstairs prime proves [square zero and disjointness](Surfaces/Eff/Horizontal.lean).
To prove smoothness of the section, normalize the genus-one curve after
each [simple extension](Surfaces/Eff/SimpleExtension.lean). A nonconstant map
prevents genus drop. Its normalization still has the same constants since
their degree divides the genus. [Induction on the field degree](Surfaces/Eff/CurveExtension.lean)
and the finite witness for nonreducedness suffice to pass to an algebraic closure.

### The normal line

The [Jacobian](Surfaces/Eff/Jacobian.lean) of a tuple is the determinant
of its differentials measured in a rational basis. Its $(p-1)$st power
is the factor by which the highest diagonal product changes. The boundary
coefficient gives the largest possible pole order of this determinant
on regular tuples. [Transport to the resolution](Surfaces/Eff/JacobianTransform.lean)
preserves that calculation at every nonexceptional prime.

For an isolated section $T$ with multiplicity $m$, multiply the determinant
by $t^m$ for a local equation $t$ of $T$. Its residue is a nonzero alternating
derivation in the entries. The ruling retracts onto $T$. Choose a tuple
with the [fewest entries](Surfaces/Eff/ResidueSymbol.lean) outside the
constants and $t$. There is at most one occurrence of $t$ and at most
one remaining curve derivative. A [global differential](Surfaces/Eff/CurveDerivative.lean)
trivializes the differential line of $T$. At each point some regular
function has unit derivative in that trivialization. The local coefficients
therefore transform by the $m$th or $(m+1)$st power of the local change of
parameter. [Regularity](Surfaces/Eff/JacobianPole.lean) at closed points and
[gluing](Surfaces/Eff/NormalPower.lean) give a nonzero section of the
corresponding power of the normal line. Degree zero concludes the proof.

The separate [exterior-power argument](Surfaces/Eff/Flags.lean) proves
[`normal_bundle`](Surfaces/Eff/NormalBundle.lean) from the tangent map and
the exterior-power sequence for a filtration step with invertible quotient.
Neither of these two arguments to `normal_bundle` occurs among the inputs
of `caseB`.

### Inputs and remaining reductions

| Argument | Scope and use |
| --- | --- |
| [`ResolutionTheory F`](Surfaces/Eff/BoundaryResolution.lean) | Projective resolution alone [suffices](Surfaces/Eff/CanonicalExists.lean). Lean proves canonical existence and degree-two excision. Used by `BoundaryFormula.resolve`. |
| [`SurfaceInputs p`](Surfaces/Eff/PositiveAlbanese.lean) | For each field in characteristic $p$, assume `SurfaceGeometry` below. Over algebraically closed fields only, use the existence of a genus-zero prime on a smooth projective surface of negative Kodaira dimension. This is a consequence of the ruled-surface classification. |

Lean proves coherence of [Weil divisor sheaves](Surfaces/Eff/WeilCoherence.lean#L138)
and [direct images from the resolution](Surfaces/Eff/CoherentImage.lean#L43).
The [trace comparison](Surfaces/Eff/TraceExcision.lean#L94) constructs the
map $\sigma_*\Omega\to\mathcal O_Y(D)$. Degree-two excision supplies
coefficient maps invertible on the common open that kill the kernel of
cohomological pullback. This gives surjectivity there.
[Injectivity](Surfaces/Eff/WeilInjection.lean#L29) follows from the common
function field. Together these prove
[OpenDuality](Surfaces/Eff/TraceExcision.lean#L129) and hence
[ResolutionTheory.restrict](Surfaces/Eff/BoundaryResolution.lean#L46).
The sheaf isomorphism gives [compatible maps on sections](Surfaces/Eff/OpenComparison.lean#L61).
Red supplies the isomorphism near every codimension-one point of the target.
[Comparing orders](Surfaces/Eff/StrictOrders.lean#L143) there gives a single
rational function whose principal divisor corrects all strict-transform
coefficients. [OpenDuality.weil](Surfaces/Eff/CanonicalOpen.lean#L59) checks
that this correction preserves the canonical line. The argument leaves the
exceptional coefficients unrestricted.

[Degree-two excision](Surfaces/Eff/ResolutionExcision.lean#L37) now follows
from an auxiliary sheaf with vanishing first cohomology above affine opens.
Lean proves [injectivity for the unit](Surfaces/Eff/ExceptionalSupport.lean#L148),
[the direct image comparison in degree two](Surfaces/Eff/EdgeVanishing.lean#L76),
and [the fiber product argument](Surfaces/Eff/ExcisionSquare.lean#L51).
Lean also [constructs the auxiliary sheaf](Surfaces/Eff/ResolutionTwist.lean)
using [relative Serre vanishing in degree one](Surfaces/Eff/RelativeSerre.lean#L25) and the
[relative cohomological dimension bound](Surfaces/Eff/ResolutionDimension.lean)
for quasi-coherent sheaves in every degree at least two. The
[assumption audit](EFF_ASSUMPTIONS.md#progress-on-degree-two-excision)
explains both proofs. [Surface resolution alone](Surfaces/Eff/CanonicalExists.lean)
supplies the full surface geometry package, including excision and Stein factorization.

### Running the surface program

[`NegativeTest.alternative`](Surfaces/Eff/NegativeCurve.lean) uses a divisor
orthogonal to the test divisor. If its square is negative, a
[Pell equation](Surfaces/Eff/PellDivisors.lean) supplies arbitrarily large
integral divisors with bounded nonpositive square. Riemann–Roch produces
an effective representative and a component of nonpositive square and
negative canonical degree. The equality case of the index theorem handles
the remaining possibility. On an endpoint with all prime squares positive,
this also gives the rank-one identity and negativity of the canonical class
on every curve.

In the negative-square case [contract the curve](Surfaces/Eff/BlowdownStep.lean)
and push the test to the new surface. The [chain length bound](Surfaces/Eff/SurfaceProgram.lean#L47)
decreases by one after each contraction. In the square-zero case
[lift a section](Surfaces/Eff/SquareZeroLift.lean) of a multiple, form a
[pencil](Surfaces/Eff/Pencil.lean) and use
[Stein factorization](Surfaces/Eff/SteinProof.lean). Lean
[constructs the contraction](Surfaces/Eff/SteinFactorization.lean#L101)
and proves the base is a normal projective curve over the original field.
The [ample line bundle](Surfaces/Eff/SteinFactorization.lean#L81) comes from
a finite map to the projective line. The remaining input in
[`SurfaceGeometry`](Surfaces/Eff/LargeCharacteristic.lean#L35) beyond
`ResolutionTheory` is a bound on the lengths of blowdown chains from each model.
The [relative program](Surfaces/Eff/RelativeProgram.lean) uses the same bound.
An [upper bound on reachable canonical squares](Surfaces/Eff/SurfaceProgram.lean#L82)
or [finitely many tests detecting negative squares](Surfaces/Eff/BlowdownBounds.lean#L27)
suffices. Red also gives bounds for models with a factorial affine chart and,
in odd characteristic, a reduction to finite degree-two étale cohomology.
The [general bound](Surfaces/Eff/BoundedBlowdowns.lean) is now proved
over every field by [logarithmic differentials](EFF_ASSUMPTIONS.md#bounded-blowdowns).

The classical [geometric Néron–Severi input](Surfaces/Eff/NeronSeveri.lean#L31)
still supplies a bound through Red's rank argument.
Lean proves that [degrees are invariant under algebraic equivalence](Surfaces/Eff/FamilyDegree.lean#L51)
and that the classes of ground-field divisors [map onto the image of the
integral intersection pairing](Surfaces/Eff/NeronSeveri.lean#L68).
This gives the finite generation needed for the rank bound.

[`SurfaceInputs.alternative`](Surfaces/Eff/NegativeAlternative.lean)
proves the negative ruling alternative used in case B. On the positive
endpoint any two curves meet. If a nonconstant map to a para-abelian
variety contracts a curve, an affine neighborhood of its image pulls back
to an open containing every codimension-one point. [Extension of regular
functions](Surfaces/Eff/PositiveImage.lean) contradicts nonconstancy.

On a resolution of a finite witness, every nonexceptional prime therefore
has [genus at least its weight](Surfaces/Eff/PrimeDegree.lean).
Minimality and the numerical alternative force every prime square to be
positive. Adjunction [rules out a nonzero boundary](Surfaces/Eff/EndpointTest.lean).
In the geometrically normal case, resolve over the algebraic closure
and use the genus-zero prime instead. Thus the positive endpoint has
trivial Albanese. This property [pulls back through each point
blowdown](Surfaces/Eff/BlowdownAlbanese.lean).

### Geometric integrality in characteristic at least seven

Suppose the surface is geometrically nonreduced. On the resolution of a
finite witness, [move the boundary](Surfaces/Eff/MovingResolution.lean)
and take the pole divisor of the ratio of two members. Its multiple by
$p-1$ is bounded by the corrected boundary. On a positive endpoint
adjunction bounds the multiplicity of every component by three.

On a ruling, the pole divisor is vertical and contains a
[whole fiber](Surfaces/Eff/MovingSection.lean) $G$. The degree-two
boundary must contain a double exceptional section. Push $G$ to the
normal model, multiply by $p$ to make it Cartier and pull back to get
$A$. [Negativity](Surfaces/Eff/ClearedFiber.lean) and
[adjunction on the section](Surfaces/Eff/HorizontalIndex.lean) force
fiber degree one for $A$. Over a separably closed field the degree $d$
of the closed point under $G$ is odd. Then $A^2=pd$ is odd and
$K\cdot A$ is even, contradicting
[adjunction parity](Surfaces/Eff/RulingObstruction.lean).

[`Extend.separable`](Surfaces/Eff/Separable.lean) proves regularity over
an algebraic separable extension by representing each germ at a finite
étale stage. The [descent argument](Surfaces/Eff/LargeCharacteristic.lean)
uses [canonical base change](Surfaces/Eff/CanonicalChange.lean#L113) to the separable closure. No geometric
normality test is needed for this proof.

### The positive endpoint in case C

For an index relation $-K \equiv nH+E$ with $H$ nef of positive
square and $E$ effective, a [ruling](Surfaces/Eff/RulingIndex.lean)
gives $n\le 2$. At $n=2$, Riemann–Roch on a twist by whole fibers
produces a degree-one horizontal prime. Applying the square inequality
to its difference from $H$ and adjunction to the prime proves
[triviality of all numerically trivial lines](Surfaces/Eff/IndexSection.lean).
The argument allows $H$ to have no sections.

On a positive endpoint, given an effective representative of $eH$
up to numerical equivalence, [adjunction](Surfaces/Eff/IndexBound.lean)
gives $n\le e+2$. Equality forces $E=0$, and the representative is a
single prime of weight $eH^2$. [Pushforward](Surfaces/Eff/IndexTransport.lean)
preserves both the relation and the effective multiple and can only
increase the square.

[Eventual vanishing](Surfaces/Eff/FirstVanishing.lean) of $H^1(-mH)$
uses a descending comparison of first cohomology and Serre vanishing
for a fixed ample bundle. A nontrivial numerically trivial line yields
a [last nonzero twist](Surfaces/Eff/Irregularity.lean) for $H=-K$.
[Riemann–Roch](Surfaces/Eff/CanonicalMultiple.lean) then supplies an
effective divisor in class $-(m+1)K$.

The [principal-parts criterion](Surfaces/Eff/RationalParts.lean) identifies
vanishing of $H^1$ with solvability of a system of inequalities on orders
of rational functions. Apply it to the last twist and its Frobenius
multiple to obtain a [non-power](Surfaces/Eff/AlphaClass.lean) $a$ with
regular local forms for $t^p=a$. [Normalization](Surfaces/Eff/NormalizeField.lean)
computes the function field from the integral closure on a dense affine.
[`LastTwist.cover`](Surfaces/Eff/AlphaCover.lean) gives a finite normal
height-one cover over its exact field of constants and a power basis
of degree $p$. This construction uses no input about additive torsors.

The [local calculation](Surfaces/Eff/AlphaLocal.lean) uses
$a=b^p+u^pv$ with $u$ a local equation of $H$. Replacing the root by
$(t-b)/u$ gives a regular generator of the extension of function fields
and changes the determinant order by the order of $u$.
[Finite duality](Surfaces/Eff/AlphaFormula.lean) identifies the canonical
class upstairs, up to an effective correction, with the pullback of
$K-(p-1)H$. After [resolution](Surfaces/Eff/AlphaResolution.lean) this
multiplies the numerical index for $H=-mK$ by $1+(p-1)m$.

[Repeating the index estimate](Surfaces/Eff/AlphaBound.lean) at equality
forces vanishing on the negative of the effective multiple. This gives
weight one, hence $e=H^2=1$ at equality. A second application to the
last nonzero canonical twist [forces vanishing](Surfaces/Eff/IndexVanishing.lean)
when $2\le n$ and $e\le n$. On the cover built from the last canonical
twist, the index is at least $m+1$, and the effective multiple has
$e=m+1$. The [Picard argument](Surfaces/Eff/PositivePicard.lean) therefore
trivializes every numerically trivial line on this cover. Already on the
original endpoint $1+(p-1)m\le m+3$ excludes irregularity for $p\ge5$.

It remains to control the composite of the normalized field change and
the root extension. The [derivative estimate](Surfaces/Eff/DerivativeOrder.lean)
applies to any right-hand side outside $k(X)$. Transported back over the
contractions, the [canonical comparison](Surfaces/Eff/RunDiscrepancy.lean)
and this estimate give a numerically trivial divisor dominating the
nonzero strict boundary away from the exceptional primes.
[Negativity](Surfaces/Eff/RootObstruction.lean) makes it effective everywhere,
a contradiction. Thus the right-hand side belongs to $k(X)$.
[Normalization in the common field](Surfaces/Eff/CommonCover.lean) and
[height descent](Surfaces/Eff/RootDescent.lean) give the single power $p$.
This avoids a separate classification of the irregular positive endpoints.

### Rulings in case C

An effective nonzero vertical divisor $V$ satisfies $(K+V)V<0$. The
[induction](Surfaces/Eff/VerticalCycle.lean) cuts off the coefficientwise
minimum with a fiber, allowing arbitrary multiplicities. Complementary
pieces of a numerically anticanonical divisor have the same adjunction
number. Therefore a bisection with nonzero vertical complement has genus
zero. In odd characteristic [trace](Surfaces/Eff/DegreeTrace.lean) then
forces $H^1(\mathcal O_B)=0$. The descended line is trivial by degree
and Riemann–Roch. For a nontrivial pullback, every horizontal boundary
component must consequently be a [section](Surfaces/Eff/OddRuling.lean).
Such a section cannot be exceptional, and the strict coefficient is a
multiple of $p-1$. This settles the power bound for $p\ge5$. The proof uses
only `SurfaceGeometry` over fields of characteristic $p$.

For the other characteristics, [the ruled reduction](Surfaces/Eff/RuledReduction.lean)
leaves a fixed bisection in characteristic two or a relatively minimal ruling
of genus one with $K^2=\chi(\mathcal O)=0$. With finite Frobenius we use
[the full field of first roots](Surfaces/Eff/FullResolution.lean). Trivial
Albanese on the resolution follows from [elimination](Surfaces/Eff/HeightAlbanese.lean)
and height one. The base of a ruling carrying a nontrivial line cannot be
smooth. In genus one the curve itself would be a para-abelian target.
Only the fixed bisection in characteristic two can require an Abel map
in higher genus. At a bad point, a [relation over the field of
powers](Surfaces/Eff/CurveRelations.lean) and a [bounded derivation](Surfaces/Eff/PoleData.lean)
give sections of the boundary. A combination of these sections is regular
at the fiber, although applying a linear functional to its coefficients
produces a pole.

* For a fixed bisection the [lower bound](Surfaces/Eff/BisectionLower.lean)
  on the Euler characteristic is two. A new constant on its normalization
  provides a quadratic coordinate. [Differentiating](Surfaces/Eff/BisectionUpper.lean)
  bounds its poles by a base divisor whose double fits in the vertical
  complement. The [degree comparison](Surfaces/Eff/NoFixedBisection.lean)
  contradicts the lower bound.
* On the remaining ruling, [interpolation](Surfaces/Eff/CurveInterpolation.lean)
  and the dimension of the space of sections after adding one fiber
  prove [saturation](Surfaces/Eff/FlatSaturation.lean). A basis of at most
  three sections stays independent at the generic point of the base.
  The coefficients in that basis have no pole at the bad point, giving
  the [contradiction](Surfaces/Eff/FlatExclusion.lean).

[`PowerInputs`](Surfaces/Eff/FinitePower.lean) adds to surface geometry
the elimination input above and, only when $p=2$,
[`HigherGenusAbel`](Surfaces/Eff/RulingAbel.lean#L27). For genus at least two,
the degree-one Picard torsor gives the desired target. See
[Milne, Jacobian Varieties, Proposition 2.3](https://www.jmilne.org/math/xnotes/JVs.pdf#page=7)
for the classical pointed map after extension of the field.

The passage to an arbitrary field is proved in Lean.
[Finite presentation descent](Surfaces/Eff/SpreadIdeals.lean) retains
finitely many closed subschemes. Include the prime components of divisors
representing the chosen line and an ample class, and the zero ideals of
sections giving a finite affine cover. [Descent of Cartier ideals and
affineness](Surfaces/Eff/SpreadLines.lean) recovers the ample class.
[Regularity, exact constants and the Albanese condition](Surfaces/Eff/SpreadSurface.lean)
descend as well. [Second differences of Euler characteristics](Surfaces/Eff/EulerDescent.lean)
detect numerical triviality. Serre duality identifies $K\equiv0$ with
$\chi(M^{-1})=\chi(M)$ for all lines $M$, so flat base change of cohomology
suffices for both tests.

### The nef case with nonzero canonical functional

The [vanishing argument](Surfaces/Eff/NefVanishing.lean) for a big nef
divisor and [canonical twists on a ruling](Surfaces/Eff/AlphaRuling.lean)
force characteristic two unless the [exceptional numerical
configuration](Surfaces/Eff/RuledTwist.lean) occurs. In that configuration
the base is a nonsmooth curve of genus one. [Height descent on its
normalization after field extension](Surfaces/Eff/CurvePower.lean) kills
every degree-zero line by $p$. This branch uses surface geometry alone.

To [exclude smoothness](Surfaces/Eff/RulingAbel.lean#L43), suppose the base
$B$ were smooth. Over the algebraic closure its function field still has
genus one. TauCeti produces nonsingular Weierstrass coordinates that
generate this field. [The resulting isomorphism](Surfaces/Eff/GenusOneAbel.lean)
of proper smooth curves identifies the geometric base with an elliptic
curve. Thus $B$ is para-abelian. The ruling itself is then a nonconstant map
to a para-abelian variety, contradicting trivial Albanese. The proof
chooses no rational point over the ground field.

[`genus_one_characteristic`](Surfaces/Eff/CurveCorrection.lean) proves
$p=2$ or $3$ directly. Take a finite height-one extension witnessing
nonnormality and let $N$ be the normalization. It has genus zero.
Write $d$ for the dimension of its constants over the original field.
[Curve duality](Surfaces/Eff/CurveTrace.lean) gives a trivial dualizing
line downstairs and canonical degree $-2d$ on $N$. The determinant
calculation for the height-one map makes the latter degree a multiple
of $p-1$ times a divisor degree on $N$. Since [every such degree is
divisible by $d$](Surfaces/Eff/CurveDivisibility.lean), $p-1$ divides
two. The argument also covers geometrically nonreduced curves.
The [trace construction](Surfaces/Eff/CurveTraceExistence.lean) uses the
ample class and exact constants of the ruling base. It adapts Red's proof
to extend a single trace from line bundles to finitely presented modules.
Finite adjunction transfers the trace to $N$ even when $d>1$.

### The twisted cover and the large-characteristic argument

Choose a [Cartier divisor and rational equation](Surfaces/Eff/TwistDatum.lean)
$L^{-1}=\mathcal O(D)$ and $\mathrm{div}(a)=pD$. Over $K=k(t)$, normalize
the base extension in the field obtained by adjoining a root $z^p=ta$.
On a trivializing open write $a=u^pr$ for a local equation $u$ and a
unit $r$. The [algebra calculation](Surfaces/Eff/TwistAlgebra.lean) eliminates
$t$ before localization. The [resulting charts](Surfaces/Eff/TwistScheme.lean)
are already integrally closed and are generated by $z/u$ with
$(z/u)^p=tr$. Realizing all charts in the same function field ensures
compatibility on overlaps. Regularity and equality of local dimensions
give flatness by miracle flatness. The finite map pulls back an ample line.

The [projection to weight zero](Surfaces/Eff/CyclicProjection.lean) gives a
perfect multiplication pairing on the chart rings in codimension one.
[Finite duality](Surfaces/Eff/TwistDuality.lean) transfers a trace pairing
in any degree. [Exact constants](Surfaces/Eff/TwistRegular.lean) follow
by taking divisors of the weight components of a global function. A
nonzero component of weight $0<i<p$ would trivialize $L^i$.

For a geometrically integral variety, a [normalized algebraic field
change](Surfaces/Eff/TwistSplit.lean) has function field $k(X)\otimes_k F$.
Triviality of the line there gives a root up to a constant. After extending
to an algebraic closure of $K$ the two roots have equal $p$th powers.
The [first coordinate of the power basis](Surfaces/Eff/CyclicNonreduced.lean)
separates them, proving geometric non-reducedness.

In [case C](Surfaces/Eff/CaseCLarge.lean) geometric integrality of $X$ follows
from `large_integral`. [Triviality on the normalized finite
change](Surfaces/Eff/LargeNormalization.lean) suffices for the obstruction.
The canonical class of the cover is killed by $p$ by pullback, so
`torsion_numTrivial` gives its numerical triviality even over the
transcendental extension. A second application of `large_integral` now
contradicts the obstruction.

## The Albanese structure theorem

The target is a para-abelian variety, with the unpointed universal property
in [Statements](Surfaces/Eff/Statements.lean). For a trivial target the
fibration follows from exact constants. In the other cases there are two
constructions of a second pencil.

* In [case B](Surfaces/Eff/CaseBStructure.lean) the
  [square-zero argument](Surfaces/Eff/HorizontalSquare.lean) uses Riemann–Roch
  and the Hodge index theorem on the ruling. A positive horizontal square
  would produce an effective multiple of an isotropic divisor, incompatible
  with its intersections with the horizontal primes. [The horizontal
  image](Surfaces/Eff/HorizontalImage.lean) gives a genus-one prime on the
  original surface with torsion normal line. The [Cartier filtration](Surfaces/Eff/NormalThickening.lean)
  trivializes the appropriate line on a thickening. [Frobenius](Surfaces/Eff/ThickeningGrowth.lean)
  gives unbounded section dimensions, hence [a moving multiple](Surfaces/Eff/MovingPrime.lean)
  and a [transverse pencil](Surfaces/Eff/TransversePencil.lean).
  [Albanese surjectivity](Surfaces/Eff/CaseBImage.lean) uses the image of
  that prime over its exact field of constants. A quotient killing a proper
  image would contradict universality after [reversing the finite
  inseparable extension](Surfaces/Eff/AlbaneseSpan.lean).
* In [case A](Surfaces/Eff/IrregularResolution.lean) a rational resolution
  has [trivial Albanese](Surfaces/Eff/RationalAlbanese.lean). In the crepant
  case a geometric abelian surface has no contracted curves, by descent
  of its identity map. On a hyperelliptic or quasi-hyperelliptic surface a
  contracted prime would lie in an [irreducible fiber](Surfaces/Eff/SimpleFiber.lean),
  hence have square zero, contradicting negativity. The geometric resolution
  is therefore an isomorphism. The image of the geometric Albanese curve
  [inherits a group law](Surfaces/Eff/AbelianImage.lean) by rigidity and
  flat base change of schematic dominance. It follows that the original
  [Albanese map is surjective](Surfaces/Eff/AlbaneseDominance.lean). This
  argument avoids an Albanese base-change hypothesis for the structure
  theorem. [Spread the second pencil](Surfaces/Eff/SpreadMorphism.lean)
  to a finite extension, [reverse by Frobenius](Surfaces/Eff/PowerPencil.lean)
  and [pass to the Stein factor](Surfaces/Eff/GeometricPencil.lean).
  A point of a closed member mapping to the generic point of the Albanese
  curve witnesses transversality throughout.

The [generic curve](Surfaces/Eff/SecondFibration.lean) has exact constants.
A nonconstant map to a para-abelian variety excludes genus zero. The
[closed-fiber Euler characteristic](Surfaces/Eff/EulerFiber.lean) and
[semicontinuity](Surfaces/Eff/FiberCohomology.lean) bound its genus from
above by one. Its map to the Albanese forces smoothness.

On that curve, [rigidity](Surfaces/Eff/JacobianRigidity.lean) and the
[dual isogeny](Surfaces/Eff/DualTranslation.lean) give translation by a
positive multiple on the elliptic target. To [extend the action](Surfaces/Eff/ExtendTranslation.lean),
resolve the [graph](Surfaces/Eff/GraphResolution.lean) at the generic point
of the parameter group and use [minimality](Surfaces/Eff/MinimalSurface.lean).
[Spreading](Surfaces/Eff/SpreadProduct.lean) gives an open family.
[Multiplication of two copies of the open](Surfaces/Eff/OpenMultiply.lean)
gives a smooth surjection, so the composite family descends. Density gives
the action and equivariance identities. This proof requires no group
action extension theorem.

[Pullback by multiplication](Surfaces/Eff/ActionProduct.lean) now gives
a product with the actual origin fiber. The [Euler calculation](Surfaces/Eff/SteinEuler.lean)
forces the Stein curve to have genus one. Universality then gives
[the fibration](Surfaces/Eff/ProductFibration.lean). The
[diagonal action](Surfaces/Eff/Diagonal.lean) uses translation on the
first factor and the inverse action on the second. Its kernel group
$E[n]$ may be nonreduced. [Faithfully flat descent](Surfaces/Eff/FiniteTorsor.lean)
proves the categorical quotient property.

### Additional classical inputs for this theorem

The first five entries form [`AlbaneseInputs p`](Surfaces/Eff/AlbaneseCurve.lean).
All fields have characteristic $p$. For the last three fields of this
structure the field is also separably closed.

| Argument | Scope, reference and consumer |
| --- | --- |
| [`FirstBlowup`](Surfaces/Eff/FirstBlowup.lean) | A nonisomorphic proper birational morphism between regular projective surfaces has a contracted exceptional curve of the first kind. This is the last blowup in [Stacks, Section 54.17](https://stacks.math.columbia.edu/tag/0C5Q). Used by `minimal_maps`. The available contraction theorem handles the other direction. |
| [`GenusOneActions`](Surfaces/Eff/JacobianAction.lean) | A smooth proper integral genus-one curve with exact constants is a torsor under its Jacobian, used in `jacobian_action`. The [Abel embedding](https://www.jmilne.org/math/xnotes/JVs.pdf#page=7) is an isomorphism in genus one. The [difference map](https://www.jmilne.org/math/xnotes/JVs.pdf#page=20) is defined over the field without a rational point. TauCeti provides rigidity and the dual isogeny given the elliptic group. |
| [`JacobianDimension`](Surfaces/Eff/ParaCurve.lean) | For a pointed smooth proper integral curve its Albanese has dimension equal to its genus. See [Milne, Jacobian varieties, Theorem 1.2(e)](https://jmilne.org/math/CourseNotes/AVc.pdf#page=92) and [the Albanese property](https://www.jmilne.org/math/xnotes/JVs.pdf#page=19). Used by `ParaAbelian.curve`. |
| [`WeierstrassModels`](Surfaces/Eff/WeierstrassBase.lean) | A pointed smooth genus-one curve has a pointed Weierstrass model, [Silverman III.3.1](https://www.math.ens.psl.eu/~obenoist/refs/Silverman.pdf#page=67). TauCeti starts with such an atlas. It then supplies the group law and isogeny theorem used in `pencil_quotient`. |
| [`AbelianImageQuotients`](Surfaces/Eff/AlbaneseSpan.lean) | A proper image of a para-abelian variety is killed by a nonconstant map to a para-abelian variety. Choose rational origins and use [Poincaré reducibility, Milne Proposition 12.1](https://www.jmilne.org/math/xnotes/AVs.pdf#page=19) and an inverse up to isogeny. Used by `Albanese.covers`. TauCeti's closed-subgroup criterion gives the group on an image, leaving the complementary variety as an input. |
| [`IrregularClassification`](Surfaces/Eff/IrregularResolution.lean) | Only for smooth projective surfaces over the algebraic closure with numerically trivial canonical class and nontrivial Albanese. Use the abelian alternative or the two pencils and fiber irreducibility of [Bombieri–Mumford II, Proposition 5 and Theorem 3](https://www.dam.brown.edu/people/mumford/alg_geom/papers/1976d--EnrClass-II-NC.pdf#page=10). Used by `irregular_resolution`. |

## Canonical character descent

The [character lemma](../../papers/eff/main.tex#L2426) uses a
[`FiniteTorsor`](Surfaces/Eff/FiniteTorsor.lean) and exact constants upstairs.
[`FrameWeight`](Surfaces/Eff/FrameWeight.lean) compares the restrictions of a
frame along the two maps from the action groupoid. The ratio comes from
the group because global functions on the covering scheme are just the
constants, even after arbitrary base change. Associativity gives a
character. [Descent and tensor powers](Surfaces/Eff/WeightOrder.lean) yield
the equivalence of triviality for every power. [Finiteness](Surfaces/Eff/FiniteCharacter.lean)
uses linear independence of group-like elements in the coordinate Hopf algebra.

The earlier proof of the canonical character statement takes
[`FiniteFrameDuality`](Surfaces/Eff/SplitDuality.lean). It gives functorial
pullback on generators and finite duality in a chart over an arbitrary
test scheme. In a chart with coordinate algebra $A$ a generator of
$A^\vee$ identifies the two frames. The comparison respects base change
and commutative diagrams preserving that functional. See the
[finite dualizing module](https://stacks.math.columbia.edu/tag/0BUK)
and [duality for Cohen–Macaulay morphisms](https://stacks.math.columbia.edu/tag/0C10).
The input is stated for arbitrary finite flat maps and finite split models.

[FD2](FINITE_DUALITY.md#fd2-base-change-for-coextension) proves the
affine base change comparison for coextension, including its action by
the extended algebra and compatibility with evaluation at one.
[FD3](FINITE_DUALITY.md#fd3-global-adjunction) gives the global right adjoint
to affine pushforward on quasi-coherent sheaves for quasi-compact separated
targets. For finite maps over locally Noetherian targets in this setting,
[dual_fp](Surfaces/Eff/FiniteCoherence.lean#L68) proves preservation of finite
presentation. [FD4](FINITE_DUALITY.md#fd4-canonical-trace-and-base-change)
proves the trace-normalized identification of dualizing sheaves and the
base change isomorphism for flat base change or finite locally free maps.
It proves automorphism compatibility using cohomology of the direct image.
[FD5](FINITE_DUALITY.md#fd5-fixed-base-dual-action) proves the dual action
and its compatibility with scalar extension. [FD6](FINITE_DUALITY.md#fd6-canonical-frames-on-finite-torsors)
constructs [canonicalPairing](Surfaces/Eff/CanonicalPairing.lean) from
the trace comparison in the universal chart. It proves Lemma 8.1 for
the induced action. Exact constants give independence of all choices
and [agreement with every action admitting the split comparison](Surfaces/Eff/TorsorAgreement.lean).
[FD7](FINITE_DUALITY.md#fd7-moving-base-on-the-binary-models) proves
the moving-base comparison for the action dual to the binary Čech class.
[example_8_4_of_products](Surfaces/Eff/DiagonalExample.lean#L169) uses this
action together with the FD6 torsor actions. [FD8](FINITE_DUALITY.md#fd8-exterior-products-and-top-cohomology)
constructs the exterior action and [splits the adjunction unit](Surfaces/Eff/MuSplitting.lean)
by projection onto the trivial character of $\mu_n$.
[The four-row proof](Surfaces/Eff/ProductWitness.lean) constructs a
nonzero class by [two Mayer–Vietoris boundaries](Surfaces/Eff/ProductSpan.lean)
and [checks its weight](Surfaces/Eff/ProductGrid.lean) over the full
group scheme. [PD2](FINITE_DUALITY.md#pd2-degree-zero-künneth) proves the
degree-zero comparison. [PD3](FINITE_DUALITY.md#pd3-products-of-pulled-back-sections)
constructs an equivalence with a proved formula on pure tensors.
[PD4](FINITE_DUALITY.md#pd4-the-double-boundary-map) constructs the degree-two
map by two Mayer–Vietoris boundaries. [PD5](FINITE_DUALITY.md#pd5-evaluation-on-a-rectangle)
proves compatibility with multiplication on overlap sections.
[PD6](FINITE_DUALITY.md#pd6-bijectivity-of-the-double-boundary) proves
bijectivity of this map. [PD7](Surfaces/Eff/CurveAmple.lean) supplies the
product formula for dualizing lines. [PD8](FINITE_DUALITY.md#pd8-canonical-lines-on-the-diagonal-quotients)
constructs the dualizing line on each quotient, completing Example 8.4.

Lean [constructs the generator](Surfaces/Eff/Integral.lean) in all three
cases. For a commutative group a nonzero cointegral suffices. For an étale
group the [trace is bi-invariant](Surfaces/Eff/HopfTrace.lean) by the
tensor shear and inversion. For a linearly reductive group use the
normalized Sweedler integral. Changing the chosen section of the torsor
by translation changes the marked coordinates by
[conjugation](Surfaces/Eff/ChartConjugation.lean), which
[preserves the functional](Surfaces/Eff/PreservesDual.lean) over every
coefficient algebra. When $K_Y$ is trivial the
[comparison on the universal section](Surfaces/Eff/TorsorDuality.lean)
identifies the character of a global generator with the weight on the pullback.

For arbitrary finite $n=\operatorname{ord}(K_Y)$, Lean
[glues local frames](Surfaces/Eff/LocalFrames.lean) to
[compare tensor powers in both directions](Surfaces/Eff/FrameTransport.lean).
A change of local generator by $u$ scales both tensor frames by $u^n$.
[`TensorEigen`](Surfaces/Eff/TensorEigen.lean) expresses the action on a
generator of $\omega_Y^{\otimes n}$ in every local frame over every test
scheme. [The theorem](Surfaces/Eff/FiniteCanonicalCharacter.lean) proves
that the space of sections has dimension one and that all generators have
the same unique character $\chi$. Pullback gives $n\mid m$ whenever
$\omega_X^{\otimes m}$ is trivial. Descent gives
$\omega_X^{\otimes nr}\simeq\mathcal O_X$ exactly when $\chi^r=1$.
Finiteness of the character then gives the positive order
$\operatorname{ord}(K_X)=n\operatorname{ord}(\chi)$.

## Products of cuspidal cubics

The [binary cover](Surfaces/Eff/Binary.lean) is defined by $y^r=ax^e+b$
on the finite chart and uses $t=1/x$, $z=y/x^d$ at infinity. Here
$d(r-1)=2$ and $e\le rd$. Lean [glues](Surfaces/Eff/BinaryCurve.lean)
the schemes, proves the [finite flat projection](Surfaces/Eff/BinaryFinite.lean)
to the projective line and computes the [global functions](Surfaces/Eff/BinaryConstants.lean).
In the Laurent expansion, only $x^{-1}y^{r-1}$ survives modulo differences
of functions from the two charts. [Mayer–Vietoris](Surfaces/Eff/BinaryGenus.lean)
then gives genus one. These calculations include nonreduced curves.

The [regularity argument](Surfaces/Eff/BinaryRegular.lean) differentiates
the coefficients as well as the variables. On the second chart of the cusp
the two derivatives of $t+bt^4$ generate the unit ideal. The derivation
in the parameter of the other factor [lifts to the first factor](Surfaces/Eff/RootDerivation.lean).
This proves [regularity of the product](Surfaces/Eff/CuspParameters.lean)
for the coefficients $t^2-s^3$ and $b$ over $\mathbf F_p(s,t,b)$.
[Polynomial paths](Surfaces/Eff/CuspPaths.lean) on the two finite charts
and [rigidity](Surfaces/Eff/PathRigidity.lean) imply
[triviality of the Albanese](Surfaces/Eff/CuspAlbanese.lean).

For $p=2,3$ the [marked affine point](Surfaces/Eff/CuspMarks.lean) and the
point at infinity give a nonzero class of degree zero by separation of
rational points in positive genus. After adjoining a single $p$th root,
the equation lies in the [square of the maximal ideal](Surfaces/Eff/BinarySingular.lean)
at the cusp. The extension is simple and of height at most one.
[Genus drop and height descent](Surfaces/Eff/CuspOrder.lean) give order
$p$ without assuming a geometric normality criterion. The point at infinity
on the second factor defines a section of the first projection, so
[pullback to the product](Surfaces/Eff/CuspProduct.lean) preserves this order.

[Each binary curve](Surfaces/Eff/BinaryDual.lean#L56) has a proved dualizing
trace. [cusp_example_of_kunneth](Surfaces/Eff/ProductReduction.lean)
derives the Picard witness assuming compatible Künneth comparisons for
the given pair of cusps, with the regularity and marked point hypotheses
of `cusp_example`. The specialization `Parameters.picard_example_of_kunneth`
needs only this comparison for the explicit pair over the rational
function field in characteristic two or three.
[Parameters.picard_example_of_topComparison](Surfaces/Eff/TopComparisonExamples.lean)
uses the proved degree-zero map, leaving the degree-two comparison and
compatibility square. [Parameters.picard_example_of_pureTop](Surfaces/Eff/PureExamples.lean)
states the square using products of pulled-back sections.
[Parameters.picard_example_of_doubleComparison](Surfaces/Eff/BoxExamples.lean)
uses the proved square. PD6 supplies bijectivity on the explicit pair of
cusps. [Parameters.picard_example_unconditional](Surfaces/Eff/DoubleExamples.lean)
therefore proves the examples for both primes without any duality input.
[PD7](FINITE_DUALITY.md#pd7-ample-lines-on-proper-integral-curves)
proves the general [product formula](Surfaces/Eff/CurveAmple.lean) for
proper integral curves equipped with dualizing lines. Its ampleness
argument applies to singular curves as well. The [Picard optimality
theorems](OrderFive/Optimal.lean) now have versions requiring only
the upper-bound inputs.

## Diagonal examples in characteristics two and three

[FourModels](Surfaces/Eff/FourModels.lean) constructs the four regular
curves over the rational function fields in the manuscript. In the last
case [differentiating the normalized coefficients](Surfaces/Eff/PlaneParameters.lean)
handles the equation $s x^3+t y^3+1=0$. The [scaling action](Surfaces/Eff/ScaleAction.lean)
is defined on all scheme-valued points. Each model includes a fixed
geometric point where both partials vanish.

The [elliptic models](Surfaces/Eff/DiagonalElliptic.lean) use the three
Weierstrass equations in the table. Lean checks invertibility of the
discriminants and counts $4,3,6$ points, including infinity.
Let $F$ be the [base change of prime-field Frobenius](Surfaces/Eff/CubicFrobenius.lean).
The following endomorphisms work over every extension of the prime field.
The last column gives [homogeneous coordinates](Surfaces/Eff/CyclotomicCharts.lean)
for the kernel inclusion at $t\in\mu_n$.

| Row | $p$ | Isogeny | Kernel | $[X:Y:Z]$ |
| --- | --- | --- | --- | --- |
| (a) | 2 | $F^2$ | $\mu_4$ | $[t-1:1:(t-1)^3]$ |
| (b) | 2 | $F+\mathrm{id}$ | $\mu_3$ | $[t-1:1:t-1]$ |
| (c) | 3 | $F+\mathrm{id}$ | $\mu_2$ | $[t-1:2-t:t-1]$ |
| (d) | 3 | $F$ | $\mu_3$ | $[t-t^2:1:0]$ |

For the [connected kernels](Surfaces/Eff/ConnectedKernels.lean), Lean
checks the group law on local algebras with nilpotents. For the
[étale kernels](Surfaces/Eff/EtaleKernels.lean), it solves $F(P)=-P$
on the affine chart and near infinity. In (c), translation by $(0,1)$
puts both sections in one affine chart. The
[local tests](Surfaces/Eff/LocalProbe.lean) give a
[scheme-theoretic kernel](Surfaces/Eff/CubicKernel.lean).
A finite kernel rules out a constant map, so the
[isogeny theorem](Surfaces/Eff/LocalKernel.lean) gives finiteness,
flatness and surjectivity. [Translation by the kernel](Surfaces/Eff/EllipticKernel.lean)
gives the required torsor on all test schemes.

The [invariant projection](Surfaces/Eff/PowerInvariant.lean) uses $x^n$
on the finite chart and its reciprocal on the other chart. Given a
finite flat torsor $A \to B$, [unique transport](Surfaces/Eff/OrbitTransport.lean)
constructs the [descent datum](Surfaces/Eff/OrbitDatum.lean) for any finite
equivariant map over the total space. TauCeti's affine descent then gives
the [quotient torsor](Surfaces/Eff/OrbitQuotient.lean).
For these models the quotient is finite over the product of $B$ with
the projective line. [Model.surface](Surfaces/Eff/ModelSurface.lean)
proves regularity, projectivity, dimension two, exact constants and
the pullback square over $B$, given the torsor and the stated curve hypotheses.

[FiniteTorsor.fixed_section](Surfaces/Eff/FixedSection.lean) descends a
fixed point to a section. [Center.singular](Surfaces/Eff/ModelSurface.lean)
checks singularity on the split fiber after further field extension.
[The generic section criterion](Surfaces/Eff/SectionNormal.lean) proves that
a section through a singular point of a base change of the generic fiber
rules out normality of an irreducible surface. The generic point of the section
has codimension one. Normality would make the local ring there regular
and hence the map smooth at the section.

[Splitting the fiber](Surfaces/Eff/DiagonalFiber.lean) over a field
lifting the generic point puts the fixed singular point on this section.
[Model.nonnormal](Surfaces/Eff/DiagonalGeometry.lean) applies the criterion.
The surjection to the elliptic quotient rules out trivial Albanese.

[Geometric reducedness](Surfaces/Eff/DiagonalReduced.lean) uses a direct
density argument. After any field extension, take $v$ transcendental and
choose $u$ with $u^n=h(v)$ in an algebraic closure of the resulting
function field. The [orbit map](Surfaces/Eff/OrbitChart.lean) is
schematically dominant because [the powers of the universal root](Surfaces/Eff/RootOrbit.lean)
are linearly independent, even when $\mu_n$ is nonreduced. In the
[diagonal quotient](Surfaces/Eff/DenseOrbitQuotient.lean) the inverse
translation transfers the action to the elliptic factor. This gives a
schematically dominant map from a reduced scheme.

[Elliptic.genus_one](Surfaces/Eff/EllipticDual.lean#L53) identifies the
cohomological genus of the elliptic factor with the genus of the
Weierstrass function field. This works over the given field, including
imperfect fields. Geometric integrality gives exact constants. Applying
[genus_one_dual](Surfaces/Eff/CurveTrace.lean#L73) gives
[Elliptic.top](Surfaces/Eff/EllipticDual.lean#L73), a dualizing trace on
the trivial line without any extra duality assumption.

On the first affine chart let $P=R[x,y]$, $f=y^r-(a x^e+b)$ and
$I=(f)$ over any test algebra $R$. Since $f$ is monic in $y$, multiplication
by $f$ gives the [conormal isomorphism](Surfaces/Eff/BinaryConormal.lean)
$P/I \simeq I/I^2$. The [ambient determinant](Surfaces/Eff/BinaryVolume.lean)
has basis $dx\wedge dy$. Scaling with $\alpha^e=\beta^r=1$ fixes $f$ and acts
on that basis by $\alpha\beta$. Lean identifies the
[adjunction symbol](Surfaces/Eff/BinarySymbol.lean)
$(dx\wedge dy)\otimes[f]^\vee$ with the functional sending $[f]$ to $1$
in this basis. [Scaling.chart_symbol](Surfaces/Eff/FixedAdjunction.lean#L106)
proves that its multiplier is $\lambda$ for every scheme-valued point
$\lambda$ of $\mu_n$, including over nonreduced bases.

[SymbolFiber](Surfaces/Eff/SymbolFiber.lean) evaluates the adjunction
symbol at a chart point. Choosing a dualizing frame identifies the units
in the symbol coordinates with the abstract frames. This identification
commutes with scaling and restriction. Whether it intertwines the two
actions is independent of the chosen frame. Lean proves
[the equivalence](Surfaces/Eff/FixedAdjunction.lean#L83) of this
equivariance condition with the fixed-point determinant law.

There is also a proof through finite duality for the projection to $x$.
Over a test ring $R$ its fiber is $A=R[y]/(y^r-h)$. Let $L$ extract
the coefficient of $y^{r-1}$. [Complementary powers](Surfaces/Eff/MonogenicDual.lean#L80)
prove that $z\mapsto L(z\,\cdot)$ identifies $A$ with its linear dual.
For $\sigma(y)=\beta y$ with $\beta^r=1$, Lean proves
$\beta L(\sigma z)=L(z)$. When $x\mapsto\alpha x$, the base differential
contributes $\alpha$, so the transported functional is $\alpha\beta L$.
[MonogenicDuality.fixed](Surfaces/Eff/MonogenicComparison.lean#L115)
deduces the determinant law assuming that the
[frame comparison](Surfaces/Eff/MonogenicComparison.lean#L78) respects
this transport. [Model.eigen_of_fiber](Surfaces/Eff/MonogenicComparison.lean#L124)
needs the comparison only at one fixed point over a cover of $\mu_n$.

For the alternative [order calculation](Surfaces/Eff/DiagonalDuality.lean),
[Model.eigen_of_test](Surfaces/Eff/FixedAdjunction.lean#L114) needs
equivariance at just one fixed chart point over a test scheme whose
map to $\mu_n$ is an epimorphism. [Model.eigen_of_compatibility](Surfaces/Eff/FixedAdjunction.lean#L134)
uses the geometric center over $\mu_n\times_k\operatorname{Spec}\bar k$.
This retains the infinitesimal points of the group. The proof still
assumes equivariance through the fixed-point determinant law.
[Translation](Surfaces/Eff/FrameScalar.lean)
acts trivially on the elliptic frame. The product frame therefore has weight
one, and Lemma 8.1 gives order $n$. The [assumption register](EFF_ASSUMPTIONS.md#example-84)
distinguishes the hypotheses of the two proofs. The four witnesses and their
orders are conclusions. The classification inputs enter only the upper bounds.

## The order-five example

[OrderFive](OrderFive.lean) imports the [original example](../Eff/README.md)
through the local Lake dependency `red61`. Both projects use the same
Lean and mathlib revisions and share the compiled example libraries. The example
lives in universe zero. [PD9a](OrderFive/LocalDuality.lean) isolates the
one input `YDuality` and proves its equivalence to top duality for
`yOmega` over the explicit field of constants. [PD9b](OrderFive/Descent.lean)
proves flatness and a normalized splitting of the finite quotient map.
[TopNonzero](OrderFive/TopNonzero.lean) proves $H^2(S,\mathcal O_S)\ne0$.
[PD9b.3](OrderFive/Upper.lean) proves the matching dimension bound for
every line bundle by [Laurent residues](FINITE_DUALITY.md#pd9b3-the-upper-bound-for-all-line-bundles).
Thus `sDuality` and existence of a canonical line on $Y$ are unconditional.
[PD9c](OrderFive/Comparison.lean) identifies every such line with `yOmega`.
The [proof](FINITE_DUALITY.md#pd9c-identifying-the-canonical-line-on-the-quotient)
uses a nonzero top class of absolute forms and checks the comparison map
on stalks. This proves `OrderFive.yDuality` for the explicit quotient.
The general `ClassicalAdjunction` theorem remains a separate input in the
older versions of these statements.
[Constancy on affine space](Surfaces/Eff/AffineRigidity.lean) proves the
original rational rigidity input.

The [projective comparison](OrderFive/Geometry.lean) uses a
[Veronese embedding](Surfaces/Eff/ProjAmple.lean) to get an ample line.
[Tensor powers](OrderFive/Tensor.lean) match powers of line bundle classes.
[Dimension shifting](Surfaces/Eff/ModuleCohomology.lean) identifies the
two cohomology theories, and [the trace comparison](OrderFive/Duality.lean)
gives `IsCanonical`. [Transport along the explicit field isomorphism](Surfaces/Eff/OrderExample.lean)
gives the stated rational function field.

## Audit

**Milestone 2, December 29, 2026.** On the working tree based on `a8ca400`,
`lake build +Surfaces` passed, including Geonormal 7.6 and the main results.
The first job reached its seven-minute time limit. The resumed job peaked
at 5.2 GiB with no swap under an 8 GiB limit. The build replayed pre-existing
linter warnings in `RadicalPoint` and `OrderGe`. Individual checks of
`CanonicalTorsorHeight`, `RulingRoot`, `CaseBComponent`, `RuledEquality` and
[EffAudit](EffAudit.lean#L1441) passed with
`lake env lean -j1 -DautoImplicit=false -DwarningAsError=true`.
The audit covered 8,233 declarations in 835 modules, including the
characteristic-two descent example and the four Case B exponents.

**Milestone 1.** On December 29, 2026, the working tree based on `a8ca400` passed
`lake build Surfaces.Eff`, `lake build +Surfaces` and
`lake env lean -j1 -DautoImplicit=false -DwarningAsError=true EffAudit.lean`.
Coverage was 832 modules and 8,213 declarations. The initial import hit the
8 GiB limit with swap disabled. A replacement for `OddRuling` had introduced
a circular import through `RuledReduction` and `LargePicard`. Separating
`OddCoverRuling` and rebuilding the stale compiled module restored the import.
The [tests at 3, 5 and 7](EffAudit.lean#L734) check the stronger signatures.
The combined main theorem still uses the inputs of Cases A and B.

Run the commands in the [project README](README.md#building-and-checking).
[EffAudit](EffAudit.lean) applies the results to their advertised hypotheses,
prints representative signatures and axioms, compares sources with imported
modules in both directions and checks every Eff and normality declaration, including
generated ones, for dependencies outside `propext`, `Classical.choice` and
`Quot.sound`. It writes the dependency graph to `.lake/build/eff-imports.dot`.
Mathematical arguments remain visible in theorem types regardless of the
outcome of the axiom check.
