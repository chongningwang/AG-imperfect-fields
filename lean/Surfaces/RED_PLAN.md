# Red 1.2 — unconditional proof

**Checked in Lean.** [Surfaces.Eff.regularCase](Surfaces/Eff/BranchTermination.lean)
proves [Theorem 1.2](../../papers/red/main.tex#L99) in characteristic
$p\ge 7$. The [local termination argument](DOUBLE_POINT_TERMINATION.md)
rules out infinite branches on the rational model, and
[FiniteDoublePoints](Surfaces/Eff/FiniteDoublePoints.lean) supplies the
global descent. The argument uses no general resolution hypothesis.

Lean now constructs such a [rational model](Surfaces/Eff/AffineRational.lean)
for every height-one cover occurring in the proof. The global argument
bypasses both the degree-$p$ tower and the local length calculation.
The degree-$p$ route remains available independently.

| Step | Deliverable | Depends on | Status |
| --- | --- | --- | --- |
| R1 | Reduce the anti-nef theorem to height-one covers | [Anti-nef argument](PROOF.md#anti-nef-argument) | Checked in Lean |
| R2 | Reduce arbitrary height-one covers to degree $p$ | [Tower of regular models](Surfaces/Eff/HeightResolution.lean) | Checked in Lean |
| R3 | Frobenius acts by zero on negatively twisted $H^1$ | R3a and R3b | Checked on principal parts |
| R4 | The same map is injective | R4a and R4b | Checked, including uniform vanishing |
| R5 | Bound the defect of every normal modification | R3 and R4 | Global dimension bound checked |
| R6 | Construct a projective normal model satisfying rationality on affine opens | R5 | Checked in Lean |
| R7 | Resolve rational singularities | Affine rationality | Checked through K6 |
| R8 | Deduce Red 1.2 | R1, R6 and R7 | Checked unconditionally |

## R3 and R4. Two independent proofs about one map

Use the same notation in both developments. Fix a [height-one cover](Surfaces/Eff/HeightCover.lean#L31)
$f:Y\to X$, an ample line bundle $H$ on $X$, and $A=f^*H$.
For any proper normal integral modification $\pi:W\to Y$, put
$N_m=\pi^*A^{-m}$. Both statements concern the additive map
$$
F_W^*:H^1(W,N_m)\longrightarrow H^1(W,N_m^{\otimes p}).
$$
Each theorem must have quantifiers $\exists m_0\;\forall m\ge m_0\;\forall\pi$.
A threshold depending on $W$ would leave R5 unproved. Measure the global defect over the
cover's exact field of constants $F$. Absolute Frobenius need
not be finite or $k$-linear.

### R3. Vanishing of the map

1. **R3a — Checked.** [`HeightCover.frobenius_graph`](Surfaces/Eff/FrobeniusGraph.lean#L133)
   constructs $W\xrightarrow{c}Q\xrightarrow{b}W$ with $bc=F_W$ and a
   normal modification $a:Q\to X$. It proves $b^*\pi^*f^*H=a^*(H^p)$
   for every line class $H$, so apply it to $H^{-m}$. The construction
   uses the scheme-theoretic image in the pullback over the reverse map.
2. **R3b — Checked.** [One blowup](Surfaces/Eff/BlowupVanishing.lean)
   embeds locally into a projective line. Flat base change gives vanishing
   over each affine open. [`BlowupTower.h1`](Surfaces/Eff/BlowupCohomology.lean#L177)
   proves vanishing for the whole tower over an affine base.
   [`rationalModifications_of_domination`](Surfaces/Eff/BlowupCohomology.lean#L196)
   descends this vanishing to every normal model given domination.
   [ProjectiveElimination.dominate](Surfaces/Eff/ProjectiveDomination.lean)
   reduces domination over a Noetherian affine base to resolving rational
   sections of projective space. Chow's lemma gives a projective model,
   and agreement on a dense open of the integral tower forces the extended
   map to factor through its closed immersion.
   [StalkElimination.rational](Surfaces/Eff/LocalElimination.lean)
   further reduces this to extending a projective point over the fraction
   field to each stalk on one tower. The local lifts automatically glue.
   [QuadraticTransform.principalize](Surfaces/Eff/Principalization.lean)
   makes every ideal sheaf on the spectrum of a two-dimensional regular
   local ring stalkwise principal on one finite tower. For a nonzero ideal
   the tower factors through its blowup. Thus
   [h1_of_blowup_domination](Surfaces/Eff/DominateBlowup.lean)
   gives vanishing for any normal modification dominated by such a blowup.
   [Projective extension](Surfaces/Eff/ProjectiveExtension.lean) supplies
   the stalk morphisms for arbitrary projective points. The
   [affine comparison](Surfaces/Eff/RegularVanishing.lean) checks vanishing
   at maximal ideals by flat base change.
3. [Regular twists](Surfaces/Eff/RegularTwist.lean) compares first cohomology
   by trivializing on an affine basis. Duality and Serre vanishing on $X$
   give one threshold for every intermediate model $Q$.

#### R3b. Local principalization and projective extension

For a nonzero ideal $I$ in a two-dimensional regular local ring $R$,
[finite_colength_factor](Surfaces/Eff/FiniteColength.lean) writes
$I=(a)J$ with $R/J$ Artinian. If $J$ still lies in a nonmaximal prime,
that prime is principal. Removing its generator strictly enlarges $J$
by Nakayama's lemma. Noetherian induction therefore terminates.

Let $\mathfrak m=(x,y)$ and let $d$ be the order of $J$. On the chart
$B=R[\mathfrak m/x]$ put $t=y/x$ and $K=(JB:x^d)$. Then $JB=x^dK$.
The following variant of [Stacks 54.3.5](https://stacks.math.columbia.edu/tag/0AGP)
gives the strict decrease needed on each chart separately.

1. [ChartOrder](Surfaces/Eff/ChartOrder.lean) expands an element of exact
   order $d$ as $x^d(ut^j+w(t)+xz)$ with $j\le d$, $u$ a unit,
   $\deg w<j$ and $z\in B$.
2. [ChartReduction](Surfaces/Eff/ChartReduction.lean) reduces $x^k t^i$
   modulo $JB$ for $k\ge d$. For $i<j$ this is the image of
   $x^{k-i}y^i\in\mathfrak m$ when $d>0$. Otherwise the relation in
   step 1 lowers $i$ or raises $k$. A power of $x$ belongs to $J$.
3. Multiplication by $x^d$ embeds $B/K$ in $B/JB$ with image contained
   in the image of $\mathfrak m/J$. Hence
   $\ell_R(B/K)<\ell_R(R/J)$ by [ChartLength](Surfaces/Eff/ChartLength.lean).
   [ChartLocalization](Surfaces/Eff/ChartLocalization.lean) transfers
   the bound to every localization. This does not require rational
   residue fields.
4. [ChartStep](Surfaces/Eff/ChartStep.lean) gives finitely many closed
   points above the center and a smaller bound at each. By
   [ChartParameters](Surfaces/Eff/ChartParameters.lean), the local
   maximal ideal again has two generators because $B/xB$ is a quotient
   of $\kappa[t]$. Repeating on both charts yields a finite tree.
   At each principal leaf, [normalized_coordinates](Surfaces/Eff/PrincipalTree.lean)
   divides a nonzero coordinate tuple by one of its entries.

5. [PointCharts](Surfaces/Eff/PointCharts.lean) and
   [BlowupCompare](Surfaces/Eff/BlowupCompare.lean) identify the stalks
   and transformed ideals on the actual exceptional fibre with the chart
   localizations. [point_drop](Surfaces/Eff/BlowupBound.lean) gives a
   finite set of nonprincipal points there with strictly smaller bounds.
6. [ExceptionalLine](Surfaces/Eff/ExceptionalLine.lean) proves
   $B/xB\cong\kappa[t]$. [RegularChart](Surfaces/Eff/RegularChart.lean)
   and [BlowupRegular](Surfaces/Eff/BlowupRegular.lean) prove regularity
   on the fibre and dimension two at every new nonprincipal point.
   The blowup preserves normality.
7. For a bound $n+1$, [Stage.advance](Surfaces/Eff/PrincipalStage.lean)
   blows up one point still exceeding $n$. Off the centre, stalks are
   unchanged. The remaining points exceeding $n$ inject into the old
   set with the centre removed. Counting scheme points handles overlaps
   between charts. [Stage.finish](Surfaces/Eff/Principalization.lean)
   inducts on the bound and then on this finite count. Initially only
   the closed point can be nonprincipal.
8. For a nonzero ideal the total transform is nonzero at the generic
   point. Stalkwise principality on the integral tower therefore gives an
   effective Cartier divisor. [dominate_blowup](Surfaces/Eff/DominateBlowup.lean)
   applies the universal property of the blowup.

9. [Projective coordinates](Surfaces/Eff/ProjectiveCoordinates.lean)
   and [regular_stalk_elimination](Surfaces/Eff/ProjectiveExtension.lean)
   clear denominators, principalize the coordinate ideal and normalize
   in each stalk. The resulting chart maps agree at the generic point.

### R4. Injectivity of the map

1. **R4a — Checked.** [`absolute_D_eq_zero_iff`](Surfaces/Eff/AbsoluteKernel.lean#L66)
   uses a maximal intermediate field avoiding a prescribed nonpower to
   reduce to a simple extension. It states the absolute differential over
   $\mathbb Z$, which gives the same derivations in characteristic $p$.
   [`finite_absolute_relations`](Surfaces/Eff/AbsoluteKernel.lean#L111)
   proves finite-dimensionality of the kernel by the Jacobi–Zariski sequence.
   [`bounded_constant_coordinates`](Surfaces/Eff/AbsoluteKernel.lean#L165)
   places all coordinate derivatives of constants in the span of one finite
   set for an essentially finite type field extension.
2. **R4b — Checked for principal parts.**
   [Uniform derivatives](Surfaces/Eff/UniformDerivative.lean) bounds all
   detecting absolute derivatives by one pole divisor $E$ on $Y$.
   [Uniform exclusion](Surfaces/Eff/UniformFrobenius.lean) proves that
   $L(E-mD)$ eventually vanishes for any nonzero effective $D$. The
   coefficients at strict transforms alone then rule out alpha classes
   uniformly over all normal modifications.
3. [Parts.uniform_injective](Surfaces/Eff/PartsFrobenius.lean) proves
   injectivity of the additive map on first cohomology given by raising
   rational representatives to the $p$-th power.
   [Parts.frobenius_zero](Surfaces/Eff/PartsPullback.lean) proves zero action
   directly on the same representatives via the Frobenius graph.
   [Dominant pullback](Surfaces/Eff/DominantOrders.lean) transports orders
   along both legs. [Uniform vanishing](Surfaces/Eff/UniformNegative.lean)
   chooses an ample Cartier representative and combines the thresholds.

## R5 and R6. From uniform vanishing to rational singularities

**R5.** [Leray injection](Surfaces/Eff/LerayBound.lean) and the
[twisted bound](Surfaces/Eff/GlobalBound.lean) give an injection into
a fixed second cohomology group. [Finite support](Surfaces/Eff/FiniteDefect.lean)
and [isolated sections](Surfaces/Eff/IsolatedSections.lean) remove the twist.
For one fixed $m$ the resulting bound is
$$
d(\pi)=\dim_F H^0(Y,R^1\pi_*\mathcal O_W)\le h^2_F(Y,A^{-m}).
$$
The weighted stalk-length formulation in the written proof remains separate.

**R6.** [HeightCover.maximal_model](Surfaces/Eff/MaximalModel.lean)
maximizes $d$ over normal modifications with an ample line.
[Relative dimension](Surfaces/Eff/ResolutionDimension.lean) gives
vanishing in degrees at least two over every affine open, including
when the source is singular. The [global argument](GLOBAL_BOUNDEDNESS.md#global-maximization-in-lean)
uses a common affine open and the [degree-one edge criterion](Surfaces/Eff/DefectCriterion.lean).
[Defect comparison](Surfaces/Eff/DefectComparison.lean) proves vanishing
above every affine chart for further projective normal modifications.
[Chow's lemma and normalization](Surfaces/Eff/NormalVanishingModel.lean)
remove projectivity of the further model. [Extension by the identity](Surfaces/Eff/AffineRational.lean)
handles modifications defined only over a chart.

## R7 and R8. From rational singularities to Red

**R7.** [Rational persistence](Surfaces/Eff/RationalPersistence.lean)
proves that the affine rationality property persists under projective
normal modifications. Its `rational_closed_chart` gives vanishing of
$H^1(\mathcal O)$ for every closed subscheme above a nonempty affine
open with rational modifications. This includes nonreduced exceptional cycles.
[Affine chart vanishing](Surfaces/Eff/ChartPersistence.lean) also works
with arbitrary overlap when the ambient model has vanishing $H^2(\mathcal O)$.

### R7a. Dualizing sheaves and exceptional ideals

Let $Y$ be the normal projective rational model and $g:Z\to Y$ a
normal projective modification over the field. Here rationality means
the affine vanishing condition in R6. It makes no assertion about
the function field being purely transcendental.

* [Surface duality](Surfaces/Eff/SurfaceDualizing.lean) constructs a
  coherent dualizing sheaf via a finite projection to the plane.
  On each of the three affine charts its module is isomorphic to a
  nonzero ideal by [rank-one reflexivity](Surfaces/Eff/RankOneIdeal.lean).
* [Rational duality](Surfaces/Eff/RationalDuality.lean) proves that
  $H^2(Y,F)\to H^2(Z,g^*F)$ is bijective for every coherent $F$.
  [Injectivity](Surfaces/Eff/RationalTrace.lean) uses affine vanishing.
  [Surjectivity](Surfaces/Eff/EdgeTwo.lean) uses the finite exceptional
  image and relative vanishing. Thus $g_*\omega_Z\simeq\omega_Y$.
* [The combined construction](Surfaces/Eff/DualizingModel.lean)
  chooses $g$ so that all three extended ideals have effective Cartier
  transforms and $Z$ still satisfies R6. It also supplies a three-chart
  ideal presentation of the dualizing sheaf on $Z$. The adjoint comparison
  $g^*\omega_Y\to\omega_Z$ is an isomorphism over the isomorphism
  locus of $g$.
* [Ideal vanishing](Surfaces/Eff/RationalIdeal.lean) gives
  $H^1(g^{-1}U,J^n)=0$ for $U$ affine, $J=I\mathcal O_Z$ and
  $n\ge 0$. Hence functions on every thickening cut out by $J^n$
  lift to $g^{-1}U$.
  If $J$ is Cartier, sections of $J^n$ on every thickening cut out
  by $J^m$ also lift, by the same vanishing for $J^{n+m}$.

### R7b. Exceptional powers and normality of the point blowup

Let $I$ be the ideal of a reduced center on $Y$, let $g:Z\to Y$ be an
integral modification and suppose $J=I\mathcal O_Z$ is Cartier. For
each affine open $U$ and each $n\geq 0$, Lean identifies
$$
I(U)^n \xrightarrow{\ \sim\ } H^0(g^{-1}U,J^n)
$$
by pullback when $I\ne 0$. The proof uses the rationality hypothesis on
$Y$. It applies in particular to the [blowup of a closed point](Surfaces/Eff/BlowupPowers.lean)
without assuming normality of the blowup.

1. First work on a projective normal modification. Choose generators
   $x_i$ of $I(U)$. On a basis where $J$ is principal, the
   [local relation formula](Surfaces/Eff/CartierRelations.lean) gives
   the kernel of $(J^{n+1})^{\oplus r}\to J^{n+2}$ as the image of
   copies of $J^n$ by pairwise relations.
2. [Relation lifting](Surfaces/Eff/RelationLift.lean) uses vanishing of
   $H^1(J^n)$ and relative cohomological dimension at most one to
   show that this kernel has zero first cohomology.
   [Cartier multiplication](Surfaces/Eff/CartierMultiplication.lean)
   therefore gives surjectivity on sections.
3. [Chart contraction](Surfaces/Eff/ChartContraction.lean) identifies
   the coefficients with functions downstairs. Reducedness gives
   [degree one](Surfaces/Eff/CenterPowers.lean), so induction gives
   [all powers](Surfaces/Eff/RationalPowers.lean). This completes the
   projective surface version of [Stacks 54.9.3](https://stacks.math.columbia.edu/tag/0B4Y).
4. A projective normal modification dominating $Z$ gives the upper
   bound on the contracted ideal, and pullback gives the lower bound.
   [Exceptional comparison](Surfaces/Eff/BlowupPowers.lean) proves
   that every further integral modification of the blowup induces a
   bijection on these sections over $U$ in every degree.

**Normality is checked.** [RationalBlowup](Surfaces/Eff/RationalBlowup.lean)
proves the surface version of [Stacks 54.9.4](https://stacks.math.columbia.edu/tag/0B4Z).
The theorem `rational_point_blowup_normal` applies at every closed point,
including a singular point with an inseparable residue extension.
The stronger `rational_blowup_normal` applies to any nonzero ideal
defining a reduced center.

The proof uses the contraction of powers in step 3 directly. On an
affine open with normal coordinate ring $R$, write $I$ for the ideal of
the center. For $0\ne a\in I$, consider the chart $D=R[I/a]$.
If $z\in\operatorname{Frac}(D)$ is integral over $D$, normality of
$R[1/a]$ gives $z\in R[1/a]$. Choose a monic equation for $z$ with
coefficients $c_i\in D$. One exponent $n$ gives $b=a^nz\in R$ and
$a^nc_i\in I^n$ for all $i$.

On a normal affine chart upstairs with coordinate ring $T$ and
$IT=(t)$, write $a=tr$. Scaling the roots by $r^n$ multiplies each
lower coefficient of degree $i$ by $r^{n(d-i)}$, where $d$ is the
degree of the equation. Since $r^nc_i\in T$, the scaled equation is
monic over $T$. Thus $r^nz\in T$ by normality, so $b\in t^nT$.
The [algebraic criterion](Surfaces/Eff/NormalChart.lean) and contraction
of $I^n$ now give $b\in I^n$. Hence $z=b/a^n\in D$. These charts cover
the blowup.

### R7c. Iteration and exceptional cohomology

[The chart criterion](Surfaces/Eff/BlowupChartSpan.lean) identifies a
standard blowup chart over an affine open by the condition that its
chosen generator spans the transformed ideal. This makes each chart
the [nonvanishing locus](Surfaces/Eff/BlowupAmple.lean) of a local
section of the exceptional line bundle. A [common high twist](Surfaces/Eff/AmpleTwist.lean)
by the pullback of an ample line bundle makes these affine opens
nonvanishing loci of global sections. Hence the blowup has an ample
line bundle.

[The tower theorem](Surfaces/Eff/RationalTower.lean) combines this with
properness, R7b and rational persistence. Every finite sequence of
closed point blowups, including blowups at singular points, gives a
modification whose source remains integral, normal, proper over the
field, two-dimensional, equipped with an ample line bundle and rational
in the sense of R6. This is the form of projectivity used for finite
projection in this development.

For a single blowup $f$ of a reduced center with nonzero ideal, write
$V=f^{-1}U$ for $U$ affine and $E$ for the exceptional divisor on $V$.
[Exceptional vanishing](Surfaces/Eff/ExceptionalLayers.lean) gives
$H^1(E,\mathcal O_E(-nE))=0$ for every $n\geq 0$. The restriction
sequence uses R7a for $H^1(V,\mathcal O_V(-nE))$ and relative
cohomological dimension for $H^2(V,\mathcal O_V(-(n+1)E))$.

### R7d. Sections of exceptional twists

[Exceptional sections](Surfaces/Eff/ExceptionalSections.lean) proves
for the blowup in R7c, with $A=\Gamma(U,\mathcal O_Y)$ and $I$ the
ideal of the center in $A$, that for every $n\geq 0$ there is an
$A$-linear isomorphism
$$
I^n/I^{n+1}\simeq H^0(E,\mathcal O_E(-nE)).
$$
The proof identifies the kernel of restriction by Cartier multiplication.
R7a gives surjectivity and R7b identifies the two powers on $V$ with
the corresponding powers in $A$. The action on sections comes from
pullback of functions along $E\to V\to U$.

For a closed point $y\in U$, the point ideal $\mathfrak m$ annihilates
each piece. In degree zero the module is $A/\mathfrak m$, with a separate
ring isomorphism $A/\mathfrak m\simeq\kappa(y)$. In degree one it is
the cotangent module $\mathfrak m/\mathfrak m^2$. These are degreewise
module calculations. Compatibility with graded multiplication has not
been formalized.

### R7e. Degree at a closed point

Let $y\in U$ be closed, write $A=\Gamma(U,\mathcal O_Y)$ and take
$K=A/\mathfrak m\simeq\kappa(y)$. The [cotangent calculation](Surfaces/Eff/PointCotangent.lean)
identifies the dimension of the degree-one piece in R7d with the
embedding dimension of $\mathcal O_{Y,y}$ by localization. This
dimension is at least two, with equality precisely at regular points.

[The exceptional degree theorem](Surfaces/Eff/ExceptionalDegree.lean)
constructs the structure map $E\to\operatorname{Spec}K$ and proves it
proper by comparison with the blowup over $U$. The scalar action on
sections agrees with pullback from $A$. Using R7c and R7d gives
$$
\deg_K\mathcal O_E(-E)
=\chi_K(\mathcal O_E(-E))-\chi_K(\mathcal O_E)
=\operatorname{embdim}\mathcal O_{Y,y}-1.
$$
The Cartier divisor has dimension at most one. Positivity rules out
dimension zero because every line bundle on a finite scheme over a
field is trivial. Thus $E$ is a proper one-dimensional scheme, and
at a singular center the degree is at least two. No geometric
integrality or reducedness of $E$ is assumed.

### R7f. Duality and generation at a singular center (proved)

**Primary route.** Use the [pencil argument](R7_PENCIL.md) over the infinite residue
field. P1 and P2 are complete. The combined theorem
[RationalModel.exceptional_pencil_decomposition](Surfaces/Eff/PencilRank.lean)
gives a finite dominant pencil $\pi$ over the residue field with
$L\simeq\pi^*\mathcal O(1)$ for the original exceptional line. It splits the
actual unit sequence and identifies its quotient with a sum of $d-1$
copies of $\mathcal O(-1)$, where $d=\deg_K L$. The splitting is linear
over the projective line. No multiplicative splitting is assumed.

P3 gives [layer vanishing](Surfaces/Eff/PencilAdjunction.lean) using the
coherent presentations proved below. P4 proves [generation](Surfaces/Eff/PencilTraceTest.lean)
at singular points. A projection from the finite algebra onto one negative
summand induces a map whose pushforward splits the trace after restriction
to a copy of the dualizing line. This suffices to generate the first adjoint
twist. [RationalModel.singular_point_comparison](Surfaces/Eff/CartierPresentations.lean)
proves that $f^*M\to N$ is surjective and $M\to f_*N$ is an isomorphism
for a dualizing sheaf $M$ on a rational model over an infinite field
and a singular closed center. It also proves $H^1(f^{-1}U,N)=0$ for
every affine neighborhood $U$ of that center.

[RationalModel.singular_tower_comparison](Surfaces/Eff/CartierPresentations.lean)
iterates the surjection and its adjoint isomorphism along a finite
`SingularPointTower`. Each center must be singular on its current model.
[RationalModel.principalizing_comparison](Surfaces/Eff/GraphCenters.lean)
constructs such a sequence for any finite family of ideals, making their
total transforms principal at every singular closed point upstairs.

#### Existing curve and lifting results

[Curve projection](Surfaces/Eff/CurveProjection.lean) constructs a finite
map to the projective line for a proper one-dimensional scheme with an
ample line bundle. Finite duality then gives a coherent dualizing sheaf.
[Exceptional duality](Surfaces/Eff/ExceptionalDuality.lean) applies this
to the actual exceptional scheme, including nonreduced fibers. It proves
$H^0(E,\mathcal O_E)=K$, $H^1(E,\mathcal O_E)=0$ and
$H^0(E,\omega_E)=0$.

[The cut argument](Surfaces/Eff/AdjointGeneration.lean) uses trace
duality and a short exact sequence
$$
0\longrightarrow W\longrightarrow F\longrightarrow i_*i^*F\longrightarrow 0
$$
for a dualizing sheaf $W$ and an affine closed cut $i$. It assumes
$h^1(W)=1$ and that no nonzero subsheaf of $F$ injects into the quotient.
A nonzero quotient gives vanishing of $H^1(F)$. If the quotient has at
least two independent sections, global sections of $F$ generate on the
cut. This allows $W$ to be noninvertible. See
[Stacks 53.6.5](https://stacks.math.columbia.edu/tag/0B5F).

[Closed point detection](Surfaces/Eff/FiniteCut.lean) and
[field extension descent](Surfaces/Eff/GenerationDescent.lean) allow
the cuts through closed points to be chosen after extending the field
([Stacks 53.6.7](https://stacks.math.columbia.edu/tag/0B5H)).
[Section lifting](Surfaces/Eff/FiberLifting.lean) descends through the
successive kernels of restriction to $E$.
[The comparison theorem](Surfaces/Eff/PointGeneration.lean) turns
generation on $E$ and this lifting into surjectivity of
$f^*\omega_Y\to\omega_{Y'}$ on the blowup.

#### Fallback via geometric cuts

[The singular-point reduction](Surfaces/Eff/SingularGeneration.lean)
combines these results with R7e. The following four inputs suffice for
[generation at a singular point](https://stacks.math.columbia.edu/tag/0B64).

1. Prove $h^1(\omega_E)=1$ over the residue field.
2. Use Cartier adjunction to identify $\omega_{Y'}|_E$ with
   $\omega_E\otimes L$, where $L=\mathcal O_E(-E)$. Construct geometric
   cuts through closed points and prove the section count is at least
   $\deg_K L$. This includes the duality and trace dimension on the
   extended curve.
3. Apply the identification of the adjoint restriction with $\omega_E$
   to the layer formula below. Construct one nonzero adjoint cut per layer over $K$, or
   descend the vanishing from an extension if such cuts are unavailable.
4. Use [relative vanishing](Surfaces/Eff/PointSerre.lean) at any sufficiently
   large positive order of the kernel filtration.

#### Cartier adjunction via the residue trace (proved)

[CartierResidue.adjunction](Surfaces/Eff/DivisorAction.lean) proves
duality on a closed subscheme $i:D\hookrightarrow X$ over the same
field as the surface. Let $I$ be its ideal and $G$ the right adjoint
of $I\otimes -$. For a Cartier divisor, $G$ is twisting by $D$.
The theorem takes a surface dualizing sheaf $N$, a coherent candidate
$W$ on $D$, and two inputs (with $G(N)$ coherent).

* The sequence $0\to N\to G(N)\to i_*W\to0$ is exact. The first map
  is adjoint to multiplication by $I$.
* Each coherent $M$ on $D$ admits a coherent surjection $A\to i_*M$
  inducing zero on $H^1$. Vanishing of $H^1(A)$ suffices.

[The pairing](Surfaces/Eff/CartierResidue.lean) composes the connecting
map $H^1(i_*W)\to H^2(N)$ with the surface trace. For injectivity, pull
back the sequence along a map with zero pairing. The extension lemma
then lifts this map to $G(N)$. Ideal annihilation forces the lift to
vanish. For surjectivity, factor the desired functional through the
boundary of the presentation of $i_*M$. Surface duality gives a map
from its kernel to $N$, and tensor adjunction descends it to a map
$i_*M\to i_*W$. [Closed immersion transport](Surfaces/Eff/ClosedResidue.lean)
proves full faithfulness on coherent sheaves and transfers this pairing
to $D$.

#### Coherent presentations (proved)

Choose a finite plane projection $g:X\to\mathbf P^2_k$ of the normal
projective surface. On each [regular plane chart](Surfaces/Eff/ProjectionNormal.lean)
the finite algebra is [reflexive](Surfaces/Eff/PlaneReflexive.lean).
Indeed, at a prime of height at least two, divide by a nonzero element
of the prime. An associated prime of the quotient over the base would
lie under a prime of at least the same height associated to the quotient
upstairs, contradicting normality. The depth criterion gives reflexivity.
Over a regular ring of dimension at most two this gives projectivity,
so $g$ is flat.

Write $B=g_*\mathcal O_X$. Present $B^\vee$ by finite sums of inverse
twists. Applying internal Hom into $\mathcal O(-n)$ identifies $B(-n)$
with a kernel between sums of twists. For large $n$, the source has
zero $H^1$ and the target has zero $H^0$. Thus
[negative vanishing](Surfaces/Eff/PlaneNegative.lean) holds for
$g^*\mathcal O(-n)$ by the projection formula and affineness.
High positive twists of any coherent sheaf are generated by finitely many
sections. Untwisting yields a [coherent surjection](Surfaces/Eff/CartierPresentations.lean)
from a sheaf with zero $H^1$. Apply this to $i_*M$.

#### Exceptional divisor sequence (checked)

Let $X$ be the point blowup, $I=\mathcal O_X(-E)$, $N$ its dualizing
sheaf and $T=N\otimes I^\vee$. For the closed immersion $i:E\to X$
used in R7f, [RationalModel.exceptional_sequence](Surfaces/Eff/ExceptionalSequence.lean)
proves
$$
0\longrightarrow N\longrightarrow T\longrightarrow i_*i^*T\longrightarrow 0.
$$
It applies at any closed point of a rational model.

[The projection formula](Surfaces/Eff/IdealRestriction.lean) identifies
the restriction kernel with the image of ideal multiplication. The
kernel of $N\to T$ is annihilated by $I$, hence is a pushforward from
$E$. Its $H^2$ vanishes by the two-affine cover of the curve. Surface
duality then forces its inclusion into $N$ to be zero. This proves
[injectivity and exactness](Surfaces/Eff/DivisorSequence.lean) even when
$N$ is not invertible. [Neighborhood comparison](Surfaces/Eff/DivisorNeighborhood.lean)
transfers the sequence from the global divisor to the scheme over the
chosen affine neighborhood, retaining its full scheme structure.

For $N_0=N$ and $N_{n+1}=\ker(N_n\to i_*i^*N_n)$, the
[power calculation](Surfaces/Eff/DivisorPowers.lean) gives
$$
N_n\simeq I^n\otimes N,\qquad
i^*N_n\simeq i^*(I^{n+1})\otimes i^*T.
$$
Thus the high-order input in R7f concerns a positive twist by the
exceptional ideal.

In P3, [change of constants](Surfaces/Eff/PencilConstants.lean) and
[finite duality](Surfaces/Eff/PencilDuality.lean) identify the pushforward
of $W=i^*T$ with $B^\vee(-2)$, using the presentations for Cartier
adjunction. The [twist formula](Surfaces/Eff/PencilSummands.lean) gives
$\pi_*i^*N_n\simeq\mathcal O(n-1)\oplus\mathcal O(n)^{d-1}$.
Thus $H^1(E,i^*N_n)=0$ for every $n\ge 0$.

#### Relative vanishing on the blowup (proved)

Let $f$ be the point blowup, $I$ its exceptional ideal and $V=f^{-1}(U)$
for an affine neighborhood $U$ of the center. For every coherent $N$ on
the blowup, [RationalModel.point_serre](Surfaces/Eff/PointSerre.lean) proves
$$
H^1(V,(I^n\otimes N)|_V)=0\qquad(n\gg 0).
$$
The [blowup charts](Surfaces/Eff/BlowupAmple.lean) give sections of $I|_V$
whose affine nonvanishing loci cover $V$. Hence high twists of $N|_V$
are generated by finitely many sections. The vanishing follows from
[rational_generated_one](Surfaces/Eff/RationalGenerators.lean).
For dualizing $N$, the power calculation transfers this result to $N_n$.
This step uses neither Cartier presentations nor regularity of the blowup.

#### Principalization at exceptional divisorial centers (proved)

For a nonzero ideal $I$ on a rational model $Y$,
[principal_at_exceptional_centers](Surfaces/Eff/ValuationCenters.lean)
chooses a normal principalizing modification $g:Z\to Y$ and a tower
$f:X\to Y$ of singular closed point blowups. The pullback of $I$ is
principal at every singular closed center on $X$ of a codimension-one
point of $Z$ outside the preimage of the isomorphism locus of $g$.
These points form a finite set. The valuative criterion gives a unique
lift of each local spectrum to every stage of the tower.

[The termination argument](Surfaces/Eff/ResidualTower.lean) keeps the
total transform factored as a residual ideal times a locally principal
factor. At a bad marked center, blow up and divide the residual transform
by one copy of the exceptional ideal. The residual ideals in the marked
local rings increase weakly, and Nakayama gives strict increase over
the chosen center. The finite product of ideal lattices satisfies ACC.

#### R7g. Principalization at all singular closed points (proved)

[graph_detects_bad_stalk](Surfaces/Eff/GraphCenters.lean) takes the
closure of the generic graph in $X\times_Y Z$. If the total transform
is nonprincipal at a closed point $x$ of $X$, the graph fiber over $x$
is infinite. Otherwise Zariski's Main Theorem and normality give a local
isomorphism, so principality descends from the graph.

The fiber has a nonclosed image point $z$ on $Z$. Indeed its image is
closed, and a closed subset consisting of closed points is finite here.
The projection of $\{x\}\times_Y Z$ to $Z$ is finite, so a finite image
would force a finite fiber. A bad stalk lies over the complement of the
isomorphism locus of $g$. Thus $z$ is nongeneric and has codimension one.
The graph projection to $Z$ is an isomorphism near $z$ and gives the
required map from its local spectrum with center $x$.

[RationalModel.simultaneous_at_singular](Surfaces/Eff/GraphCenters.lean)
concatenates towers for finitely many ideals. Singular points map to
singular points at each step, preserving the earlier conclusions.
This principalization result works over any field. The dualizing
comparison on the same tower still uses an infinite field.

#### R7g. Canonical invertibility (proved)

[The chart calculation](Surfaces/Eff/ChartGeneration.lean) pulls the
comparison epimorphism back to $\operatorname{Spec}\mathcal O_{X,x}$.
On an ideal chart over $R$, taking sections gives a surjection from
$\mathcal O_{X,x}\otimes_R I$. The elements $1\otimes i$ generate the
target. If the total transform of $I$ is principal at $x$, this gives
rank-one freeness whenever the target is nonzero and torsion-free.

[The upstairs calculation](Surfaces/Eff/LocalDualizing.lean) identifies
the dualizing sheaf with one presented by nonzero ideals. Flat localization
of each inclusion $J\hookrightarrow R$ proves torsion-freeness, and the
injection of $R$ into its local ring proves nonvanishing. Applying the
chart calculation on the principalizing tower gives freeness at all
singular closed points.

[Regular points and assembly](Surfaces/Eff/RegularDualizing.lean) use
reflexivity of the finite projection dual. Localization preserves
reflexivity, and finite reflexive modules over regular local rings of
dimension at most two are free. The embedding into the local ring and
nonvanishing give rank one. The maximal ideals on each chart give closed
points of the surface, so the local criterion for invertible modules
applies. The three chart tests give invertibility of the dualizing sheaf.

**Checked conclusion.** For an infinite base field,
`RationalModel.canonical_tower` constructs a tower of singular point
blowups ending in a rational model with a canonical line bundle.
Separably closed fields satisfy the infinitude hypothesis.

#### R7h. Crepancy and double points (proved)

Let the ground field be infinite and let the rational model admit a
canonical line bundle. [CrepantPoint](Surfaces/Eff/CrepantPoint.lean)
shows that its pullback remains canonical after any tower of blowups
at singular closed points. The surjective comparison is an isomorphism
away from the centre, so its kernel in the line bundle vanishes by
integrality.

[Degree and constants](Surfaces/Eff/ExceptionalDuality.lean) are now
available for the same residue field structure on the exceptional curve.
Write $e$ for the embedding dimension. The exceptional pencil has degree
$e-1$, and the quotient by constants is a sum of $e-2$ copies of
$\mathcal O(-1)$. After duality and the first twist these summands
give $e-2$ independent sections. Crepancy and adjunction identify the
twisted dualizing sheaf with the trivial line. Exact constants therefore
give [$e-2\le 1$](Surfaces/Eff/PencilBound.lean).

[DoublePoint](Surfaces/Eff/DoublePoint.lean) proves that every singular
point is closed and has $e=3$, also on every subsequent model. The
exceptional pencil has degree two and the unit inclusion splits as
modules with quotient $\mathcal O(-1)$.

#### R7i. Local branches and quadratic transforms (proved)

[SingularSet](Surfaces/Eff/SingularSet.lean) proves that the singular
points away from a blowup centre correspond bijectively with unchanged
stalks. It also proves finiteness for a J-2 base field by checking
openness of the regular locus on affine charts.

[LocalDescent](Surfaces/Eff/LocalDescent.lean) defines a step from a
singular stalk to a singular stalk above it, up to ring isomorphism.
If there is no infinite branch, the relation has an ordinal rank.
A blowup replaces one rank with finitely many strictly smaller ones.
The multiset order is well-founded and counts repeated ranks separately.
Thus finite singular sets and local termination imply
[DoublePointDescent](Surfaces/Eff/DoublePointDescent.lean).

[DoublePointChart](Surfaces/Eff/DoublePointChart.lean) realizes each step
on one of three charts. Write $\mathfrak m=(x_0,x_1,x_2)$ in the normal
two-dimensional local ring $R$. For some $i$ the next singular ring is
isomorphic to a localization of $R[x_j/x_i:j\ne i]$ at a maximal ideal
over $\mathfrak m$. Its maximal ideal again needs three generators.

#### R7j. Finiteness over arbitrary fields (proved)

[GenericRegular](Surfaces/Eff/GenericRegular.lean) descends a nonempty
regular open along injective integral extensions of domains when the
map is flat or when it is finite over a Noetherian base. In the finite
case the flat locus is open and contains the generic point. In both
cases the integral map sends the complement of the regular flat open
to a proper closed subset of the base.

[GenericField](Surfaces/Eff/GenericField.lean) applies this twice to a
finite-type domain $A$ over a field $k$. Choose a prime over zero in
$A\otimes_k\bar k$. Its finitely many generators are defined over a
finite extension $L/k$. The quotient over $\bar k$ has a nonempty
regular open by the perfect-field theorem. Descend first along the flat
extension from the quotient over $L$, then along the finite injection
from $A$ into that quotient.

[FieldJ2](Surfaces/Eff/FieldJ2.lean) proves that every field is J-2.
At a regular prime $P$ of a finite-type algebra $R$, spread generators
of $PR_P$ to obtain a bound of $\operatorname{ht}P$ generators nearby.
On a nonempty regular open of $V(P)$ the dimension inequality for the
quotient then gives regularity of the ambient local rings. Stability
under generalization and the Noetherian openness criterion finish the
proof. No restriction on the imperfection degree enters.

[FiniteDoublePoints](Surfaces/Eff/FiniteDoublePoints.lean) proves
`RationalModel.finite_singularities` and isolates each singular point
in an affine neighbourhood over any ground field.

#### R7k. Termination along a branch (checked in Lean)

The [branch proof](DOUBLE_POINT_TERMINATION.md) starts from the exact
`DoublePointStep` relation. After expressing the first stalk as a
hypersurface in a regular local ring of dimension three, the exceptional
degree gives quadratic order. The rank-two and double-line computations
of [Stacks §54.12](https://stacks.math.columbia.edu/tag/0BGB) give a
tail with a fixed denominator $x$ on any hypothetical infinite branch.

[DoublePointStep.bounded_quadratic_equation](Surfaces/Eff/DoublePointEquation.lean)
supplies a hypersurface equation of order exactly two and the K3 bound.
[ExceptionalSquare](Surfaces/Eff/ExceptionalSquare.lean) computes the
length of the second layer as $3+2=5$ using the split pencil.
[QuadraticLayer](Surfaces/Eff/QuadraticLayer.lean) proves that an
equation in $\mathfrak m^3$ would preserve all six quadratic monomials.

For the chosen equation $f$, the ambient ideal generated by $f$ and its
absolute derivatives contains $\mathfrak m^N$. On a fixed chart the
transformation $D\mapsto xD$ removes one factor of $x$ at each step.
A tail of length $n$ ending at a singular equation forces $x^n$ outside
the Jacobian ideal of the starting equation. Thus $n<N$ uniformly in
$x\in\mathfrak m$. This avoids completion.

[StrictTransform](Surfaces/Eff/StrictTransform.lean) identifies the surface
chart with the ambient chart modulo $f'=f/x^2$ by clearing denominators.
It also proves $f'\notin xC$ for a parameter $x$.
[DoublePointStep.strict_transform](Surfaces/Eff/LocalStrictTransform.lean)
transports any quadratic presentation of the parent to a localized
equation for the child.

[ExceptionalPlane](Surfaces/Eff/ExceptionalPlane.lean) identifies the
closed fibre of the ambient chart with $F[U,V]$ in coordinates and
computes the reduction of the divided equation as $q(1,U,V)$.
[DoublePointStep.regular_transform](Surfaces/Eff/RegularThreefoldChart.lean)
proves that the ambient local ring at the child is again regular of
dimension three, the denominator remains a parameter, and the child
equation has order exactly two.

[ConicGradient](Surfaces/Eff/ConicGradient.lean) proves that at a singular
child the dehomogenized conic belongs to the square of the point ideal.
[RankTwoPersistence](Surfaces/Eff/RankTwoPersistence.lean) shows that
a nondegenerate binary restriction forces arbitrarily long tails with
the same denominator, contradicting K3.
[DoublePoint.branch_double_line_at](Surfaces/Eff/BranchDoubleLine.lean)
therefore gives $f\equiv a z^2\pmod{\mathfrak n^3}$ with $a$ a unit in
any carried presentation on an infinite branch for $p>2$.

[The double-line calculation](Surfaces/Eff/TripleRoot.lean) reaches a
persistent denominator in at most two steps. Normality at the selected
child excludes a vanishing cubic, and differentiation on the exceptional
plane detects multiple roots over arbitrary residue fields.
[BranchTermination](Surfaces/Eff/BranchTermination.lean) constructs tails
of all finite lengths, contradicts K3 and applies
`regularCase_of_branch_termination` for $p\ge7$.

**R8.** [HeightCover.resolve_of_regular](Surfaces/Eff/MaximalModel.lean)
checks dimension, properness and constants of the composite modification.
[RationalSurfaceResolution.heightOne](Surfaces/Eff/RationalAssembly.lean)
applies R7 to the maximizing model and supplies the exact input to R1.
[RedAudit](RedAudit.lean) exercises the resulting scheme-theoretic conclusion.
[CanonicalRationalResolution.rational](Surfaces/Eff/CanonicalResolution.lean)
composes the tower with a regular modification of its final surface.
The alternative entry point `regularCase_of_double_point_descent` uses only the descent hypothesis above.

## Scope

The [local proof using completion](HEIGHT_ONE_RESOLUTION.md) remains a
fallback for boundedness. Defer its differential trace estimate and
descent from completed local rings. The [earlier numerical branches](DEVELOPMENT.md)
and the separate general resolution assumption in [Eff](EFF_ASSUMPTIONS.md)
are outside the dependency chain for this proof.
