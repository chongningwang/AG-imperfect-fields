# R7k. Termination of branches of rational double points

**Status.** Natural-language proof for the last input to
[`regularCase_of_branch_termination`](Surfaces/Eff/FiniteDoublePoints.lean).
The Lean development through R7j supplies the geometric hypotheses.
[DoublePointStep.bounded_quadratic_equation](Surfaces/Eff/DoublePointEquation.lean)
checks the presentation and quadratic order in K2 and the fixed-parameter
bound in K3. [DoublePointStep.strict_transform](Surfaces/Eff/LocalStrictTransform.lean)
checks transport to a chosen presentation and the localized chart quotient.
[DoublePointStep.regular_transform](Surfaces/Eff/RegularThreefoldChart.lean)
checks regularity, dimension and quadratic order at the child.
[DoublePoint.branch_double_lines](Surfaces/Eff/BranchDoubleLine.lean)
checks K4 for $p>2$. [TripleRoot](Surfaces/Eff/TripleRoot.lean) and
[BranchTermination](Surfaces/Eff/BranchTermination.lean) complete K5 and K6.
The local proof works over every infinite field of characteristic $p>2$.

The local calculation follows [Stacks, Rational double points, §54.12](https://stacks.math.columbia.edu/tag/0BGB).
There the persistent-coordinate argument produces an arc, which is
treated over the completion using normality of the completed ring.
Here the initial ring is essentially of finite type over a field.
This allows a different last step. An ideal of **absolute** derivatives
contains a power of the maximal ideal. Each successive blowup on a fixed
chart forces another factor of the chart parameter into its image.
The two bounds contradict each other after finitely many steps.

## K1. What needs to be proved

Fix a separably closed field $k$ of characteristic $p\ge 7$. Write $[A]$
for the isomorphism class of a commutative ring. A step $[A]\to[B]$
means `DoublePointStep k [B] [A]` in [LocalDescent](Surfaces/Eff/LocalDescent.lean).
Thus $A$ represents the singular stalk at a closed point of a rational
model with a canonical line bundle, and $B$ represents a singular stalk
over that point on its blowup.

**Theorem.** There is no sequence $s\colon\mathbb N\to\mathrm{StalkClass}$
with $\mathrm{DoublePointStep}_k(s_{i+1},s_i)$ for all $i$.

Suppose such a sequence exists. Start with a representative $A_0$ of
$s_0$. Given a representative $A_i$, transport the next blowup to it
along a ring isomorphism with the source of a witness for the step.
A local ring isomorphism takes the maximal ideal to the maximal ideal,
so it identifies the Rees algebras, blowups and their local rings.
Localizing the witness surface at the centre commutes with blowing up
and preserves the stalks above it. Thus we may choose successively actual
local maps $A_i\to A_{i+1}$, with $A_{i+1}$ the local ring at a singular
closed point above the closed point of $\operatorname{Spec} A_i$.
Equivalently one may carry this out for each finite prefix, extending
the chosen prefix at each step. Equality in Lean's quotient by ring
isomorphism gives a ring isomorphism because that relation is already
an equivalence relation. No compatibility with a chosen $k$-structure
is required of these isomorphisms.

We use the following facts.

* Each $A_i$ is a two-dimensional normal local domain essentially of
  finite type over a field. Its embedding dimension is three by
  [DoublePoint](Surfaces/Eff/DoublePoint.lean). Each point blowup is
  normal by [RationalModel.point](Surfaces/Eff/RationalTower.lean).
  In particular normality holds at the generic points of the exceptional
  curve, even though these are not centres of the branch.
* The exceptional scheme of the first blowup has tautological line
  of Euler degree two over the residue field by
  [RationalModel.exceptional_degree](Surfaces/Eff/ExceptionalDegree.lean).
  The invertible ideal of the exceptional divisor restricts to this
  line. The degree is computed with the residue action from the centre.
## K2. The equation and its charts

Write $A=A_0$ and $F=\kappa(A)$. Present $A$ as a quotient of a
localization $T$ of a polynomial ring over $k$ at a maximal ideal.
If $\dim T=d$, the kernel contains $d-3$ elements whose linear parts
form a basis of the kernel on cotangent spaces. They extend to a regular
system of parameters of $T$. Killing them gives a regular local ring
$(S,\mathfrak n)$ of dimension three. The remaining kernel is a nonzero
prime of height one, by the dimension bound for a prime and its quotient.
It is principal since [regular local rings are factorial](https://stacks.math.columbia.edu/tag/0AG0).
Thus
$$
 A=S/(f),\qquad 0\ne f\in\mathfrak n^2.
$$

[The Lean proof](Surfaces/Eff/SurfacePresentation.lean) minimizes the
embedding dimension of a regular presentation. Any linear relation
would give a smaller one by killing a parameter. To show the remaining
kernel $I$ is principal, use normality of the surface to get depth two.
The depth lemma for $0\to I\to S\to A\to0$ gives depth at least three
for $I$. A maximal Cohen–Macaulay module over a regular local ring is
free, and a nonzero free ideal in a domain has rank one.

**Quadratic order.** Let $I$ be the point ideal on an affine
neighbourhood, $E$ the exceptional scheme and $L$ its tautological line.
The rational blowup calculation identifies $I^2/I^3$ with
$H^0(E,L^2)$ as modules over the affine ring. For the finite pencil
$\pi:E\to\mathbf P^1_F$ we have $L=\pi^*\mathcal O(1)$ and
$\pi_*\mathcal O_E\simeq\mathcal O\oplus\mathcal O(-1)$.
The projection formula gives
$$
 \pi_*L^2\simeq\mathcal O(2)\oplus\mathcal O(1).
$$
Thus the section space has dimension $3+2=5$ over $F$. The scalar map
from the affine ring factors through its residue field by the same map
that defines the pencil's base structure. Hence this dimension is the
module length of $I^2/I^3$. This argument works for a nonreduced $E$.
See [ExceptionalSquare](Surfaces/Eff/ExceptionalSquare.lean).

Localization at the point preserves the quotients by $I^2$ and $I^3$.
If $f\in\mathfrak n^3$, both quotients would therefore be isomorphic
to the corresponding quotients of $S$. For regular parameters $x,y,z$,
the [associated graded ring of $S$](https://stacks.math.columbia.edu/tag/00NN)
is $F[X,Y,Z]$. The lengths of $S/\mathfrak n^2$ and $S/\mathfrak n^3$
are $1+3=4$ and $1+3+6=10$. Their difference would give length six for
$I^2/I^3$, a contradiction. Thus $f\in\mathfrak n^2\setminus\mathfrak n^3$.
Write $q$ for its nonzero initial quadratic. See
[QuadraticLayer](Surfaces/Eff/QuadraticLayer.lean) and
[RationalModel.equation_not_cubic](Surfaces/Eff/DoublePointEquation.lean).

**Quotient on a chart.** Choose $x\in\mathfrak n\setminus\mathfrak n^2$.
Its image $\bar x$ in $A$ is nonzero since $f\in\mathfrak n^2$.
Set $C=S[\mathfrak n/x]$. The natural map
$$
 C\longrightarrow A[\mathfrak m/\bar x]
$$
is surjective because every numerator in $\mathfrak m^n$ lifts to
$\mathfrak n^n$. The element $t=f/x^2$ lies in $C$ and maps to zero
by cancellation of $\bar x^2$. Conversely, suppose $a/x^n$ maps to
zero, with $a\in\mathfrak n^n$. As $A$ is a domain, $a\in(f)$.
Write $x^2a=fb$. Multiplicativity of order in the regular local ring
gives $b\in\mathfrak n^n$, including the case $b=0$. Consequently
$$
 a/x^n=t\,(b/x^n)\in(t).
$$
This proves the chart isomorphism for all $n$, including $0$ and $1$.
Also $t\notin xC$, since $t=xa/x^n$ would imply $x^nf=x^3a$, whose
two sides have orders $n+2$ and at least $n+3$. These statements are
checked in [StrictTransform](Surfaces/Eff/StrictTransform.lean).

[LocalStrictTransform](Surfaces/Eff/LocalStrictTransform.lean) localizes
the isomorphism at a closed point of the surface chart and its preimage
in the ambient chart. It also verifies that a chart meeting the closed
fibre has denominator of order one. Indeed, $x\in\mathfrak n^2$ would
give $x=x^2w$ on the chart, making $x$ a unit by cancellation. Thus any
quadratic presentation of the parent can be used to obtain a presentation
of the child by the transformed equation.

**Ambient coordinates.** Complete $x$ to regular parameters $x,y,z$.
Put $u=y/x$, $v=z/x$, so $C=S[u,v]$. The associated graded ring
of $S$ is $F[X,Y,Z]$. Evaluate it at $(1,U,V)$. For $a\in\mathfrak n^n$
send $a/x^n$ to the evaluation of its degree-$n$ class. If
$a/x^n=b/x^m$, then $ax^m=bx^n$. Taking degree $n+m$ classes and
evaluating gives the same answer because $X$ maps to one. Clearing a
common denominator also verifies addition, and multiplication follows
from the graded product rule. This is [specialize_chart](Surfaces/Eff/ChartSpecialization.lean).

The resulting homomorphism kills $x$, reduces coefficients modulo
$\mathfrak n$, and sends $u,v$ to $U,V$. Conversely $C/xC$ is generated
by the two ratios over $F$ since $\mathfrak n C=xC$. Sending $U,V$ to
their classes defines an inverse. Thus $C/xC\simeq F[U,V]$, and taking
$n=2$ gives the reduction $q(1,U,V)$ of $t$. See
[exceptional_plane](Surfaces/Eff/ExceptionalPlane.lean).

At any closed point of this plane, the local ring of $C$ modulo $x$
is a localization of $F[U,V]$ at a maximal ideal. It is regular of
dimension two. Since $x$ is a nonzerodivisor, regularity lifts to the
ambient local ring and its dimension is three. The regular quotient
also shows that $x$ remains a parameter. This proof works for arbitrary
residue extensions at the closed point.
[RegularThreefoldChart](Surfaces/Eff/RegularThreefoldChart.lean) combines
these facts with the child order calculation, including for the last
singular point of a finite branch.

At a rational point of the exceptional plane we can translate $u,v$
by lifts of its coordinates in $S$. The local ambient ring $S'$ has
regular parameters $x,u,v$ after translation. Indeed these generate
its maximal ideal, and the quotient by the nonzero prime element $x$
is regular of dimension two. The surface is singular there exactly
when $f'$ has zero linear part. More generally a point regular on the
exceptional conic is regular on the surface, since lifting generators
of the maximal ideal of the curve and adjoining $x$ suffices.
These arguments also apply to the other two charts. All coefficient
computations below use lifts of finitely many residue classes. They
require no coefficient field in a local ring.

## K3. A fixed parameter rules out an infinite tail

**Lemma.** Suppose that, starting at some stage with a presentation
$A=S/(f)$ as in K2, every subsequent centre can be followed using the
same element $x$ as chart denominator, and $x$ is a parameter of every
successive ambient local ring. Suppose each transform is obtained by
dividing by $x^2$. Such a tail is finite.

Let $P=\mathbf F_p$. In $A$ form the ideal
$$
 J=(D(f)\bmod f\mid D\in\operatorname{Der}_P(S,S)).
$$
First we prove $\mathfrak m^N\subseteq J$ for some $N$.

**Detection of regularity.** Every field of characteristic $p$ is
[formally smooth over $P$](https://stacks.math.columbia.edu/tag/0322).
For a local $P$-algebra $(B,\mathfrak b,L)$ this gives a section
$L\to B/\mathfrak b^2$ of the residue map. Projecting onto its
square-zero summand gives a $P$-derivation
$B\to\mathfrak b/\mathfrak b^2$ sending each element of $\mathfrak b$
to its linear part. In particular any nonzero linear part is detected
by some $P$-derivation to $L$.

We need to lift detection to $S$-valued derivations. The module
$\Omega_{S/P}$ is free, possibly of infinite rank. To see this, repeat
the polynomial presentation of K2 for the regular local ring $S$ itself,
also if $S$ is a later ambient chart. In a regular polynomial local ring
$T$ mapping onto $S$, select elements $h_1,\ldots,h_r$ of the kernel
with independent linear parts spanning its image on cotangent spaces.
The quotient by these elements is regular of dimension $\dim S$ and
surjects onto $S$, so the remaining prime is zero. Now $\Omega_{T/P}$
is free by localization and the polynomial formula, using a vector-space
basis of $\Omega_{k/P}$. The preceding square-zero argument applied to
$T$ shows that the $dh_j$ are independent modulo the maximal ideal.
Some finite $r\times r$ minor is a unit. Elimination on these pivot
coordinates makes the quotient of $\Omega_{T/P}\otimes_T S$ by the
$dh_j$ free, as asserted. Only finitely many coordinates occur in the
relations, regardless of the imperfection degree.

For a nonmaximal prime of $A$ let $Q$ be its preimage in $S$.
Normality makes the localization of $A$ regular, since its dimension
is at most one. The local ring $S_Q$ is regular, and $f$ has nonzero
linear part there. Otherwise its quotient by the nonzero element $f$
would have unchanged embedding dimension and strictly smaller dimension.
The square-zero argument detects $f$ by a derivation to $\kappa(Q)$.
Restrict it to $S$. Some coordinate of $df$ in the free basis just
constructed is outside $Q$, and the coordinate projection gives an
$S$-valued derivation with $D(f)\notin Q$. Thus no nonmaximal prime
of $A$ contains $J$. Since $f\in\mathfrak n^2$ we have $J\subseteq
\mathfrak m$. Noetherianity gives the required power containment.

**Transformation.** Extend $D$ to the fraction field. The derivation
$D'=xD$ preserves $C$ because
$$
 D'(y/x)=D(y)-(y/x)D(x)
$$
and likewise for $z/x$. It preserves every localization of $C$ by the
quotient rule. Differentiating $f=x^2 f'$ gives
$$
 D(f)=2xD(x)f'+xD'(f').
$$
Write $J_S(f)$ for the inverse image of $J$ in $S$, generated by
$f$ and all $D(f)$. The displayed identity gives
$J_S(f)S'\subseteq xJ_{S'}(f')$ in the next ambient local ring.
If $x^n\in J_S(f)$ and $n>0$, cancellation gives
$x^{n-1}\in J_{S'}(f')$. After $n$ steps this would put $1$ in the
last Jacobian ideal, impossible since the last equation lies in the
square of the maximal ideal. Thus $x^n\notin J_S(f)$, so $n<N$.

[ChartDerivative](Surfaces/Eff/ChartDerivative.lean) proves this as
`Tail.length_lt`. [FixedChart](Surfaces/Eff/FixedChart.lean) supplies
the step for localized blowup charts. [AbsoluteSmooth](Surfaces/Eff/AbsoluteSmooth.lean)
uses projectivity of differentials to split the conormal map without
assuming finite absolute differential rank.
[JacobianDetection](Surfaces/Eff/JacobianDetection.lean) proves the
power containment and combines it with the bound.

Only the first equation needs a power containment. Each later equation
is the transform of its predecessor, so the proof requires no invariance
under a change of presentation. Using
derivations relative to $k$ would leave a gap. For example, for
$a\in k\setminus k^p$ the field $k[t]/(t^p-a)$ is regular while its
relative equation derivative vanishes.

## K4. Rank at least two

Suppose an infinite branch admits a nondegenerate binary restriction
at some stage. With lifted coefficients write the equation as
$$
 f=ay^2+byz+cz^2+x(dx+ey+hz),\qquad 4ac-b^2\in R^\times.
$$
[BinaryRestriction](Surfaces/Eff/BinaryRestriction.lean) translates
$y,z$ by multiples of $x$ to kill both mixed terms involving $x$.
The polar matrix is invertible, so this works exactly over $R$.
Write $d$ for the resulting coefficient of $x^2$.

[ChosenChart](Surfaces/Eff/ChosenChart.lean) contracts the square of
the localized maximal ideal to the square of the chart point ideal.
Thus the dehomogenized conic lies in the square of the corresponding
ideal on the exceptional plane. Both partial derivatives vanish there.
[ConicGradient](Surfaces/Eff/ConicGradient.lean) uses Euler's identity
to recover all three homogeneous partial derivatives. In particular
$$
 2aY+bZ=bY+2cZ=0.
$$
Hence $Y=Z=0$ and only the $x$-chart is possible. The conic equation
then forces $d\in\mathfrak n$. This argument works over the residue
field of the point without splitting the conic.

[RadicalPoint](Surfaces/Eff/RadicalPoint.lean) identifies the centre
as $(x,u,v)$ with $u=y/x$ and $v=z/x$. The transformed equation is
$au^2+buv+cv^2+d$. Since $\mathfrak n C=xC$ on this chart, the last
term is divisible by $x$. The child has order two by K2, so $d/x$
belongs to its maximal ideal. Expanding it in $x,u,v$ and repeating
the translation preserves the binary restriction.
[RankTwoPersistence](Surfaces/Eff/RankTwoPersistence.lean) now gives
tails of every finite length with the original denominator $x$,
contradicting K3.

When $2$ is a unit, [DoubleLine](Surfaces/Eff/DoubleLine.lean)
deduces the remaining form directly. Every binary principal minor
vanishes in the residue field in every parameter system. If all
diagonal coefficients vanished, these minors would force all cross
coefficients to vanish too, contrary to quadratic order. Choose a unit
diagonal coefficient and complete its square. In the new parameters
the minors force both remaining diagonal coefficients and then the
last cross coefficient to vanish modulo $\mathfrak n$. Thus
$f\equiv a z^2\pmod{\mathfrak n^3}$ for a unit $a$.
[DoublePoint.branch_double_line_at](Surfaces/Eff/BranchDoubleLine.lean)
applies this to the presentation carried along the branch.

## K5. The double line

Let $f=A z^2+r$ with $A$ a unit and $r\in\mathfrak n^3$.
The $z$-chart has no point on the exceptional fibre of the strict
transform, since its equation reduces to a unit. Interchange $x,y$ if
necessary. On the $x$-chart write $U=y/x$, $V=z/x$. The equation at
the singular child is
$$
 t=A V^2+xH.
$$
We use the same letters for elements and their images. Denote the
maximal ideal of the ambient local ring at this child by $M$.
Since $t\in M^2$ and $x\in M\setminus M^2$, first $V\in M$ and then
$H\in M$. [BranchChart](Surfaces/Eff/BranchChart.lean) transports the
branch to this local equation and retains the hypotheses for K3 and K4.

**Two tangent tests.** Modulo $x$ the exceptional plane has coordinates
$U,V$ over the parent residue field. The derivative with respect to $V$
shows $V\notin(x)+M^2$. The derivative with respect to $U$ shows that
if $P(U)\in(x,V)+M^2$ for a polynomial of degree at most three with
coefficients from the parent, then $P'(U)\in M$. Indeed, clear
denominators outside the point ideal and differentiate on the plane.
Terms in its square have derivative in that ideal. The factor used
to clear denominators is a unit at the point.
[PlaneTangent](Surfaces/Eff/PlaneTangent.lean) proves these tests at
the actual point, regardless of its residue extension.

**Nonvanishing.** If $r\in\mathfrak n^4$, then $x\mid H$. In the
normal domain defined by $t$, we would have $x^2\mid V^2$ and consequently
$x\mid V$ by integral closedness. Lifting to the ambient ring gives
$V\in(x,t)\subseteq(x)+M^2$, a contradiction.
[Live.nonzero](Surfaces/Eff/CubicRoot.lean) applies at every stage.

**The first transform gives a linear factor.** Complete $x,V$ to
parameters $x,Y,V$ and write $H=d x+bY+hV$. By K4 the binary
restriction to $x,Y$ is degenerate, so $b\in M$. Completing the square
in $V$ by a translation by a multiple of $x$ eliminates $xV$. The
minor on $x$ and the new square coordinate then forces the new
coefficient of $x^2$ into $M$. Thus $H\in(x,V)+M^2$, and after the
translation the equation has the form $A Z^2+xR$ with $R\in M^2$.
See [CubicCoordinates](Surfaces/Eff/CubicCoordinates.lean).

Expand $R$ quadratically. Absorb its $Z^2$ term into the unit $A$ and
remove the mixed terms in $Z$ by another translation by $x$ times a
linear expression. The correction from squaring this translation
lies in $xM^3$. Renaming coordinates, we obtain
$$
 f=A z^2+x(b y^2+e xy+d x^2+r),\qquad r\in\mathfrak n^3.
$$
[FactoredCubic](Surfaces/Eff/FactoredCubic.lean) separates three cases.

* If $b$ is a unit, translate $y$ by $ex/(2b)$ to eliminate $e$.
* If $b$ is a nonunit and $e$ is a unit, use $ey+dx$ as the new
  denominator and $x$ as the second parameter. The term $bxy^2$ has
  order at least four.
* Otherwise absorb $by^2+exy$ into $r$, retaining the factor $x$.
  Nonvanishing forces $d$ to be a unit.

**Persistence in the first two cases.** Both give
$$
 f=A z^2+x(b y^2+d x^2)+r_4,\qquad b\text{ a unit},\quad
 r_4\in\mathfrak n^4.
$$
At a singular successor the dehomogenized cubic and its derivative
vanish by the tangent tests and $H\in(x,V)+M^2$ above. In the
$y$-chart this would give $bU+dU^3=b+3dU^2=0$ in the residue field.
Subtracting $U$ times the second expression from three times the first
gives $2bU=0$, an impossibility since then $b=0$.
In the $x$-chart we have $d+bU^2=2bU=0$, so $U$ and $d$ vanish
at the point. See [CubicDirections](Surfaces/Eff/CubicDirections.lean).

Now $x,U,V$ generate $M$. The image of $d$ is divisible by $x$, so
the equation becomes $A V^2+x(bU^2+xG)$. K4 forces $G\in M$ by the
minor on $x,V$. Expand $G$ linearly and absorb the term $x^2 hV$
by translating $V$ by $hx^2/(2A)$. Completing the square in $U$
restores the same form with the same denominator and a unit coefficient
of $xU^2$. This proves [Persistent.step](Surfaces/Eff/DoubleRoot.lean).

**The triple case.** The remaining equation is
$f=A z^2+x(d x^2+r)$ with $d$ a unit and $r\in\mathfrak n^3$.
The $x$-chart is impossible since the residue cubic there is a unit.
On the $y$-chart let $U=x/y$ and $V=z/y$. Then
$$
 t=A V^2+d y U^3+y^2 U G.
$$
The root condition gives $U=0$ in the residue field. Hence $y,U,V$
are parameters and $dyU^3$ has order at least four. Nonvanishing now
forces $G$ to be a unit. We are in the persistent case with denominator
$U$ and second parameter $y$. Thus
[Live.reaches_persistent](Surfaces/Eff/TripleRoot.lean) needs at most
two transforms from the original presentation. No splitting of a
binary cubic is needed.


## K6. Conclusion

[Persistent.tails](Surfaces/Eff/BranchTermination.lean) inducts on the
length of a finite tail starting at the persistent presentation of K5.
At length zero the equation has order two. Each successive step
preserves the denominator and scales absolute derivations as in K3.
Taking the length equal to the K3 bound at this presentation gives a
contradiction. This proves the theorem of K1.

For each prime $p\ge7$ it now suffices to specialize K1 to the fields
in [FiniteDoublePoints](Surfaces/Eff/FiniteDoublePoints.lean).
The already checked multiset argument uses finite singular sets,
so it applies even if one blowup creates several singularities.
The characteristic bound comes from the outer theorem. In Lean the
proof of the final application must introduce $7\le p$ **before**
supplying the branch theorem to `regularCase_of_branch_termination`,
since `RegularCase` packages that inequality as an implication.

## Review and implementation record

| ID | Claim reviewed | Decisive check |
| --- | --- | --- |
| K1 | The quantifier ranges over arbitrary chains of classes | Each witness can be transported by a ring isomorphism. All subsequent equations are chosen on the transported charts. |
| K2 | Quadratic order from the first exceptional degree | The split pencil gives five quadratic classes, while a cubic equation would leave six. |
| K3 | A fixed chart parameter bounds the tail | Absolute derivatives detect all nonclosed primes, and cancellation uses the domain at the last step. The exponent need not be uniform over all starting points. |
| K4 | Checked in Lean. Every stage has a double line for $p>2$ | The binary restriction is invariant under translations by multiples of the denominator. |
| K5 | Triple roots lead to double roots | The first transform gives a linear factor. In the triple case normality forces the next mixed cubic coefficient to be a unit. |
| K6 | Branch termination implies global termination | R7i and R7j supply the multiset descent and finiteness. |

**Alternatives considered.** [Lipman's resolution theorem](https://doi.org/10.2307/1971141)
and [Stacks, Lemma 54.12.3](https://stacks.math.columbia.edu/tag/0BGE)
give context for the local approach. The Stacks proof uses completion
in the persistent-coordinate case and works under different hypotheses.
The present proof uses the finite-type presentation in K3. It makes
no claim for general Nagata local domains. The global defect bound in
R5 supplies rationality, but vanishing of the modification defect on
rational models gives no strict decrease under the next blowup.
No new global bound is needed.
