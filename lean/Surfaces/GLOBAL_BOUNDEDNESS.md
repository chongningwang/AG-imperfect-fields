# A uniform bound for modifications of a height-one cover

This is the mathematical proof for [R3–R6 of the Red plan](RED_PLAN.md). The [degree reduction](Surfaces/Eff/HeightResolution.lean)
is in Lean. For the covers in the Red plan, Lean checks the
[regular-base comparison](Surfaces/Eff/RegularTwist.lean),
[zero action](Surfaces/Eff/PartsPullback.lean),
[uniform injectivity](Surfaces/Eff/PartsFrobenius.lean),
[uniform vanishing](Surfaces/Eff/UniformNegative.lean) and
[global dimension bound](Surfaces/Eff/FiniteDefect.lean).
The formal bound uses the exact constants of the cover and one chosen
ample class. [Global maximization](#global-maximization-in-lean)
gives affine rationality in Lean. The weighted local length calculation
below is an alternative written proof.
It replaces the completion and trace estimate in
[the local proof](HEIGHT_ONE_RESOLUTION.md) for covers of projective surfaces.

## Statement

Let $k$ be any field of characteristic $p>0$, $X$ a regular integral
projective surface over $k$, and $f:Y\to X$ finite dominant with $Y$
normal and integral. Assume $L=k(Y)$ satisfies $L^p\subseteq k(X)$.
Fix an ample line bundle $H$ on $X$ and set $A=f^*H$, ample on $Y$.

For every proper birational morphism $\pi:W\to Y$ with $W$ normal
integral, and all sufficiently large $m$ **independent of $W$**, we have
$$
H^1(W,\pi^*A^{-m})=0,\qquad
\dim_k H^0(Y,R^1\pi_*\mathcal O_W)\le h^2(Y,A^{-m}).
$$
Here $h^i$ denotes dimension over $k$. We need neither a degree bound
nor a finiteness assumption on $[k:k^p]$. A single choice of $m$ gives
a numerical bound for all modifications.

## 1. Frobenius acts by zero for a uniform twist

Write $F$ for absolute Frobenius. There is a morphism $g:X\to Y$
with $gf=F_Y$ and $fg=F_X$. Indeed on an affine $R\subseteq S$
describing $f$, each $t^p$ for $t\in S$ belongs to $\operatorname{Frac}R$
and is integral over $R$, hence belongs to $R$. This gives the backward
map on schemes by gluing. See also [RootFactor](Surfaces/Eff/RootFactor.lean).
We work with morphisms of schemes here since $g$ need not be $k$-linear.

Let $U\subseteq Y$ be a dense open over which $\pi$ is an isomorphism.
In $X\times_Y W$ formed using $g$, take the reduced closure of the
section over $g^{-1}U$ and normalize it to obtain $Q$. The projection
to $X$ is proper before normalization by base change. The closure is
of finite type over $k$, so normalization is finite. Thus the projections
$a:Q\to X$, $b:Q\to W$ satisfy $\pi b=ga$ and $a$ is a proper
birational morphism.

The pair $(f\pi,F_W)$ maps $W$ to the fiber product since
$gf\pi=F_Y\pi=\pi F_W$. On $\pi^{-1}U$ it lands in the section
and dominates it, as $f\pi$ is dominant. By integrality it therefore
factors dominantly through the reduced closure. Normality of $W$ gives
a lift $c:W\to Q$. In particular $bc=F_W$.

Put $N=\pi^*A^{-m}$. Then
$$
b^*N=a^*g^*f^*H^{-m}=a^*H^{-pm}.
$$
We have $a_*\mathcal O_Q=\mathcal O_X$ by normality and
$R^1a_*\mathcal O_Q=0$ by localization and
[Stacks, Lemma 54.8.7](https://stacks.math.columbia.edu/tag/0B4Q).
The latter input uses domination over a regular surface by point blowups
and vanishing for a single blowup. It requires no resolution of $Y$.
By Leray and the projection formula,
$$
H^1(Q,b^*N)\cong H^1(X,H^{-pm})=0
$$
for $m$ large by Serre duality on the regular projective surface and
Serre vanishing for $\omega_X\otimes H^{pm}$. Consequently the additive map
$F_W^*:H^1(W,N)\to H^1(W,N^p)$ is zero, since it factors through
this group by $b^*$ followed by $c^*$.

### Variant used in Lean for §§2–3

Choose a nonzero effective divisor $D$ in a positive power of $A$.
[UniformDerivative](Surfaces/Eff/UniformDerivative.lean) bounds the poles
of the coordinate derivatives on every height-one local ring by a fixed
divisor $E$. If a class represented by $w_i$ dies after taking powers,
there is a rational $a$ with $a-w_i^p$ of order at least $p m D$ at
the corresponding strict primes. At a prime with local equation $u$ for
$mD$, write $a=w_i^p+u^p v$ with $v$ regular. Each derivative satisfies
$d a=u^p d v$, so it belongs to $L(E-mD)$. These finite-dimensional
spaces decrease to zero, since the order at any fixed component of $D$
of a nonzero rational function is finite. Hence $a=b^p$ for large $m$.
The original bounds on the modification now imply that $b$ kills the
original class, including at exceptional primes. This proof gives a
uniform threshold without computing a numerical value for it.

## 2. One denominator for absolute differentials

Write $\Omega_E=\Omega^1_{E/\mathbf F_p}$. We claim there is an
$L$-basis of $\Omega_L$, an integer $e\ge 0$ and a nonzero section
$s\in H^0(Y,A^e)$ such that **every** coordinate $D_i:L\to L$
of the absolute differential satisfies
$$
sD_i(t)\in (A^e)_y\qquad(y\in Y,\ t\in\mathcal O_{Y,y}).
$$

To see this, the kernel of $L\otimes_k\Omega_k\to\Omega_L$ is
finite-dimensional over $L$. Present $L$ as the fraction field of
$k[x_1,\dots,x_n]/I$. In the localized conormal presentation, the
relations in $(L\otimes_k\Omega_k)\oplus\bigoplus_j L\,dx_j$
are spanned by the differentials of finitely many generators of $I$.
This proves the kernel assertion even when $\Omega_k$ has infinite rank.

Choose a $k$-basis of $\Omega_k$. A basis of the kernel involves only
finitely many of these basis elements. The images of all the others
are independent and can be extended to an $L$-basis of $\Omega_L$.
The finitely many omitted elements have only finitely many nonzero
coordinates in this basis. Hence all $D_i(k)$ together lie in the
$k$-span of a finite list of rational functions, including $1$.

Enlarge the list by the nonzero coordinates of the differentials of
algebra generators on a finite affine $k$-cover of $Y$. Choose $s$ so
that $sr$ is regular for every listed $r$. Indeed the common denominator
ideal is coherent and generically the unit ideal, so a sufficiently
ample twist is globally generated and has a nonzero section.
The product rule on each affine and the quotient rule for denominators
that are units at $y$ prove the claim.

## 3. Frobenius is injective for the same range after increasing m

Form the exact sequence
$$
0\to\mathcal O_W\xrightarrow{F}F_{W*}\mathcal O_W\to B\to0.
$$
In a field $L$ the kernel of $d:L\to\Omega_L$ is $L^p$.
Indeed, choose a maximal $p$-independent family over $L^p$. Its monomials
with exponents below $p$ form a basis, since an element outside the
generated field would have degree $p$ over it. Formal partial derivatives
in these generators are well defined on each finite subfamily because
the defining $p$-power relations have zero derivative. They are compatible
and detect every nonconstant monomial in the expansion.
On each local ring of $W$ the same kernel consists of its own $p$-th
powers, since any root in $L$ is integral and $W$ is normal.

Thus a section of $B\otimes N$ gives a rational differential with
values in $N^p$, locally represented by $dt\otimes\eta^p$ for a lift
$t$ and a frame $\eta$ of $N$. This is well defined because the scalar
action on $F_{W*}\mathcal O_W$ is through $p$-th powers and
$d(u^pt)=u^pdt$. The local kernel calculation gives injectivity into
these rational differentials.

Identify the generic fibers on $W$ and $Y$. At every codimension-one
point of $Y$, $\pi$ is an isomorphism nearby by proper birationality
and normality. Hence each coordinate of the differential multiplied
by $s$ is regular there as a section of $A^{e-pm}$ by §2.
By normality it extends across the remaining closed points of $Y$.
For $pm>e$ this line bundle has no nonzero global sections by ampleness.
All coordinates vanish, so $H^0(W,B\otimes N)=0$.

Tensor the sequence by $N$. The middle term identifies with
$F_{W*}N^p$ by the projection formula for a line bundle, and absolute
Frobenius is the identity on topological spaces. Thus the cohomology
map of §1 is injective. No coherence of $F_{W*}\mathcal O_W$ is needed.
Together with §1 this proves the uniform vanishing.

## 4. From vanishing to rational singularities

Since $\pi_*\mathcal O_W=\mathcal O_Y$, low-degree Leray gives
$$
0=H^1(W,N)\longrightarrow
H^0(Y,R^1\pi_*\mathcal O_W\otimes A^{-m})
\longrightarrow H^2(Y,A^{-m}).
$$
The higher direct image is coherent with finite support. Twisting leaves
its dimension of sections unchanged, equal to the sum of its stalk
lengths weighted by residue degrees over $k$. This proves the bound.

### Global maximization in Lean

Work over the exact field of constants $F$ of the cover. Choose a normal
projective modification $\pi:Z\to Y$ maximizing the dimension
$d(\pi)=\dim_F H^0(Y,R^1\pi_*\mathcal O_Z)$. The identity gives a candidate
and the uniform bound gives a maximum. For a further projective normal
modification $g:D\to Z$, choose an affine open $U$ of $Y$ containing the
nonisomorphism loci on the base of $\pi$ and $\pi g$, and the image under
$\pi$ of the corresponding locus for $g$. These are finite sets of closed
points by normality in codimension one and properness. Put $V=\pi^{-1}U$.

[Restriction near the support](Surfaces/Eff/SupportRestriction.lean)
and [affine comparison](Surfaces/Eff/AffineDefect.lean) give
$$
h^1_F(g^{-1}V,\mathcal O)=d(\pi g)\le d(\pi)=h^1_F(V,\mathcal O).
$$
The edge map from $H^1(V,\mathcal O)$ to $H^1(g^{-1}V,\mathcal O)$ is
injective since $g_*\mathcal O_D=\mathcal O_Z$. Hence it is surjective.
As $H^2(V,\mathcal O)=0$, the [Leray criterion](Surfaces/Eff/DefectCriterion.lean)
gives $H^0(V,R^1g_*\mathcal O_D)=0$. Since $V$ contains the support,
global sections vanish on $Z$ as well. Sections over any affine chart
extend by zero away from the finitely many support points in that chart.
Thus $H^1(g^{-1}A,\mathcal O)=0$ for every affine open $A$ of $Z$.

For an arbitrary proper normal modification, dominate its source by a
[normalized projective modification](Surfaces/Eff/NormalVanishingModel.lean)
using Chow's lemma. Injectivity of the degree-one edge map descends the
vanishing. Finally a modification defined on $A$ alone is an isomorphism
outside finitely many points closed in $Z$. [Glue by the identity](Surfaces/Eff/AffineRational.lean)
on their complement. This proves rationality on all affine charts directly.

### Alternative via local lengths

For a closed point $y$ of $Y$, every normal modification of
$\operatorname{Spec}\mathcal O_{Y,y}$ is an isomorphism off the closed
point. It spreads to a modification of $Y$ trivial off $y$ by
[Stacks, Lemma 54.6.1](https://stacks.math.columbia.edu/tag/0BFV)
and [Lemma 54.6.2](https://stacks.math.columbia.edu/tag/0BFW).
Normality holds off the fiber and on it by the local description.
Localization identifies the local $H^1$ with the stalk of the higher
direct image. Thus its length is at most $h^2(Y,A^{-m})/[\kappa(y):k]$.

Choose a local normal modification of maximal length, possible since the
identity is allowed. For any further normal modification, Leray adds
the contributions of its $R^1$ at the finitely many affected points,
weighted by residue degrees over $\kappa(y)$. Indeed the intermediate
direct image of the structure sheaf is the structure sheaf, and the
first modification has vanishing $R^2$ by the fiber dimension bound.
This is the exact sequence of Stacks, Lemma 54.8.1.
Maximality forces all these contributions to vanish. Applying the same
spreading argument at each closed point of the maximizing model proves
that its singularities are rational.

One can now use [Lemma 54.8.5](https://stacks.math.columbia.edu/tag/0B4P)
to reach rational singularities by normalized point blowups and continue
with the [rational singularity argument](HEIGHT_ONE_RESOLUTION.md).
Here the local rings are essentially of finite type over a field,
so they already admit dualizing complexes. The blowups from the bound
start over the original local ring and need no descent from its completion.
The boundedness step uses no completion. The cited treatment of rational
double points still uses properties of completions. Resolving rational singularities
remains a separate obligation.
