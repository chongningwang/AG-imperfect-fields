# Testing geometric normality after one Frobenius base change

Let $k$ be a field of characteristic $p>0$. Let $X$ be any $k$-scheme.
If $X_{k^{1/p}}$ is normal,
then $X_L$ is normal for every field extension $L/k$. In particular this
proves the implication in [Tanaka, Proposition 2.10(3)](https://arxiv.org/pdf/1903.10113#page=11)
used in Eff. We give a direct proof. We allow disconnected schemes and
infinite imperfection degree.

Eff and Geonormal both import `Surfaces.Inseparable.Normality.Scheme`.
The theorem name remains `Surfaces.Normality.rootNormality`.

## Divisibility on an arbitrary affine chart

On an affine open $\operatorname{Spec} A$, we use a
[ring criterion](Surfaces/Inseparable/Normality/Division.lean). Call a ring normal if each localization at a prime is an integrally closed
domain. Equivalently, the following implication holds for every $a,b$, every
positive integer $n$ and all coefficients in the ring.

$$
a^n=\sum_{i=0}^{n-1} c_i a^i b^{n-i}\quad\Longrightarrow\quad b\mid a.
$$

Indeed, divisibility can be checked at every maximal ideal. In a normal
local ring either $b=0$, in which case $a=0$, or $a/b$ is integral.

Conversely the implication passes to localizations. Write both elements
over a common denominator and cancel it by homogeneity. Choose a common
denominator $d$ for the coefficients. Replace $a$ by $da$ and $c_i$ by
$d^{n-i}c_i$ to get coefficients from the original ring. The lifted equality
holds after multiplication by some element $s$ of the multiplicative set.
Replacing both arguments by their multiples by $s$ multiplies the equation by
$s^n$, so it holds in the original ring. Apply divisibility there and cancel
the units in the localization.

In a local ring satisfying the implication, $a^2=0$ forces $a=0$. If $xy=0$,
then $x^2=x(x+y)$, so $x=(x+y)t$ and $y=(x+y)(1-t)$. One of $t,1-t$ is
a unit. Multiplying the corresponding equality by the other factor gives
$y^2=0$ or $x^2=0$. Thus the local ring is a domain. Clearing the denominator
in a monic equation for a fraction proves integral closedness.

Two consequences will be useful. First, $b^n\mid a^n$ implies $b\mid a$.
Second, normality passes to a union of subrings if each finite subset lies
in one normal subring, since the displayed equation involves only finite data.

## Dividing after Frobenius

Put $K=k^{1/p}$ and let $F$ be the perfect closure of $k$. Write
$B=K\otimes_k A$ and $C=F\otimes_k A$. Assume $B$ normal. The zero ring
is immediate, so assume $A\ne 0$. Identify $A\subset B\subset C$ by
faithful scalar extension. The ring $C$ is reduced by the
[geometric reducedness test](Surfaces/Red/Frobenius/Detection.lean#L58).
Indeed, if $(e_i)$ is a $k$-basis of $A$, a $k$-linear relation among the
$e_i^p$ becomes the $p$th power of a relation among the $e_i$ over $K$.
Reducedness of $B$ and linear independence force all coefficients to vanish.
Independence of the $e_i^p$ persists over $F$.

**A denominator from the base ring.** We first prove that for $s\in A$
and $x\in C$, if $s^p\mid x^p$ in $C$, then $s\mid x$ in $C$.
Choose a $k$-basis $(u_i)$ of $F$ and write

$$
x^p=\sum_i u_i\otimes a_i=s^p\sum_i u_i\otimes v_i.
$$

All sums have finite support. Each $a_i$ is a $k$-linear combination of
$p$th powers in $A$, as one sees by expanding $x$ as a sum of simple tensors
and taking $p$th powers. Taking roots of the scalar coefficients gives
$r_i\in B$ with $r_i^p=a_i$. But $a_i=s^pv_i$ by uniqueness of coordinates.
The divisibility criterion in $B$ gives $r_i=sz_i$. Taking $z_i=0$ outside
the support, we get

$$
x^p=\left(s\sum_i u_i^{1/p}z_i\right)^p.
$$

Frobenius is injective on $C$, proving the claim.
See [divide_pure](Surfaces/Inseparable/Normality/Frobenius.lean#L58).

**An arbitrary denominator.** Suppose $b^p\mid a^p$ in $C$. Choose
$q=p^r$ with $s=b^q\in A$ using the finite set of scalar coefficients of
$b$. Put $m=q-1$. Since $s^p\mid (b^m a)^p$, the first step gives
$b^m a=b^{m+1}z$ for some $z\in C$. Put $w=a-bz$. We have $b^m w=0$
and $b\mid w^p$ since $w^p=a^p-b^pz^p$. Thus $w^{pm+1}=0$ and $w=0$.
This proves [divide_power](Surfaces/Inseparable/Normality/Frobenius.lean#L102) even
when $b$ is a zero divisor.

## From the perfect closure to every extension

The ring $A$ is normal by descent from $B$. Indeed, divisibility in a
homogeneous relation over $A$ holds over $B$, and membership in a principal
ideal descends by faithful flatness. Now apply a common power of Frobenius
to all the entries of a homogeneous relation over $C$. For a sufficiently
large $q=p^r$, all entries land in $A$, so $b^q\mid a^q$. Applying the
preceding step $r$ times gives $b\mid a$. This proves
[normality over the perfect closure](Surfaces/Inseparable/Normality/Frobenius.lean#L170).
In particular it proves normality at every intermediate stage, including
$k^{1/p^2}$, by faithful flatness.

[Over a perfect field](Surfaces/Inseparable/Normality/Extension.lean#L65), each finitely generated field extension is finite
separable over a purely transcendental extension. The purely transcendental
step preserves normality by polynomial extension and localization. The
finite separable step preserves normality by étale ascent. Taking finite
sets of coefficients again proves the assertion for any extension of the
perfect closure.

Finally [embed $L$](Surfaces/Inseparable/Normality/Extension.lean#L94) into its algebraic closure, which contains a compatible
copy of the perfect closure of $k$. Normality descends to $L$ by faithful
flatness. Indeed a homogeneous relation over $L$ gives divisibility over
the larger field, and membership in a principal ideal descends faithfully
flatly. The pullbacks of an affine open cover cover each base change, so
the [scheme theorem](Surfaces/Inseparable/Normality/Scheme.lean#L70) follows. Lean models
$k^{1/p}$ by the field $k$ with scalar map $c\mapsto c^p$. The
[Eff specialization](Surfaces/Eff/FiniteWitness.lean#L40) retains the original
finite-type hypotheses for comparison.
