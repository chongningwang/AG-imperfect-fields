# Resolving a height-one change of the ground field

The [Red plan](RED_PLAN.md) tracks the Lean reductions and the remaining work.

This is a mathematical proof for the resolution step in Red 1.2. It uses
specific local results from the proof of Lipman's theorem. Those results
still require formalization. The proof below does not invoke the general
resolution theorem.

For the projective covers needed here, the [global boundedness proof](GLOBAL_BOUNDEDNESS.md)
can replace the completion and trace steps in §1. It applies before any
passage to a completed local ring.

## Statement

Let $X$ be a regular integral projective surface over a field $k$ of
characteristic $p>0$. Let $k'/k$ be finite with $(k')^p\subseteq k$. Set
$$
T=(X\times_k k')_{\mathrm{red}},\qquad Y=T^\nu.
$$
There is a projective birational morphism $Z\to Y$ with $Z$ regular and
integral. If $F=H^0(Y,\mathcal O_Y)$, then $Z$ is projective over $F$ and
$H^0(Z,\mathcal O_Z)=F$.

Regularity here refers to the local rings. No smoothness over $F$ is claimed.
The proof works without the anti-nef hypothesis or a lower bound on $p$.

## 1. The local degree-$p$ case

**Lemma.** Let $A$ be an excellent regular local ring of dimension two
and characteristic $p$, with fraction field $K$. Let $L/K$ be purely
inseparable of degree $p$ and $B$ the integral closure of $A$ in $L$.
Then $\operatorname{Spec} B$ has a regular model obtained by a finite
sequence of normalized blowups at closed points.

**Proof.** The ring $B$ is finite over $A$ by excellence. For $b\in B$,
the element $b^p$ belongs to $K$ and is integral over $A$, hence belongs
to $A$. Consequently a prime of $B$ over $\mathfrak p$ is necessarily
$\{b:b^p\in\mathfrak p\}$. Lying over gives existence. In particular
$B$ is local, normal, excellent and two-dimensional.

**Completion preserves the degree in this situation.** Write $\mathfrak m$
and $\mathfrak n$ for the maximal ideals of $A$ and $B$. Since
$\sqrt{\mathfrak mB}=\mathfrak n$, the two adic topologies on $B$ agree.
Finiteness gives
$$
\widehat B=B\otimes_A\widehat A.
$$
The ring $\widehat A$ is regular and $\widehat B$ is a normal local
domain by excellence. Put $K_* = \operatorname{Frac}(\widehat A)$.
Then $\widehat B\otimes_{\widehat A}K_* = L\otimes_K K_*$ is a domain,
being a localization of $\widehat B$. It has dimension $p$ over $K_*$,
so it is a field $L_*$, necessarily the fraction field of $\widehat B$.
Thus $L_*/K_*$ is still purely inseparable of degree $p$. Normality and
integrality identify $\widehat B$ with the integral closure of $\widehat A$
in $L_*$.

**Bound the defect of normal modifications.** We can now apply
[Stacks, Lemma 54.8.10](https://stacks.math.columbia.edu/tag/0B4U)
to $\widehat A$ and $L_*$. It bounds the lengths
$$
\ell_{\widehat B} H^1(W,\mathcal O_W)
$$
as $W$ runs through normal modifications of $\operatorname{Spec}\widehat B$.
This is the step that uses the special field extension.

Here is the mechanism behind that lemma. Write $\widehat A=\kappa[[x,y]]$
and $L_*=K_*(z)$ with $z^p=f\in\widehat A$, clearing denominators if
necessary. The proof chooses a subfield $\kappa^p\subseteq\kappa_0\subseteq\kappa$
of finite index $p^e$ such that $df$ is nonzero generically over
$A_0=\kappa_0[[x^p,y^p]]$. This choice matters when $f$ is a constant.
Set $n=e+2$ and choose an $(n-1)$-form $\eta$ with
$\theta=\eta\wedge df\ne0$. Under the differential trace pairing,
the forms $\eta\wedge z^{p-1-i}dz$ give functionals on $\widehat B$
taking $z^j$ to $\delta_{ij}\theta$ for $0\le i,j<p$. Thus the image of
$$
\Omega^n_{\widehat B/A_0}\longrightarrow
\operatorname{Hom}_{\widehat A}(\widehat B,\omega_{\widehat A})
=\omega_{\widehat B}
$$
has full generic rank. The compatibility with modifications proved in
Lemma 54.8.10 puts this fixed image inside the trace image from every
normal modification. A single nonzero element therefore annihilates
every trace cokernel. [Lemma 54.8.8](https://stacks.math.columbia.edu/tag/0B4S)
turns this uniform annihilator into the required length bound. This last
implication uses duality and a separate boundedness argument. An annihilator
alone would not bound the lengths of arbitrary finite-length modules.

**Pass to rational singularities.** Choose a normal modification maximizing
the length above. For a further normal modification $g:W'\to W$,
normality gives $g_*\mathcal O_{W'}=\mathcal O_W$. The low-degree Leray
sequence and $H^2(W,\mathcal O_W)=0$ give
$$
0\to H^1(W,\mathcal O_W)\to H^1(W',\mathcal O_{W'})
\to H^0(W,R^1g_*\mathcal O_{W'})\to0.
$$
The vanishing in degree two follows from the affine local base and fibers
of dimension at most one. Maximality kills the last term. The higher
direct image has finite support, so it vanishes. The localization and
domination argument of [Lemma 54.8.5](https://stacks.math.columbia.edu/tag/0B4P)
gives a sequence of normalized point blowups producing a normal model
whose closed points have rational singularities. This conclusion concerns
the new model. The original $B$ need not have been shown rational.

**Resolve the rational singularities.** There are only finitely many singular
points, since the model is excellent and normal of dimension two. Its local
rings admit dualizing complexes because it is of finite type over a complete
local ring. Apply [Lemma 54.9.8](https://stacks.math.columbia.edu/tag/0BBV)
at each singular point to make the dualizing sheaf invertible by point
blowups with normal intermediate models. Rationality persists by
[Lemma 54.8.4](https://stacks.math.columbia.edu/tag/0BG0). The remaining
singular local rings are Gorenstein and rational, and their completions
are normal by excellence. [Lemma 54.12.3](https://stacks.math.columbia.edu/tag/0BGE)
resolves them by finitely many further point blowups. The local sequences
assemble by [Lemma 54.6.4](https://stacks.math.columbia.edu/tag/0BFY).
Since these blowups have normal sources, normalizing each one changes nothing.

**Descend from the completion.** We have a finite sequence of normalized
point blowups over $\widehat B$. By
[Lemma 54.11.7](https://stacks.math.columbia.edu/tag/0BGA) it comes from
such a sequence over $B$. Regularity descends by
[Lemma 54.11.2](https://stacks.math.columbia.edu/tag/0BG6).
This proves the lemma. $\square$

## 2. A degree-$p$ extension of a surface function field

Let $S$ be a regular integral projective surface over a field of
characteristic $p$. Let $N$ be its normalization in a purely inseparable
extension of degree $p$ of its function field. Then $N$ is finite over
$S$ and projective. Its singular locus is a finite set of closed points
by excellence and normality.

At each singular point $y$ with image $x$, the ring $\mathcal O_{N,y}$
is the integral closure of $\mathcal O_{S,x}$ in the given field extension.
Indeed normalization commutes with localization and the integral closure
is local by the prime calculation in §1. The point $x$ is closed, so its
local ring is regular of dimension two. Apply §1 and assemble the local
sequences using [Lemma 54.6.5](https://stacks.math.columbia.edu/tag/0BFZ).
Outside the chosen points the modification is an isomorphism. Over each
point it is regular by construction. Each blowup is projective and each
normalization finite by excellence, so the resulting resolution is projective.

## 3. The height-one tower

Fix an algebraic closure of $K=k(X)$ and take the unique embedding of
$k'$ extending that of $k$. The projection $X_{k'}\to X$ is a finite
universal homeomorphism. Hence $T$ is integral, and its function field is
$L=Kk'$. Indeed multiplication $K\otimes_k k'\to Kk'$ is surjective
and its kernel consists of nilpotents, since the $p$-th power of every
tensor lies in $K$. On each affine of $X$, the coordinate ring of $T$
is integral over the original ring. Taking integral closures in $L$
therefore identifies $Y$ with the normalization of $X$ in $L$.

Write $k'=k(a_1,\ldots,a_r)$ and put $K_i=K(a_1,\ldots,a_i)$.
Each $a_i^p$ lies in $k$, so $K_i/K_{i-1}$ has degree one or $p$.
Discard the degree-one steps and renumber the remaining tower from $0$ to $r$.
This handles the possibility that adjoining
a constant creates nilpotents but leaves the reduced function field unchanged.

Start with $S_0=X$. Given a regular integral projective model $S_{i-1}$
of $K_{i-1}$, normalize it in $K_i$ and resolve by §2 to obtain $S_i$.
All these schemes are projective over $k$. The composite $Z=S_r\to X$
is dominant and induces $K\subseteq L$ on function fields.

**Why the final map resolves the specified target.** On an affine
$\operatorname{Spec} R\subset X$, every element of the integral closure
of $R$ in $L$ is integral over every local ring of $Z$ above that affine.
Those local rings are integrally closed in $L$. The elements are therefore
regular on the inverse image and give the unique factorization $Z\to Y$.
This map is birational because both function fields are $L$. Its graph is
closed in $Z\times_k Y$ since $Y$ is separated over $k$, and projection to
$Y$ is projective. Thus $Z\to Y$ is projective. This argument avoids any
assumption that the intermediate resolutions commute with base change.

Finally $F=H^0(Y,\mathcal O_Y)$ is a finite field extension of $k'$ by
properness and integrality. The proper birational map $\pi:Z\to Y$ satisfies
$\pi_*\mathcal O_Z=\mathcal O_Y$ by normality. Hence $H^0(Z,\mathcal O_Z)=F$.
The graph argument over $k$ also gives projectivity over $F$. $\square$

## Scope for Red 1.2

[Witness.cover](Surfaces/Eff/HeightCover.lean#L119) constructs precisely
the normalized change and puts its exact field of constants on it.
The conclusion supplies the regular model used in
[antiNef_integral_sep_of_height](Surfaces/Eff/AntiNefReduction.lean#L84).
Minimality is already handled by [the contraction argument](Surfaces/Red/Models/Resolution/Minimal.lean).

**R1 is formalized.** [`regularCase_of_heightOne`](Surfaces/Eff/AntiNefReduction.lean#L169)
requires resolution only for finite normal height-one covers of regular
surfaces over separably closed fields with exact constants.

**R2 is formalized.** [`DegreePResolution.heightOne`](Surfaces/Eff/HeightResolution.lean)
uses a tower inside the actual function field of the cover. This includes
covers that do not arise by extending constants. Each step uses the new
exact field of constants, which remains separably closed.
[`regularCase_of_degreeP`](Surfaces/Eff/AntiNefReduction.lean#L188)
combines the reductions. Resolution of a degree-$p$ cover remains an input.
The [global argument](GLOBAL_BOUNDEDNESS.md) splits the next work into
regular-base vanishing, uniform Frobenius vanishing and the passage from
boundedness to rational singularities. Resolving those singularities still
requires a separate proof.

The strategy comes from Joseph Lipman,
[Desingularization of two-dimensional schemes](https://doi.org/10.2307/1971141),
Annals of Mathematics 107 (1978), 151–207, especially §§1 and 3.
The local lemmas above follow the [Stacks Project treatment](https://stacks.math.columbia.edu/tag/0BGJ).
