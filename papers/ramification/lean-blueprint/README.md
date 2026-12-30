# Lean plan for Riemann–Hurwitz and Geometric Singularities via Arithmetic Tensor Geometry

[Manuscript](../main.tex) · [PDF](../main.pdf) · [Dependency diagram](../main.tex#L311) · [Lean checks](Targets.lean)

**Theorems A, B and C are proved.** Lean verifies
[Theorem A](../../../lean/Ramification/Ramification/GlobalLoss.lean#L126),
[Theorem B(1)](../../../lean/Ramification/Ramification/TheoremBOne.lean),
[recovery in Theorem B(2)](../../../lean/Ramification/Ramification/TheoremBTwo.lean), its
[explicit linear system](../../../lean/Ramification/Ramification/TheoremBLinear.lean) and
[Theorem B(3)](../../../lean/Ramification/Ramification/TheoremBThree.lean).
[Theorem C](../../../lean/Ramification/Ramification/TheoremC.lean) is proved for
full loss data, and [TameEven](../../../lean/Ramification/Ramification/TameEven.lean)
proves the even-derivative assertion. The
[verified foundations](#verified-foundations) also include the finite-support
formula and Definition 2.1 through Lemma 2.5. Manuscript numbers identify
results and do not set the work order.

## Priorities

| Goal | What must be proved | Main inputs |
| --- | --- | --- |
| 1 · [Theorem A](#theorem-a) | Intrinsic global loss, the Euler characteristic identity and nonnegative slope. | Finite-support sheaves, trace and different, normalization of a Frobenius twist. |
| 2 · [Theorem B](#theorem-b) | Recover the genus congruence, delta multiset and smoothness criterion from higher odd derivatives. | The decomposition in A, separable symmetry, conductor lengths, Tate divisibility and stabilization. |
| 3 · [Theorem C](#theorem-c) | Recover both losses from the full loss and the separable loss and weighted indices from even derivatives alone. | The arbitrary-cover construction, the polynomial in 6.3 and the tame calculation in 6.6. This can proceed independently of B. |

For each goal, work back from its statement to the first missing input. Prove
the needed part of a supporting result and return to the main proof.

### Where the proofs go

- [Curves](../../../lean/Curves/README.md) contains general results on curves
  and their sheaves. Add reusable lemmas in `Curves/` and export them from
  [Curves.lean](../../../lean/Curves/Curves.lean). Use mathlib and TauCeti
  directly so that other papers can depend on this library.
- [Ramification](../../../lean/Ramification/README.md) depends on Curves.
  Put the loss constructions, specializations and main theorems in
  [Ramification/](../../../lean/Ramification/Ramification/). Export them from
  [Ramification.lean](../../../lean/Ramification/Ramification.lean) and check
  the results in [Targets.lean](Targets.lean).

## Theorem A

**Proved in Curves.** For a finite separable cover $h:Z\to Y$ of regular
projective integral curves, the [trace pairing](#trace-pairing) embeds
$\mathcal B=h_*\mathcal O_Z$ into its dual. Its cokernel $T$ has finite
support. The [finite-support formula](#finite-support) gives the weighted
length sum over closed points of $Y$ in the [proof of A](../main.tex#L995).

At a closed point $Q$ of $Y$, let $A=\mathcal O_{Y,Q}$ and let $B$ be its
integral closure in $K(Z)$. The [stalk comparison](#stalk-comparison) and
[local different formula](#local-different) compute the length of $T_Q$
as a sum over the primes of $B$ above the maximal ideal of $A$.

The [branch correspondence and completion comparison](#different-formula-on-the-source)
identify these primes with the closed points $P\mid Q$ on $Z$ and give
$\chi_k(Y,\mathcal B^\vee)-\chi_k(Z)=\sum_P[\kappa(P):k]d_P$.

[Applying Riemann–Roch](#separable-riemannhurwitz) to $\mathcal B$ gives
$\sum_P[\kappa(P):k]d_P=2(n_s\chi_k(Y)-\chi_k(Z))$.
The integer-valued Euler characteristic retains $\dim_k H^0$ when constants change.

**Proved in Ramification.** The [local slope formula](#local-slope) gives
$2(\mathcal L^{\rm sep}_{E/F})'(0)=d_{E/F}$ after normalization. The loss
vanishes identically exactly when $d_{E/F}=0$.

Applying this result at completed branches and summing gives the
[separable case of Theorem A](#separable-case-of-theorem-a) for $q=1$.

For the inseparable contribution, [Lemma 2.8](#lemma-28) gives
$[\kappa_B:k]\mathcal L'(0)=\dim_k(B/A)$ and independence of the uniformizer.
[Tensor additivity over the splitting ring](../../../lean/Ramification/Ramification/NormalizationBaseChange.lean#L87)
identifies the contribution of this inclusion to the local loss.

[Proposition 2.11](#proposition-211) now gives the normalization contribution
after a change of constants. For a [Frobenius twist](#frobenius-twists), the
two contributions have finite support and their derivatives add to
$\deg(h)\chi_k(Y)-\chi_k(X)$ once the two maps out of $Z$ are given.

The [twist modification](#relative-powers-and-the-twist-map) now supplies
the second map at the exponent determined by the inseparable degree.

The [local tensor comparison](#tensor-loss-on-the-intermediate-curve) identifies
the full loss function with the sum of the two contributions.

For the separable contribution, [completion over the base](../../../lean/Curves/Curves/BranchBase.lean)
extends the stalk comparison to the completed fields. Restricting to rings
of integers and [reindexing the embeddings](../../../lean/Ramification/Ramification/EmbeddingIso.lean#L21)
preserves the Smith loss in a common splitting field.
[Transport on curves](../../../lean/Ramification/Ramification/SeparableIso.lean#L84)
and [model independence](../../../lean/Ramification/Ramification/ModelIndependence.lean#L52)
finish the comparison. [Theorem A](../../../lean/Ramification/Ramification/GlobalLoss.lean#L126)
characterizes the intrinsic loss by all its realizations and proves the formula
and sign. The Lean statement uses finite dominant covers of regular proper
integral curves. Geometric integrality is required only for an inseparable cover.

## Theorem B

**Verified for B(1).** [Real analyticity](../../../lean/Ramification/Ramification/AnalyticLoss.lean)
and [the odd part of the difference](../../../lean/Ramification/Ramification/OddRecovery.lean#L38)
show that equal higher odd derivatives imply equal $H_f$.
[The limiting slopes](../../../lean/Ramification/Ramification/SlopeLimits.lean)
of a Smith loss are the smallest and largest exponents. This proves existence
of $R_f$ and [its recovery](../../../lean/Ramification/Ramification/CoverResidue.lean#L170)
without knowing either degree.

The [trace-dual inverse columns](../../../lean/Ramification/Ramification/TraceInverse.lean)
give [zero residue for the separable loss](../../../lean/Ramification/Ramification/SeparableResidue.lean).
The [local conductor calculation](../../../lean/Ramification/Ramification/ConductorResidue.lean)
and [normalization sum](../../../lean/Ramification/Ramification/NormalizationResidue.lean)
give the first identity in [Proposition 4.1](../main.tex#L1068).
For [any intermediate model](../../../lean/Ramification/Ramification/CoverGenus.lean)
this is $R_f=qC-2\Delta_e$ with $C$ a natural number and
$\Delta_e=g_X-g_{Z_e}$. [Signed arithmetic](../../../lean/Ramification/Ramification/SignedGenus.lean)
suffices for B(1). [TwistConductor](../../../lean/Ramification/Ramification/TwistConductor.lean)
proves the weighted conductor-length equality and the rounding formula of 4.1.
[NaturalResidue](../../../lean/Ramification/Ramification/NaturalResidue.lean)
and [NaturalGenus](../../../lean/Ramification/Ramification/NaturalGenus.lean)
give $R_f\in\mathbb N$ and the congruence over the natural numbers.
[CoverSymmetry](../../../lean/Ramification/Ramification/CoverSymmetry.lean)
proves $R_f=0$ iff all higher odd derivatives vanish iff the real functional
equation holds.

[Theorem 4.2](../../../lean/Ramification/Ramification/TheoremFourTwo.lean) is proved in
`Ramification.Curve.theoremFourTwo` for any maximal separable intermediate
curve when $q=p^e>1$. [CenteredPolynomial](../../../lean/Ramification/Ramification/CenteredPolynomial.lean)
defines $\Xi(z)=e^{qNz/2}P(e^{-qz})$ and computes its derivative by restricting
to the real axis. The identity theorem extends evenness from the real axis
to the complex plane. For the normalization polynomial this gives
$2\Xi'(0)=R_f$. Evenness, zero residue, divisibility of every conductor by
$q$, the real functional equation for the inseparable loss and vanishing of
the higher odd derivatives of the full loss are equivalent.

[Tate divisibility](../../../lean/Curves/Curves/Tate.lean) is proved in Curves.
[Factor the cover](../../../lean/Curves/Curves/HeightTower.lean) by taking the
intermediate field of elements whose $p$-th powers lie downstairs. Induction
reduces the Euler characteristic congruence to height one. The shared local
$p$-basis argument gives a [relative canonical divisor](../../../lean/Curves/Curves/RelativeDivisibility.lean)
whose degree is divisible by $p-1$. Rational changes of basis allow poles.
[Finite adjunction](../../../lean/Curves/Curves/FiniteAdjunction.lean) identifies
the direct image of its sheaf with the dual of the direct image of the structure
sheaf. [Riemann–Roch](../../../lean/Curves/Curves/TateDegree.lean) gives the
Euler characteristic congruence. [Descent of constants](../../../lean/Curves/Curves/GenusDrop.lean)
turns it into $(p-1)\mid 2\Delta_e$.

**B(2) — reduction to separability.**
[StableModel](../../../lean/Ramification/Ramification/StableModel.lean)
records a normalized twist with separable residue fields on the support. [TwistRegularity](../../../lean/Ramification/Ramification/TwistRegularity.lean)
deduces smoothness of its source. The proof uses the fact that regular points
on a positive Frobenius twist are smooth.
[Residue powers](../../../lean/Curves/Curves/ResiduePowers.lean) and
[Smith divisibility](../../../lean/Ramification/Ramification/BranchDivisibility.lean)
give one integral polynomial per branch after division by the residue degree.
[BranchProducts](../../../lean/Ramification/Ramification/BranchProducts.lean)
restores the multiplicities. [DeltaRecovery](../../../lean/Ramification/Ramification/DeltaRecovery.lean)
uses the odd quotient to recover the normalization summand and the multiset.
A nonempty multiset determines $q$. [FiniteRecovery](../../../lean/Ramification/Ramification/FiniteRecovery.lean)
proves existence of a cutoff depending only on $q$ using stabilization of the
kernels of finite prefixes of derivative sequences.

[SmoothCover](../../../lean/Ramification/Ramification/SmoothCover.lean)
proves the smooth-to-vanishing direction unconditionally.
[BranchVanishing](../../../lean/Ramification/Ramification/BranchVanishing.lean)
proves the converse under the stable model hypotheses and the larger bound in B(3).
[ExactGenus](../../../lean/Ramification/Ramification/ExactGenus.lean)
deduces exact genus drop recovery from B(1) when $2g_X<q(p-1)$.
[GenusSmoothness](../../../lean/Ramification/Ramification/GenusSmoothness.lean)
proves B(3) under $2\Delta_e<q(p-1)$, in particular under $2g_X<q(p-1)$.

[GeometricDrop](../../../lean/Ramification/Ramification/GeometricDrop.lean)
proves $\Delta_e\le\sum_i\delta_i$ with equality precisely when the intermediate
curve is smooth. In particular B(3) holds for at most one geometric singularity.
[GeometricBranches](../../../lean/Ramification/Ramification/GeometricBranches.lean)
identifies the entire geometric multiset, including residue-degree multiplicities,
assuming separability on the normalization support. The proof counts embeddings
of the residue field, bounds the delta at each point after extending constants,
and uses equality of the sums to prove equality term by term.
[StabilizedRecovery](../../../lean/Ramification/Ramification/StabilizedRecovery.lean)
therefore reduces B(2) to separability on the support.

**B(3) without stabilization.**
[DeltaMonotone](../../../lean/Curves/Curves/DeltaMonotone.lean) embeds the quotient
of a partial normalization into that of the full normalization at each point.
[StageBound](../../../lean/Curves/Curves/StageBound.lean) bounds the local length
before extending constants by a geometric delta.
[ConductorParity](../../../lean/Ramification/Ramification/ConductorParity.lean)
proves $p^m c=2\ell$ for the local length $\ell$, where $p^m$ is the relative
residue degree. In odd characteristic the conductor is even.
[TwistTate](../../../lean/Curves/Curves/TwistTate.lean) proves $(p-1)\mid 2\ell$
without any separability assumption. The proof is local.

1. [TateMatrix](../../../lean/Curves/Curves/TateMatrix.lean) compares the diagonal tensors for two degree-$p$ power bases. The square of the change-of-basis determinant is a $(p-1)$-st power. The determinant length formula gives divisibility of twice the colength.
2. [TateOrder](../../../lean/Curves/Curves/TateOrder.lean) passes to successive orders inside the normalization. It uses the shared height-one DVR generator theorem to obtain a power basis.
3. [ConstantDefect](../../../lean/Curves/Curves/ConstantDefect.lean) applies the result to finite sets of constants. [LocalTate](../../../lean/Curves/Curves/LocalTate.lean) descends a basis of the quotient to a finite stage and cancels the common separable residue degree.
4. [ConductorTate](../../../lean/Ramification/Ramification/ConductorTate.lean) deduces $(p-1)\mid c$. Vanishing forces $q\mid c$, hence $q(p-1)\mid c$.
5. [Theorem B(3)](../../../lean/Ramification/Ramification/TheoremBThree.lean) follows since $c<q(p-1)$ at every point forces all conductors to vanish. This proves the paper's full pointwise criterion independently of Lemma 4.4.

**First stabilization range.** [WeightedBranch](../../../lean/Curves/Curves/WeightedBranch.lean)
bounds the branch length multiplied by the inseparable residue degree on the twist.
[WeightedConductor](../../../lean/Ramification/Ramification/WeightedConductor.lean)
transfers this weight to the normalization. At any point with nonzero conductor
and inseparable residue, the product of the conductor and the inseparable degree
is at least $p(p-1)$. [SmallSupport](../../../lean/Ramification/Ramification/SmallSupport.lean)
therefore proves separability when $2\delta_{\max}<p(p-1)$.
[RecoveryOne](../../../lean/Ramification/Ramification/RecoveryOne.lean) proves B(2)
for $q=p$ and Corollary 4.5 in the range $2g_X<p(p-1)$.

**Tower argument for higher exponents.** For $B\subset D\subset C$ the local rings
of the target, intermediate curve and source, write $kC^q$ for the span of
$q$th powers. [TwistDefect](../../../lean/Curves/Curves/TwistDefect.lean) identifies
$\dim_k B/kC^q$ with the completed delta. For $q=pr$ with upper degree $r$,
[StalkProducts](../../../lean/Curves/Curves/StalkProducts.lean) proves this dimension
is at least $r\dim_k B/kD^p$ given the lift and denominator hypotheses.
[StalkDefect](../../../lean/Curves/Curves/StalkDefect.lean) bounds it below by
$\dim_k D/kC^r$. If the lower defect vanishes and the target residue is
inseparable, the intermediate residue degree grows by a factor of at least $p$.

**Stabilization proved.** [GeometricLifts](../../../lean/Curves/Curves/GeometricLifts.lean)
supplies the lifts and common denominator. [PowerFactor](../../../lean/Curves/Curves/PowerFactor.lean)
gives the exact degrees at each step. [DefectGrowth](../../../lean/Ramification/Ramification/DefectGrowth.lean)
uses the two cases above to prove $c\ge p^{e-1}(p-1)$ at a point of the support
with inseparable residue. Its weighted conductor would be at least $p^e(p-1)$,
contradicting the pointwise bound. [Stabilization](../../../lean/Ramification/Ramification/Stabilization.lean)
deduces smoothness and the full geometric genus drop without invoking Hilario–Stöhr.

**B(2) recovery and finite cutoff.** [TheoremBTwo](../../../lean/Ramification/Ramification/TheoremBTwo.lean)
compares covers at independently specified exponents, recovers the [bivariate
loss](../../../lean/Ramification/Ramification/Bivariate.lean) from the global loss,
and proves Corollary 4.5. [FiniteTheoremB](../../../lean/Ramification/Ramification/FiniteTheoremB.lean)
gives a uniform cutoff for each fixed degree.
[TheoremBLinear](../../../lean/Ramification/Ramification/TheoremBLinear.lean)
proves the explicit formula for the cutoff and reconstructs the multiset
by solving the linear system in the [revised statement](../main.tex#L266).

### Self-contained proof of Lemma 2.9

[Lemma 2.9](../main.tex#L780) is proved in
[GorensteinColength](../../../lean/Ramification/Ramification/GorensteinColength.lean).
The older proof from `~/math/tasks/ATGRamification/recovery-arbitrary-q.tex`,
lines 87–96, is also formalized and used for twists. Neither proof invokes
Fanelli–Schröer.

1. For $u=t^c$ and $C=A/uA$, [ConductorQuotient](../../../lean/Ramification/Ramification/ConductorQuotient.lean)
   identifies $I=uB/uA$ with $B/A$ and proves $\operatorname{Ann}_C(I)=I$.
   [SelfDuality](../../../lean/Ramification/Ramification/SelfDuality.lean)
   gives $C/I\simeq I^*$ and hence $dc=2\dim_k(B/A)$ under a perfect pairing.
2. [ChangeParameter](../../../lean/Ramification/Ramification/ChangeParameter.lean)
   transports the pairing via a product of parameters. Conversely the colength
   identity gives a functional separating the socle. Lifting its perfect pairing
   gives the Gorenstein generator.
3. [StalkPushout](../../../lean/Curves/Curves/StalkPushout.lean) and
   [TwistParameter](../../../lean/Curves/Curves/TwistParameter.lean) identify
   the quotient by an original uniformizer with the extended residue algebra.
   Its perfect product pairing survives completion, which gives the
   [stalk formula](../../../lean/Ramification/Ramification/StalkColength.lean).
4. [NormalizationSymmetry](../../../lean/Ramification/Ramification/NormalizationSymmetry.lean)
   proves Theorem 2.10(3). [GlobalSymmetry](../../../lean/Ramification/Ramification/GlobalSymmetry.lean)
   sums the functional equations and compares them with the rounding residue.

### Theorem 2.10

[Theorem 2.10](../../../lean/Ramification/Ramification/TheoremTwoTen.lean) is proved in
`Ramification.Normalization.Parameter.theoremTwoTen`. The proof applies
conductor duality to the normalization lattice. Exactly $d(qm-c)$ pairs
satisfy $a_i+a_{n-1-i}+1=m$. This formulation also covers $c=0$.
Rescaling the centered rank gives twice its derivative at zero as $qm-c$
and identifies evenness with $q\mid c$. For $0<c\le q$ the exponents are
zeros and ones, so [BinaryRank](../../../lean/Ramification/Ramification/BinaryRank.lean) gives the full complex
zero set. [NormalizationSymmetry](../../../lean/Ramification/Ramification/NormalizationSymmetry.lean) supplies
the slope, real functional equation and higher odd derivative criterion.

## Theorem C

[Theorem C](../../../lean/Ramification/Ramification/TheoremC.lean) recovers both
functions and the weighted indices for the determinant-corrected loss of arbitrary
tame covers in positive characteristic given the full loss. Neither degree is needed.
[The even-derivative assertion](#revision-review) recovers the separable loss
and weighted indices under the same tame hypotheses.

- [GenericFiltration](../../../lean/Curves/Curves/GenericFiltration.lean) and
  [GenericInjection](../../../lean/Curves/Curves/GenericInjection.lean) contract
  powers of the generic maximal ideal to the stalks, including on nonreduced
  twists. [StalkLayer](../../../lean/Ramification/Ramification/StalkLayer.lean)
  tensors the successive quotients with the completed normalization and removes
  torsion. [LayerSmith](../../../lean/Ramification/Ramification/LayerSmith.lean)
  proves independence of the parameter in every rank.
- [GeneralLoss](../../../lean/Ramification/Ramification/GeneralLoss.lean) uses
  the correction $\chi_k(Z)-\chi_k(X)$ minus the sum of layer colengths.
  This gives the numerical identity of [6.1](../main.tex#L1678).
  [ReducedComparison](../../../lean/Ramification/Ramification/ReducedComparison.lean)
  identifies the layers for a reduced twist with the normalization loss.
  [LossAgreement](../../../lean/Ramification/Ramification/LossAgreement.lean)
  proves agreement with A under its hypotheses, including vanishing of the linear correction.
- **[Lemma 6.2](../main.tex#L1692) is proved.**
  [TwistFactorization](../../../lean/Curves/Curves/TwistFactorization.lean)
  gives the unique finite dominant lift through any finite regular modification
  of the reduced twist. [TensorLength](../../../lean/Curves/Curves/TensorLength.lean)
  computes its degree by comparing ranks over a transcendental parameter field.
  [PieceRank](../../../lean/Curves/Curves/PieceRank.lean) proves positivity and
  additivity of the generic ranks. [TwistRank](../../../lean/Curves/Curves/TwistRank.lean)
  identifies their sum with the rank of the direct image of the structure sheaf.
- [SheafFiltration](../../../lean/Curves/Curves/SheafFiltration.lean)
  realizes the contractions as ideal sheaves. Their coherent quotients descend
  to the reduction by [LayerDescent](../../../lean/Curves/Curves/LayerDescent.lean).
  [ReducedStalk](../../../lean/Curves/Curves/ReducedStalk.lean) proves torsion-freeness and
  [ReducedRank](../../../lean/Curves/Curves/ReducedRank.lean) identifies their ranks.
  [ConstantLayers](../../../lean/Curves/Curves/ConstantLayers.lean) proves
  $\chi_k(X)=\sum_j\chi_K(W,\mathcal G_j)$ by additivity and constant extension.
- [TorsionBundle](../../../lean/Curves/Curves/TorsionBundle.lean) constructs the
  quotient by torsion of any coherent sheaf on a regular curve.
  [TorsionStalk](../../../lean/Curves/Curves/TorsionStalk.lean) identifies its
  stalks and shows that the generic rank is unchanged.
- [HullMap](../../../lean/Curves/Curves/HullMap.lean) identifies the stalks of the
  normalization map with extension of scalars modulo torsion.
  [HullEuler](../../../lean/Curves/Curves/HullEuler.lean) sums the local colengths
  for torsion-free coherent sheaves under a finite modification injective on points.
  [HullCompletion](../../../lean/Curves/Curves/HullCompletion.lean) proves completion
  preserves each finite defect. [CompletedHullStalk](../../../lean/Curves/Curves/CompletedHullStalk.lean)
  gives the Euler difference as the sum of the completed colengths.
- [LayerEuler](../../../lean/Ramification/Ramification/LayerEuler.lean)
  proves the layer slope formula by descending the completed quotient through
  the reduction. [LayerBundle](../../../lean/Ramification/Ramification/LayerBundle.lean)
  constructs the direct sum of normalized layers with the prescribed rank.
  [GeneralDegree](../../../lean/Ramification/Ramification/GeneralDegree.lean)
  identifies the correction with the difference of vector-bundle degrees for
  any separable factor, using [TwistDegree](../../../lean/Ramification/Ramification/TwistDegree.lean)
  to realize the Frobenius factorization.
- **[Theorem 6.1](../main.tex#L1678) is proved in positive characteristic.**
  [DeterminantDegree](../../../lean/Curves/Curves/DeterminantDegree.lean) compares
  a bundle and a free bundle using a common subbundle. The top exterior power
  preserves each local colength. [LayerDeterminant](../../../lean/Ramification/Ramification/LayerDeterminant.lean)
  constructs the determinant line and proves the slope formula.
  [TheoremSixOne](../../../lean/Ramification/Ramification/TheoremSixOne.lean)
  proves uniqueness and Riemann–Hurwitz, including the separable case.
  [ReducedDegree](../../../lean/Ramification/Ramification/ReducedDegree.lean)
  recovers the weighted tensor sum assuming only that the specified twist is reduced.
- [GeneralPolynomial](../../../lean/Ramification/Ramification/GeneralPolynomial.lean)
  and [GeneralIndependence](../../../lean/Ramification/Ramification/GeneralIndependence.lean)
  give the limiting slope, logarithmic polynomial and fixed-degree independence
  of [6.3](../main.tex#L1771). [GeneralCongruence](../../../lean/Ramification/Ramification/GeneralCongruence.lean)
  proves [6.4](../main.tex#L1797) using the signed residue and Tate divisibility.
- **[Lemma 6.6](../main.tex#L1842) is proved.** [TameLocalLoss](../../../lean/Ramification/Ramification/TameLocalLoss.lean)
  uses the different criterion for tameness. Residue lifts times powers of a
  uniformizer give an integral basis. The different gives equality in the
  determinant bound for the columns of the embedding matrix, which determines
  the Smith exponents. [TameIndices](../../../lean/Ramification/Ramification/TameIndices.lean)
  collects the geometric sums with residue-degree multiplicities.
- The full-loss assertion of **[Theorem C](../main.tex#L298)** is proved for the covers of A in
  [TameComparison](../../../lean/Ramification/Ramification/TameComparison.lean).
  [TameInversion](../../../lean/Ramification/Ramification/TameInversion.lean)
  recovers multiplicities from the least remaining exponent after clearing
  geometric denominators. The proof works over the rationals.
  For arbitrary covers, `theoremC` applies `tame_compare` to the polynomial
  just constructed.

## Further results

[Theorem 2.6](../../../lean/Ramification/Ramification/WeightedRank.lean) combines the symmetry and
slope formulas with zero location and strict alternating signs for the
even derivatives of nonconstant monogenic blocks. The sign proof uses the
differential equation for the hyperbolic tangent and a doubling identity
for geometric sums. [Corollary 2.7](../../../lean/Ramification/Ramification/GroupRecovery.lean)
recovers all lower group orders by reconstructing conjugate counts from
the ordered Smith exponents and applying orbit–stabilizer.

[Corollary 4.3](../../../lean/Ramification/Ramification/FiniteModulus.lean) is proved. The conductor
formula bounds the degree by $2G$. Clearing the two denominators produces
at most $8G+2$ exponential terms. The first $4G$ odd derivatives starting
with the third suffice by [finite moment detection](../../../lean/Ramification/Ramification/Moments.lean).
[Corollary 4.5](../../../lean/Ramification/Ramification/TheoremBTwo.lean) recovers the geometric genus
under the stated genus bound.

[Corollary 5.4](../../../lean/Ramification/Ramification/CorollaryFiveFour.lean) is proved.
[CircleCover](../../../lean/Ramification/Ramification/CircleCover.lean) clears the denominators of the
separable exponents. [EvenSeparation](../../../lean/Ramification/Ramification/EvenSeparation.lean)
separates the two symmetric products by coprimality on the unit circle.
[EvenFactors](../../../lean/Ramification/Ramification/EvenFactors.lean) detects the substitution
power before recovering the oriented factors. This argument uses polynomial
uniqueness in place of Hadamard factorization.

[Lemma 4.6](../../../lean/Ramification/Ramification/MatchingFactors.lean) is proved for the two local models.
[PoleLoss](../../../lean/Ramification/Ramification/PoleLoss.lean) computes the Artin–Schreier factor at a reduced pole.
[CuspLoss](../../../lean/Ramification/Ramification/CuspLoss.lean) computes the completed monomial cusp factor and
[CuspDelta](../../../lean/Ramification/Ramification/CuspDelta.lean) gives $2\delta=q(p-1)$ and higher odd vanishing.

[Proposition 4.7](../../../lean/Ramification/Ramification/PropositionFourSeven.lean) is proved. [SharpModels](../../../lean/Ramification/Ramification/SharpModels.lean) constructs both
regular covers and checks their separable and inseparable degrees.
[SharpPair](../../../lean/Ramification/Ramification/SharpPair.lean) proves that both curves are geometrically integral
and have arithmetic genus $q(p-1)/2$. Both normalized twists are smooth.
The first genus drop is the full arithmetic genus and the second is zero.
[SharpArithmetic](../../../lean/Ramification/Ramification/SharpArithmetic.lean) uses the tame projection onto the $y$-line.
[SharpGenus](../../../lean/Ramification/Ramification/SharpGenus.lean) uses the two reduced Artin–Schreier poles.
[SharpSmooth](../../../lean/Ramification/Ramification/SharpSmooth.lean) computes both geometric genera and proves smoothness
of the second curve. [SharpSeparable](../../../lean/Ramification/Ramification/SharpSeparable.lean) computes both separable losses.
[SharpCharts](../../../lean/Ramification/Ramification/SharpCharts.lean) rules out other singular branches, including at infinity.
[CuspRecognition](../../../lean/Ramification/Ramification/CuspRecognition.lean) uses the two powers and the colength to
identify the completed image. [SharpEquality](../../../lean/Ramification/Ramification/SharpEquality.lean) proves equality of
the global losses and computes the first geometric delta multiset.

`Ramification.Sharp.propositionFourSeven` takes $e>0$ and $a\notin k^p$.
The four sharpness conclusions are fields of `SharpPair`.
[SharpWitness](../../../lean/Ramification/Ramification/SharpWitness.lean) gives the completed image $k[[u^p]][u^{q+1}]$
on the normalized twist in `Source.cusp_witness`. Its `rational_examples` specializes
to $k=k_0(a)$ for any constant field of characteristic $p$, including
$k_0=\overline{\mathbb F}_p$.

[Theorem 4.8](../../../lean/Ramification/Ramification/TheoremFourEight.lean) is proved in
`Ramification.Four.theoremFourEight`. For $m\ge 1$, the family has one cover
for each $0\le r\le m$. The proof takes $q=2$ throughout. It works over
$k_0(a)$ for any algebraically closed field $k_0$ of characteristic two
and specializes to $k_0=\overline{\mathbb F}_2$.

[FourMarks](../../../lean/Ramification/Ramification/FourMarks.lean) verifies the conditions on
ramified marks $S$ and split marks $T$. [FourTable](../../../lean/Ramification/Ramification/FourTable.lean)
classifies the branches. [FourCount](../../../lean/Ramification/Ramification/FourCount.lean) counts
one cusp above each mark in $S$ and two above each mark in $T$.
[FourStable](../../../lean/Ramification/Ramification/FourStable.lean) identifies the geometric
deltas as $2m-r$ copies of one. The arithmetic genus is $2m$ and the geometric
genus is $r$.

[FourFiber](../../../lean/Ramification/Ramification/FourFiber.lean) sums the local tensor losses
with residue degrees. Write $U(t)=-\log((1+e^{-2t})/2)$. Every cover contributes
$U(t)$ at infinity, $2U(t)$ at each of the same $m$ finite marks and zero at
all other closed points. The global loss is $(2m+1)U(t)$.

[Example 6.5](../../../lean/Ramification/Ramification/ExampleSixFive.lean) is proved in
`Ramification.Constants.exampleSixFive`. For $F=k(a^{1/p})$ with $a\notin k^p$,
[ChangeConstants](../../../lean/Ramification/Ramification/ChangeConstants.lean) constructs the two finite covers
of degree $p^2$ defined by $k(t^p)$ and $F(t^{p^2})$ inside $F(t)$.
The constant algebra after the second Frobenius base change is
$k[\epsilon]/(\epsilon^p)$ and the reduced twist is $\mathbb P^1_k$.
[PureLinear](../../../lean/Ramification/Ramification/PureLinear.lean) proves that regularity of the reduced
twist kills the normalization losses. The two losses are $(1-p)t$ and $0$.
Their higher odd derivatives agree, but the first slopes differ modulo
$p^2(p-1)/2$, including when $p=2$.

### Revision review

**[Theorem C](../main.tex#L298) is complete.**
In [TameEven](../../../lean/Ramification/Ramification/TameEven.lean),
`Ramification.Curve.theoremC_even` assumes equality of even derivatives
of positive order at zero. It concludes equality of the separable losses
and the multisets of residue-weighted tame indices greater than one.

1. [SameEven.sum_eq](../../../lean/Ramification/Ramification/EvenData.lean)
   uses analyticity and vanishing at zero to identify $L(t)+L(-t)$.
2. The separable functional equation rewrites $H(t)+H(-t)$ as
   $2H(t)-2H'(0)t$. The inseparable polynomial becomes $PP^*$ after
   absorbing a linear correction. Thus `Tame.Presentation.even` gives
   a presentation with the tame multiset doubled.
3. [Tame.recover](../../../lean/Ramification/Ramification/TameRecovery.lean)
   recovers $2H$ and the doubled multiset. Cancelling two pointwise and
   in each multiplicity yields the assertion.

**[Lemma 5.1](../main.tex#L1446) includes strict positivity.**
[PositiveSmith](../../../lean/Ramification/Ramification/PositiveSmith.lean)
proves `branchFactors_positive` for the same branch conditions used in
[BranchConditions](../../../lean/Ramification/Ramification/BranchConditions.lean).
The constant and leading coefficients are positive. In degree two,
[smith_pairs](../../../lean/Ramification/Ramification/TheoremTwoTen.lean)
counts $d(2q-c)>0$ indices whose paired exponents sum to one.
One exponent in each such pair is one, giving the linear coefficient.
Normalization by the positive value at one preserves positivity.

**[Theorem B(2)](../main.tex#L262) includes explicit linear reconstruction.**
[Ramification.Curve.theoremB_linear](../../../lean/Ramification/Ramification/TheoremBLinear.lean)
uses the same degree and delta bounds as the original recovery theorem.
The construction follows the [fixed-degree argument](../main.tex#L1497).

1. [ReconstructionMatrix](../../../lean/Ramification/Ramification/ReconstructionMatrix.lean)
   enumerates integer coefficients summing to $q$ and normalizes each factor
   at one. It retains the irreducible, oriented factors with strictly positive
   coefficients and degree one or two, with only linear factors for $p=2$.
   For $L=\sum_{F\in\mathcal U}\deg F$, the rows use orders $3,5,\ldots,2L+1$.
2. [ReconstructionLog](../../../lean/Ramification/Ramification/ReconstructionLog.lean)
   differentiates the logarithm of the odd quotient. Each denominator is
   $FF^*$. [ReconstructionFactors](../../../lean/Ramification/Ramification/ReconstructionFactors.lean)
   proves coprimality of $F$ with its numerator and all other denominators.
3. [ReconstructionSum](../../../lean/Ramification/Ramification/ReconstructionSum.lean)
   clears the denominators, bounding the numerator degree by $2L$.
   [ReconstructionJet](../../../lean/Ramification/Ramification/ReconstructionJet.lean)
   uses the vanishing derivatives of a kernel vector and finite moment
   detection to prove that this numerator is zero. Reduction modulo each
   factor then forces the corresponding coordinate to vanish.
4. [ReconstructionData](../../../lean/Ramification/Ramification/ReconstructionData.lean)
   proves $An=b$ for the actual multiplicities. The columns are independent,
   so [ReconstructionSolve](../../../lean/Ramification/Ramification/ReconstructionSolve.lean)
   recovers $n=(A^\mathsf{T}A)^{-1}A^\mathsf{T}b$ and repeats each normalized
   value $qF'(1)$ according to its count. The proof uses exact real numbers
   and verifies that the counts and delta values are natural numbers.

**Other changes.** [Proposition 4.7](../main.tex#L1274) already accepts an
arbitrary field of characteristic $p$ with $a\notin k^p$. The field in
[Theorem 4.8](../main.tex#L1318) is unchanged.
[Corollary 5.4](../main.tex#L1601) is now `corollaryFiveFour`.
The former imports and names `corollaryFiveTwo` and `corollaryFiveThree`
remain available for compatibility.

### Examples 5.2 and 5.3

[Example 5.2](../main.tex#L1516) is proved in
[ExampleFiveTwo](../../../lean/Ramification/Ramification/ExampleFiveTwo.lean).
The theorem `exampleFiveTwo` takes any characteristic-two constant field and
$b\ne 0,1$. It realizes the equation over the rational function field in $a$.
[EightMarked](../../../lean/Ramification/Ramification/EightMarked.lean)
computes the completed colengths at the roots and proves vanishing everywhere
else, including infinity. [EightTwist](../../../lean/Ramification/Ramification/EightTwist.lean)
transfers the three contributions to the geometric delta multiset.
The purely inseparable map with coordinate $x^4$ has degree eight and loss
$2\ell_1+\ell_2$. [EightMatrix](../../../lean/Ramification/Ramification/EightMatrix.lean)
derives the columns by differentiating the logarithmic derivative identity.
For any characteristic-two cover with $q=8$ and $2\delta_{\max}<8$,
`reconstruction` proves that the derivative triple $(132,-5520,40992)$
is equivalent to the multiset $\{1,1,2\}$.

[Example 5.3](../main.tex#L1555) is proved in
[ExampleFiveThree](../../../lean/Ramification/Ramification/ExampleFiveThree.lean).
The lemmas `cubic_rank`, `quintic_rank` and `pole_rank` identify the local
ranks. Theorem `exampleFiveThree` gives the exact zeros and the collision
at $\delta=2$. The lemmas `zero_lines` and `center_zeros` give the two
vertical lines and invariance under centering.

### Remaining results

| Result | Estimated difficulty | Main work |
| --- | --- | --- |
| [Example 4.9](../main.tex#L1399) | Hard | Construct both double covers of the same genus-one target. Prove one is étale and locate the two wild poles of the other. Reuse the cusp and pole losses. |
| [Proposition 5.5](../main.tex#L1627) | Very hard | Compute the completed images for a double root and two simple roots in odd characteristic. Compare the Smith exponents for every $e\ge 2$. |

## Verified foundations

### Finite support

For a coherent sheaf $T$ with finite support on a scheme locally of finite type
over $k$, [`Curves.eulerCharBelow_of_finite_support`](../../../lean/Curves/Curves/FiniteSupport.lean#L232)
proves

$$
\chi_k(T)=\sum_{P\in\operatorname{Supp}T}
  [\kappa(P):k]\,\operatorname{length}_{\mathcal O_{X,P}}T_P.
$$

The support consists of closed points. Arbitrary germs there glue to global
sections, and the sheaf is flasque. Thus cohomology vanishes in all positive
degrees. Pushing forward from the finite subscheme cut out by the annihilator
gives finite-dimensional global sections. Lean checks that the
[local lengths are finite](../../../lean/Curves/Curves/FiniteSupport.lean#L199)
before converting lengths to natural numbers. The [closed-point sum](../../../lean/Curves/Curves/FiniteSupport.lean#L248)
also works on singular curves.

For an injection $E\hookrightarrow F$ of coherent sheaves on a regular proper
integral curve with generically zero cokernel $T$,
[`Curves.eulerCharBelow_sub_eq_cokernel_length`](../../../lean/Curves/Curves/FiniteSupport.lean#L272)
identifies $\chi_k(F)-\chi_k(E)$ with the same sum. The
[one-point check](Targets.lean#L400) retains both multiplicities and residue degrees.

### Trace pairing

For a finite dominant map $h:Z\to Y$ of integral schemes with regular curve
base, flatness and normality of the base follow from the valuation rings at
its points. The rank of $\mathcal B=h_*\mathcal O_Z$ is
$[K(Z):K(Y)]$ by [`Curves.Cover.bundle_rank`](../../../lean/Curves/Curves/TraceFormula.lean#L54).
The [trace on sections](../../../lean/Curves/Curves/Trace.lean) comes from
integrality of field traces. The [pairing](../../../lean/Curves/Curves/Pairing.lean)
sends $b$ to $a\mapsto\operatorname{Tr}(ab)$. Separability gives injectivity.
[Equality of ranks](../../../lean/Curves/Curves/BundleRank.lean) gives
[bijectivity on the generic stalk](../../../lean/Curves/Curves/GenericCokernel.lean),
so $T=\operatorname{coker}(\mathcal B\to\mathcal B^\vee)$ has finite support.

For a cover over $k$ with $Y$ proper,
[`Curves.Cover.trace_length_over`](../../../lean/Curves/Curves/TraceFormula.lean#L141)
combines the cokernel formula with $\chi_k(Y,\mathcal B)=\chi_k(Z)$ to prove

$$
\chi_k(Y,\mathcal B^\vee)-\chi_k(Z)
=\sum_{Q\in Y_{\mathrm{cl}}}[\kappa(Q):k]\,
  \operatorname{length}_{\mathcal O_{Y,Q}} T_Q.
$$

The [axiom audit](Targets.lean#L416) includes the rank, trace and length results.
The [source formula](#different-formula-on-the-source) computes this sum over $Z$.

### Local different

Let $A\subset B$ be a finite extension of DVRs with separable fraction-field
extension $L/K$. Write $C$ for the cokernel of the adjoint of the trace form.
[`traceCokernelEquiv`](../../../lean/Curves/Curves/TraceDual.lean#L104)
identifies $C$ with $\mathfrak D^{-1}/B$ as an $A$-module.
The [DVR calculation](../../../lean/Curves/Curves/Different.lean#L39)
proves $\mathfrak D=\mathfrak m_B^d$ and
$\operatorname{length}_B(\mathfrak D^{-1}/B)=d$. Over $A$ the length
is $[\kappa(B):\kappa(A)]d$. No monogenicity or residue separability is required.

For a finite torsion-free Dedekind domain $B$ over $A$ with separable
fraction-field extension,
[`Curves.Different.semilocal_traceCokernel_length`](../../../lean/Curves/Curves/SemilocalTrace.lean#L30)
proves

$$
\operatorname{length}_A C =
\sum_{\mathfrak p\mid\mathfrak m_A}
  [\kappa(\mathfrak p):\kappa(A)]\,
  v_{\mathfrak p}(\mathfrak D_{B/A}).
$$

The proof uses [base change of trace cokernels](../../../lean/Curves/Curves/TraceBaseChange.lean#L54)
and TauCeti's integral semilocal isomorphism over the completed DVR.
[The product formula](../../../lean/Curves/Curves/TraceProduct.lean#L114)
splits the cokernel into the local quotients and gives the corresponding
ground-field weights. The [audit](Targets.lean#L456) checks these results
in the namespace `Curves.Different`.

### Stalk comparison

Let $h:Z\to Y$ be a finite dominant separable map over $k$ from a normal
integral scheme to a regular proper integral curve. For a closed point $Q$ of
$Y$, write $A_Q=\mathcal O_{Y,Q}$ and $B_Q$ for its integral closure in $K(Z)$.
[Localization of the integral closure](../../../lean/Curves/Curves/LocalLattice.lean)
identifies the pushforward stalk with $B_Q$ as an $A_Q$-module, sending
each germ to its rational function. The [dual comparison](../../../lean/Curves/Curves/DualStalk.lean)
respects evaluation on these germs. Consequently
[`Curves.Cover.pairing_stalk`](../../../lean/Curves/Curves/StalkTrace.lean#L124)
identifies the stalk map with $b\mapsto(a\mapsto\operatorname{Tr}_{B_Q/A_Q}(ab))$.

Passing to [cokernels](../../../lean/Curves/Curves/CokernelStalk.lean)
and applying the semilocal calculation gives
[`Curves.Cover.euler_sub_eq_different`](../../../lean/Curves/Curves/DifferentFormula.lean#L122).

$$
\chi_k(Y,\mathcal B^\vee)-\chi_k(Z)
=\sum_{Q\in Y_{\mathrm{cl}}}[\kappa(Q):k]
  \sum_{\mathfrak p\mid\mathfrak m_Q}
  [\kappa(\mathfrak p):\kappa(Q)]\,
  v_{\mathfrak p}(\mathfrak D_{B_Q/A_Q}).
$$

The inner sum is `Curves.Cover.differentAt`. It has
[finite support](../../../lean/Curves/Curves/DifferentFormula.lean#L105) in $Q$.
Lean also proves the difference is nonnegative. The [audit](Targets.lean#L499)
includes the stalk comparisons and both formulas.

### Different formula on the source

For a normal source curve $Z$, the [branch correspondence](../../../lean/Curves/Curves/CoverBranches.lean#L156)
matches each closed point $P$ of $Z$ over $Q$ with a prime $\mathfrak p$
of $B_Q$ above $\mathfrak m_Q$. The [localization argument](../../../lean/Curves/Curves/BranchLocalization.lean#L39)
identifies $\mathcal O_{Z,P}$ with $(B_Q)_{\mathfrak p}$ inside $K(Z)$.
This [determines the prime uniquely](../../../lean/Curves/Curves/CoverBranches.lean#L209).
The [completion comparison](../../../lean/Curves/Curves/SourceDifferent.lean#L35)
identifies $d_P=v_{\mathfrak p}(\mathfrak D_{B_Q/A_Q})$ with the different
exponent of the completed valuation rings.

Multiplying $[\kappa(Q):k]$ by the relative residue degree gives
$[\kappa(P):k]$. The [fiber sum](../../../lean/Curves/Curves/SourceDifferent.lean#L130)
and positivity of these degrees give [finite support](../../../lean/Curves/Curves/SourceDifferent.lean#L157)
for $P\mapsto d_P$. Reindexing yields the [verified identity](../../../lean/Curves/Curves/SourceDifferent.lean#L197)

$$
\chi_k(Y,\mathcal B^\vee)-\chi_k(Z)
=\sum_{P\in Z_{\mathrm{cl}}}[\kappa(P):k]\,d_P.
$$

The [axiom audit](Targets.lean#L525) covers the correspondence, completion
and reindexing. The [separable case of Theorem A](#separable-case-of-theorem-a)
uses this comparison at the completed branches.

### Separable Riemann–Hurwitz

For a rank $r$ vector bundle $E$ on a regular proper integral curve $Y$,
[the dual Euler characteristic identity](../../../lean/Curves/Curves/RiemannRoch.lean#L49) is

$$
\chi_k(E)+\chi_k(E^\vee)=2r\chi_k(Y).
$$

An equal-rank inclusion and its dual have [equal cokernel lengths](../../../lean/Curves/Curves/DualLength.lean#L53)
because the [map on dual stalks](../../../lean/Curves/Curves/DualStalk.lean#L162)
is the transpose and the determinant is unchanged. The finite-support formula
therefore makes the sum [invariant under such inclusions](../../../lean/Curves/Curves/DualEuler.lean#L82).
Extend the graph of a trivialization on a nonempty open to a quasicoherent
subsheaf of $E\oplus\mathcal O_Y^r$. It is [locally free](../../../lean/Curves/Curves/Subbundle.lean#L56)
and [both projections](../../../lean/Curves/Curves/GraphBundle.lean#L70) are equal-rank inclusions.
This reduces the identity to the free bundle.

Apply the identity to $\mathcal B=h_*\mathcal O_Z$ and use the
[different formula on the source](#different-formula-on-the-source). For a finite
dominant separable map of proper integral curves with $Z$ normal and $Y$ regular,
[the resulting formula](../../../lean/Curves/Curves/RiemannHurwitz.lean#L30) is

$$
\sum_{P\in Z_{\mathrm{cl}}}[\kappa(P):k]d_P
=2\bigl([K(Z):K(Y)]\chi_k(Y)-\chi_k(Z)\bigr).
$$

Lean also proves [nonnegativity of the right side](../../../lean/Curves/Curves/RiemannHurwitz.lean#L49).
The [audit](Targets.lean#L548) checks the comparison lemmas and both identities.

### Definition 2.1

Use the affine module description of vector bundles on $\operatorname{Spec} R$ for
a discrete valuation ring (DVR) $R$. Only the target needs to be finite free.
Take `E = LinearMap.range φ`. The following declarations are in `Ramification.DVR`.

| File | What Lean checks |
| --- | --- |
| [Filtration](../../../lean/Ramification/Ramification/Filtration.lean) | `mem_filtration_iff` identifies $F^n$ with the image of $E\cap\mathfrak m^n N$ in $\kappa\otimes_R E$. The filtration is decreasing, starts at the whole fibre, has the expected kernel at level one and eventually vanishes. |
| [Graded pieces](../../../lean/Ramification/Ramification/Filtration.lean#L80) | `multiplicity` is the dimension of the graded quotient. `finrank_filtration` counts the Smith orders at least $n$, and `multiplicity_eq_count` counts those equal to $n$. |
| [Definition](../../../lean/Ramification/Ramification/Definition.lean) | `hilbertPolynomial` uses the intrinsic multiplicities. Lean proves $P(1)=\dim_\kappa V=r$, the Smith formulas, positivity of weighted rank at positive generic rank, real analyticity and interpolation between generic and special rank. |
| [Base change](../../../lean/Ramification/Ramification/BaseChange.lean) | `scaledLoss_baseChange` proves invariance for an injective map of DVRs. If $\pi$ has normalized order $e$ upstairs, compatibility of the valuation scales means $e c'=c$. |

Lean obtains finiteness by bounding the Smith orders. This proof also covers images
of less than full rank. [The rectangular example](Targets.lean#L67) checks that
$x\mapsto(\pi^n x,0)$ has polynomial $T^n$ over every DVR.

### Remark 2.2

The three rules and their uniqueness consequence are in `Ramification.DVR`.

| File | What Lean checks |
| --- | --- |
| [Composition](../../../lean/Ramification/Ramification/Composition.lean) | `below_comp` compares the number of Smith exponents below each integer cutoff. Summing the differences of consecutive weights gives `weightedRank_comp` for $t\ge 0$, even when composition lowers the rank. |
| [Rules](../../../lean/Ramification/Ramification/Rules.lean) | `weightedRank_scalar` and `weightedRank_prodMap` prove normalization and additivity for every real parameter. |
| [Uniqueness](../../../lean/Ramification/Ramification/Uniqueness.lean) | `canonicalRule` satisfies the three rules. For any analytic assignment satisfying them at positive parameters, `RankRule.unique` and `RankRule.unique_loss` give equality on all of $\mathbb R$ for each nonzero map. |

The proof factors a nonzero map and its Smith diagonal through each other.
The scalar and direct-sum rules then determine the diagonal's value. Real
analyticity extends equality from the positive half-line. The geometric rank
and the difference of logarithms are `weightedRank_generic` and `loss_eq_log_sub`
in [Definition](../../../lean/Ramification/Ramification/Definition.lean).

For the global statement, [Global](../../../lean/Ramification/Ramification/Global.lean)
uses TauCeti's `Scheme.IsCurveOver k` with regular local rings. This covers regular
proper integral curves, including the projective curves in the paper. The map
may be any morphism of finite locally free sheaves.
[Curves.ClosedPoints](../../../lean/Curves/Curves/ClosedPoints.lean) supplies
finite residue fields over the base and DVR stalks. In `Ramification.Curve`,
`localLoss_smith` expresses each stalk loss using orders in the function field.
`globalLoss_eq_sum` computes the sum weighted by $[\kappa(P):k]$ over one finite
set of closed points for all real parameters.

[Curves.Generic](../../../lean/Curves/Curves/Generic.lean) proves that the stalk
cokernel is free away from finitely many points by localizing on an affine
neighbourhood of the generic point. [Vanishing](../../../lean/Ramification/Ramification/Vanishing.lean)
proves that a free cokernel forces every Smith exponent to vanish. Together
these give `finite_support_localLoss`.

### Proposition 2.3

All three parts hold for maps over a DVR. The proofs use the Smith exponents in
any order. By `multiplicity_eq_count` these give the jumps of Definition 2.1
with their multiplicities.

| Part | What Lean checks in `Ramification.DVR` |
| --- | --- |
| 1 and 2 · [Derivatives](../../../lean/Ramification/Ramification/Derivatives.lean) | `hasDerivAt_loss_zero` gives the mean jump at positive rank. `hasDerivAt_scaledLoss_zero` multiplies the slope by the valuation scale. `hasDerivAt_deriv_loss_zero` and `neg_second_deriv_loss` give the signed second derivative and the variance. |
| 1 · [Torsion](../../../lean/Ramification/Ramification/Torsion.lean) | `torsionEquiv` identifies the torsion of the cokernel with $\prod_i R/\mathfrak m^{a_i}$, even for rectangular maps. `length_torsion` gives $\sum_i a_i$ and `annihilator_torsion` characterizes annihilation by $\mathfrak m$. |
| 1 · [Rank drop](../../../lean/Ramification/Ramification/RankDrop.lean) | `rankDrop_eq_count` counts positive jumps. `rankDrop_le_length` and `length_eq_rank_mul_mean` give the bound and length formula. `rankDrop_eq_length_iff` and `rankDrop_eq_length_iff_annihilated` prove both equality criteria. |
| 3 · [Tensor products](../../../lean/Ramification/Ramification/Tensor.lean) | `smithTensor` constructs a Smith presentation of the actual tensor map. `exponent_tensor` gives pairwise sums, `weightedRank_tensor` gives multiplicativity, and `loss_tensor` gives additivity at every real parameter. |

For later applications, `length_eq_rank_mul_deriv` and
`rank_sub_special_le_rank_mul_deriv` need no choice of Smith basis.
The [repeated-jump check](Targets.lean#L173) verifies slope $2/3$ and second
derivative $-2/9$ for $(0,1,1)$.

### Theorem 2.4

[`Ramification.DVR.conductor_duality`](../../../lean/Ramification/Ramification/Duality.lean#L122)
proves all three parts together. It takes $A$ as an $R$-subalgebra of the
finite free algebra $B$, equal positive ranks, a uniformizer and the relative
Gorenstein condition. `IsGorenstein` uses the paper's rank-one formulation.
There is a functional $\rho$ such that each $R$-linear form on $A$ is uniquely
$y\mapsto\rho(xy)$ for some $x\in A$. The theorem constructs the ordered Smith
list and the least conductor exponent $m$.

| Part | Lean proof |
| --- | --- |
| 1 · [Conductor](../../../lean/Ramification/Ramification/Conductor.lean) | Restrict functionals from $B$ to $A$. Clear denominators with $\pi^m$ to identify the image under the perfect pairing with $\mathfrak c$. In dual bases the inclusion has the same Smith coefficients. |
| 1 · [Length](../../../lean/Ramification/Ramification/ConductorLength.lean) | Realize $\mathfrak c/\pi^mB$ as the image of $\mathfrak c$ in $A/\pi^mB$. Its length plus $2\sum_i a_i$ is $nm$. Differentiating the [centered rank](../../../lean/Ramification/Ramification/Centered.lean) gives `twice_centered_deriv`. |
| 2 · [Functional equation](../../../lean/Ramification/Ramification/Duality.lean#L99) | `conductor_tfae` links conductor equality, reflected pairs, complex evenness, the real loss equation and vanishing of the higher odd derivatives. |
| 3 · [Pairs](../../../lean/Ramification/Ramification/Pairs.lean) | [Ordered Smith comparison](../../../lean/Ramification/Ramification/Diagonal.lean) applied to $\pi\mathfrak c\subseteq\pi^m B\subseteq\mathfrak c$ bounds the reflected sums. `one_step` counts the smaller sums by $a_i+a_{n-1-i}+1=m$, which also works when $m=0$. |

For the converse in part 2, [analyticity](../../../lean/Ramification/Ramification/Odd.lean)
gives $\mathcal L(t)-\mathcal L(-t)=2t\mathcal L'(0)$. For $t>0$, the bounds
$r(t)\le n$ and $r(-t)\ge e^{mt}$ force $m\le 2\mathcal L'(0)$.
The length identity then forces the conductor quotient to vanish.
The [identity inclusion check](Targets.lean#L252) constructs a generator for
$R\subseteq R$ and applies the theorem with $m=0$.

### Lemma 2.5

[`Ramification.Dedekind.rank_factorization_complete`](../../../lean/Ramification/Ramification/Galois.lean#L102)
uses a complete DVR $O$ with fraction field $F$, a finite separable extension
$E/F$ and a finite normal separable extension $L/F$ containing $E$.
The rings of integers are the integral closures of $O$. The theorem takes
a generator $\theta$ of $\mathcal O_E$ over $O$, counts the embeddings,
proves injectivity and returns [`Formula`](../../../lean/Ramification/Ramification/Formula.lean#L29).

| Step | Lean proof |
| --- | --- |
| Rings of integers | [Complete](../../../lean/Ramification/Ramification/Complete.lean) proves that a finite domain over a complete local Noetherian ring is local by lifting idempotents. This makes the integral closure in $L$ a DVR. The completion argument uses the same Lean universe for $O$ and $L$. |
| Dedekind map | [Embedding](../../../lean/Ramification/Ramification/Embedding.lean) identifies the image with the algebra generated by the tuple of conjugates. [Galois](../../../lean/Ramification/Ramification/Galois.lean) restricts the field embeddings to the integral closures and proves transitivity by lifting the embeddings to automorphisms of $L$. |
| Congruence classes | [Levels](../../../lean/Ramification/Ramification/Levels.lean) proves that each class splits into equally many subclasses. [Residues](../../../lean/Ramification/Ramification/Residues.lean) constructs one ordering compatible with all the moduli and proves $c_r=m$ for large $r$. |
| Smith orders | [Newton](../../../lean/Ramification/Ramification/Newton.lean) computes the valuation of each diagonal pivot and proves it divides its whole column. [Interpolation](../../../lean/Ramification/Ramification/Interpolation.lean) divides out these pivots to obtain a unitriangular matrix. This proves the step cited from Künzer and Weber directly. [`Formula.orders`](../../../lean/Ramification/Ramification/Formula.lean#L40) identifies the orders of any sorted Smith presentation with $\sum_{r\ge1}\lfloor j/c_r\rfloor$. |
| Polynomial and zeros | [Breaks](../../../lean/Ramification/Ramification/Breaks.lean) enumerates the distinct values from $1$ to $m$. [Digits](../../../lean/Ramification/Ramification/Digits.lean) proves the mixed-radix product and handles constant factors when showing that every complex zero is a root of unity. |

The [repeated-level check](Targets.lean#L368) gives $2(1+T^2)$ when the
positive-level counts start with $2,2,4$ and $m=4$. A repeated count contributes
to the Smith orders twice even though it appears just once in the product index.

### Local slope

For the derivative assertion of [Theorem 2.6(3)](../main.tex#L644), let $E/F$
be finite separable and $L/F$ finite normal separable containing $E$.
The [trace Gram matrix](../../../lean/Ramification/Ramification/EmbeddingTrace.lean#L89)
over $\mathcal O_L$ is $D^{\mathsf t}D$ in integral bases, where $D$ is
the Dedekind embedding. Thus the discriminant is $(\det D)^2$ after base
change. Its nonvanishing gives injectivity. Its order over $\mathcal O_F$
is $[\kappa_E:\kappa_F]d_{E/F}$, with the full residue degree. Multiplying
by $e(L/F)$ and using the [local degree formula](../../../lean/Ramification/Ramification/EmbeddingLength.lean#L32)
gives the [length identity](../../../lean/Ramification/Ramification/EmbeddingLength.lean#L156)

$$
2\operatorname{length}_{\mathcal O_L}\operatorname{coker}D
=[E:F]e(L/E)d_{E/F}.
$$

[Proposition 2.3](#proposition-23) gives the [initial slope](../../../lean/Ramification/Ramification/EmbeddingSlope.lean#L64)
$e(L/E)d_{E/F}/2$. Scaling the argument by $1/e(L/E)$ gives
[the normalized slope](../../../lean/Ramification/Ramification/EmbeddingSlope.lean#L86)
$d_{E/F}/2$. The [vanishing criterion](../../../lean/Ramification/Ramification/EmbeddingSlope.lean#L107)
uses the length identity in one direction and the derivative in the other.

The [complete DVR theorem](../../../lean/Ramification/Ramification/EmbeddingSlope.lean#L160)
constructs the DVR instances for both integral closures without assuming
monogenicity. It takes $\mathcal O_F$, $E$ and $L$ in the same Lean universe.
The individual slope lemmas allow separate universes given the DVR instances.
The [audit](Targets.lean#L571) checks these results. [Smith symmetry](../../../lean/Ramification/Ramification/DedekindSymmetry.lean)
and the [functional equation](../../../lean/Ramification/Ramification/SeparableSymmetry.lean)
give vanishing of the higher odd derivatives. [WeightedRank](../../../lean/Ramification/Ramification/WeightedRank.lean)
also proves the zero locations and even-derivative signs under the hypotheses of Theorem 2.6.

### Separable case of Theorem A

For $q=1$, take $Z=X$ and $h=f$. The [local loss](../../../lean/Ramification/Ramification/Separable.lean#L30)
uses the [completed extension](../../../lean/Ramification/Ramification/BranchLoss.lean#L70)
at the prime over $Q=h(P)$ corresponding to $P$. Any prime recovering the
[source stalk](../../../lean/Ramification/Ramification/Separable.lean#L44)
inside the function field gives the same function.

For each completed extension $E/F$, use a normal closure inside an algebraic
closure of $F$. It embeds into any finite Galois extension $M/F$ containing
$E$. [Extending scalars and reindexing the embeddings](../../../lean/Ramification/Ramification/EmbeddingBaseChange.lean#L50)
preserves the Smith data after rescaling. The [tower formula](../../../lean/Ramification/Ramification/Intrinsic.lean#L56)
compares the two scales even if the field embedding moves $E$. This proves
[independence of the splitting field](../../../lean/Ramification/Ramification/Intrinsic.lean#L98)
for all real parameters. [Tensoring with the identity](../../../lean/Ramification/Ramification/Intrinsic.lean#L126)
gives the same function as required by the manuscript. The complete local
construction uses a common Lean universe for the DVR and the fields.

The [integral closure comparison](../../../lean/Ramification/Ramification/EmbeddingSlope.lean#L131)
and [completion comparison](../../../lean/Curves/Curves/SourceDifferent.lean#L35)
identify the local different exponent with $d_P$. Thus the [support of the local losses](../../../lean/Ramification/Ramification/Separable.lean#L81)
equals the finite support of $P\mapsto d_P$. Differentiate the
[fixed finite sum](../../../lean/Ramification/Ramification/Separable.lean#L95)
and apply [separable Riemann–Hurwitz](#separable-riemannhurwitz) to get

$
\mathcal L_h'(0)=\tfrac12\sum_P[\kappa(P):k]d_P
=n_s\chi_k(Y)-\chi_k(Z)\ge 0.
$

The [Lean theorem](../../../lean/Ramification/Ramification/Separable.lean#L134)
uses a finite dominant separable map of proper integral curves with normal
source and regular target. The [audit](Targets.lean#L598) checks the local
construction, the changes of splitting field and the global identity.

### Lemma 2.8

Let $B$ be a complete DVR over $k$ with finite residue degree $d$, and
$A\subseteq B$ a $k$-subalgebra of finite colength. For any positive $q$
with $B^q\subseteq A$, [choose a uniformizer](../../../lean/Ramification/Ramification/Normalization.lean#L48)
and evaluate $k[[X]]$ at $X=t^q$. The proof works in arbitrary characteristic.
For a single parameter the containment $t^q\in A$ suffices.

The [conductor proof](../../../lean/Ramification/Ramification/Parameter.lean#L44)
uses the action of $A$ on $B/A$. Its kernel is nonzero since the endomorphism
space is finite dimensional and $A$ is infinite dimensional over $k$.
Thus $t^nB\subseteq A$ for some $n$. Truncating power series now gives
$k[[t^q]]\subseteq A$. [Lifting generators](../../../lean/Ramification/Ramification/ParameterRank.lean#L95)
from $B/t^qB$ gives finiteness, and the fiber dimension is $qd$.
The [two free lattices](../../../lean/Ramification/Ramification/Normalization.lean#L118)
have this same rank because the quotient is torsion.

For any Smith presentation with exponents $a_i$, the [truncation formula](../../../lean/Ramification/Ramification/Torsion.lean#L123)
over a DVR yields the [intrinsic dimensions](../../../lean/Ramification/Ramification/Normalization.lean#L91)
$$
b_j=\dim_k B/(A+\mathfrak m_B^{qj})=\sum_i\min(a_i,j).
$$
The difference $b_{j+1}-b_j$ counts exponents greater than $j$. Together
with the rank this determines every coefficient of the [Smith polynomial](../../../lean/Ramification/Ramification/NormalizationLoss.lean#L36).
Hence the loss is independent of the uniformizer and evaluation map.
Rescaling by $q$ gives the [weighted slope](../../../lean/Ramification/Ramification/NormalizationLoss.lean#L131)
$d\,(\mathcal L^{(q)}_{B/A})'(0)=\dim_k(B/A)$. The entire function vanishes
exactly when this dimension is zero.

Over a [splitting ring](../../../lean/Ramification/Ramification/NormalizationBaseChange.lean#L63)
of relative index $e$, the variable has order $qe$. Dividing the orders by
$e$ recovers the normalization loss. The [audit](Targets.lean#L627) checks
the construction, the slope and the local tensor decomposition.

### Normalization formula

For a finite modification $\nu:V\to W$ of proper integral curves, put
$T=\nu_*\mathcal O_V/\mathcal O_W$. The [support of the quotient](../../../lean/Curves/Curves/Modification.lean#L43)
is the conductor locus and is finite. The [Euler characteristic formula](../../../lean/Curves/Curves/Modification.lean#L85)
combines TauCeti's `eulerCharBelow_trivial_of_isModification` with the
[finite-support formula](#finite-support), allowing singular $W$.
$$
\chi_k(V)-\chi_k(W)=\sum_{Q\in W_{\rm cl}}\dim_k T_Q.
$$

If $P$ is the unique point over $Q$, [the direct image stalk](../../../lean/Curves/Curves/SingletonStalk.lean#L99)
gives a [local description](../../../lean/Curves/Curves/LocalDelta.lean#L54)
of $T_Q$ as $\mathcal O_{V,P}/\mathcal O_{W,Q}$. [Completion](../../../lean/Curves/Curves/CompletedQuotient.lean#L110)
preserves this quotient because it has finite length. For $\nu$ injective
on points, [the sum over the source](../../../lean/Curves/Curves/CompletedDelta.lean#L93)
therefore uses the colengths of completed local rings.

Assume also that $V$ is regular, $q>0$ and every $q$-th power in
$\mathcal O_{V,P}$ comes from $\mathcal O_{W,\nu(P)}$ at every closed $P$.
A [conductor bound](../../../lean/Ramification/Ramification/ModificationLoss.lean#L60)
extends this containment to completions. By [Lemma 2.8](#lemma-28), the local
loss vanishes exactly when the completed colength is zero. The weighted sum
thus has finite support. Lean proves both the [global derivative](../../../lean/Ramification/Ramification/ModificationLoss.lean#L128)
and the [sum of local slopes](../../../lean/Ramification/Ramification/ModificationLoss.lean#L145).
$$
\sum_{P\in V_{\rm cl}}[\kappa(P):k](\mathcal L_{\nu,P}^{(q)})'(0)
=\mathcal L_\nu'(0)=\chi_k(V)-\chi_k(W)\ge 0.
$$

The [audit](Targets.lean#L680) covers the curve theory and the
[normalization loss](Targets.lean#L729).

### Proposition 2.11

Let $C/k$ be a regular proper integral curve and $(k')^q\subseteq k$ for
$q=p^e$. Write $D=C_{k'}$, $W=D_{\rm red}$ and $\nu:V\to W$ for its
normalization. The [Lean statement](../../../lean/Ramification/Ramification/ConstantNormalization.lean#L33)
of [Proposition 2.11](../main.tex#L865) uses the [canonical normalization](../../../lean/Ramification/Ramification/NormalizationIdentity.lean#L63)
and the [following identity](../../../lean/Ramification/Ramification/NormalizationIdentity.lean#L33).
$$
\chi_{k'}(V)-\chi_k(C)=
\sum_{P\in V_{\rm cl}}[\kappa(P):k'](\mathcal L_{\nu,P}^{(q)})'(0)
-\chi_{k'}(D,\mathcal N).
$$

The [affine pushout](../../../lean/Curves/Curves/PowerDescent.lean#L127)
puts $q$-th powers in the original ring. [Normality](../../../lean/Curves/Curves/PowerDescent.lean#L84)
preserves this containment in the integral closure after reduction.
The projection $D\to C$ is a [homeomorphism on points](../../../lean/Curves/Curves/PowerCharts.lean#L157),
so [the reduction is an integral curve](../../../lean/Curves/Curves/ReducedExtension.lean#L37).
The [stalk calculation](../../../lean/Curves/Curves/ReducedExtension.lean#L56)
gives both hypotheses of the [normalization formula](#normalization-formula).

The [two affine opens](../../../lean/Curves/Curves/ReductionEuler.lean#L60)
pulled back from $C$ give $H^2(D,\mathcal N)=0$. Applying additivity to
$0\to\mathcal N\to\mathcal O_D\to i_*\mathcal O_W\to0$ and using
[flat base change](../../../lean/Curves/Curves/ConstantEuler.lean#L43) gives
$\chi_k(C)=\chi_{k'}(D,\mathcal N)+\chi_{k'}(W)$. The extension may be infinite.
When $D$ is reduced, [the direct version](../../../lean/Ramification/Ramification/ConstantNormalization.lean#L44)
uses $W=D$ and correction zero.

### Frobenius twists

For geometrically integral $X$, use the $e$-fold Frobenius on $k$ as the
[field structure map](../../../lean/Ramification/Ramification/ConstantNormalization.lean#L55).
Suppose $h:Z\to Y$ is finite dominant separable and $\nu:Z\to X^{(q)}$ is a
finite modification, with $X,Y,Z$ regular proper integral curves.
The [weighted sum of the two local losses](../../../lean/Ramification/Ramification/FactorLoss.lean#L41)
equals $\mathcal L_h+\mathcal L_\nu$. Lean proves
[the resulting identity](../../../lean/Ramification/Ramification/ConstantNormalization.lean#L72)
$$
(\mathcal L_h+\mathcal L_\nu)'(0)=\deg(h)\chi_k(Y)-\chi_k(X)\ge0.
$$
The [audit](Targets.lean#L742) checks the algebra, geometry and
[paper statements](Targets.lean#L801).

### Separable factorization

For a finite dominant map $f:X\to Y$ of regular proper integral curves,
let $E$ be the separable closure of $k(Y)$ in $k(X)$. The
[normalization of $Y$ in $E$](../../../lean/Curves/Curves/FieldNormalization.lean#L49)
has function field $E$ over $k(Y)$. The inclusion into $k(X)$ extends by
[normality of $X$](../../../lean/Curves/Curves/IntermediateCurve.lean#L28).
This gives a [regular intermediate curve](../../../lean/Curves/Curves/IntermediateCurve.lean#L66)
and finite dominant maps $X\xrightarrow{\pi} Z\xrightarrow{h}Y$ with
$h\circ\pi=f$. The [degree calculations](../../../lean/Curves/Curves/SeparableFactor.lean#L44)
show that $h$ is separable of degree $n_s$ and $\pi$ purely inseparable of
degree $q=p^e$ in positive characteristic.

### Relative powers and the twist map

Let $F=k(X)$ and $q=p^e$. For a geometrically reduced one-variable function
field, a separating parameter $t$ gives $F=kF^q(t)$ since the remaining
extension is both separable and purely inseparable. Thus the index of
$kF^q$ is at most $q$. Any [purely inseparable subfield of index $q$](../../../lean/Curves/Curves/RelativePowers.lean#L66)
containing $k$ contains $kF^q$, so equality follows. Applying this to the
separable closure of $k(t^q)$ in $F$ gives the
[degree formula](../../../lean/Curves/Curves/PowerDegree.lean#L52)
$[F:kF^q]=q$ without assuming $k$ perfect.

For geometrically integral $X$, [pullback by $\pi$](../../../lean/Curves/Curves/FactorField.lean#L70)
identifies $k(Z)$ with $kF^q$. Generalizing the
[reverse Frobenius construction for surfaces](../../../lean/Surfaces/Surfaces/Eff/RootFactor.lean#L82)
to arbitrary iterates, we [extend the generic map](../../../lean/Curves/Curves/ReverseFrobenius.lean#L31)
and obtain $\nu:Z\to X^{(q)}$ with $\nu\circ\pi$ equal to relative Frobenius.
The composite pullback contains $k$ and $F^q$, so $\nu$ induces an isomorphism
on function fields. The [normalization criterion](../../../lean/Curves/Curves/BirationalCover.lean)
then gives a [finite modification](../../../lean/Curves/Curves/TwistModification.lean#L66).

[`riemannHurwitz_factorLoss`](../../../lean/Ramification/Ramification/Factorization.lean#L61)
constructs $Z$, $e$ and $\nu$ from $f$ and proves
$\chi_k(X)=n_s\chi_k(Y)-L'(0)$ and $L'(0)\ge 0$ for the sum $L$ of the two
factor losses. The [audit](Targets.lean#L831) checks these constructions.

### Tensor loss on the intermediate curve

The [completion comparison](../../../lean/Curves/Curves/BranchCompletion.lean#L50)
identifies the completed stalk at $P$ with the ring of integers of the
completed branch field. The proof compares the quotients modulo every
power of the prime, then uses TauCeti's completion theorem for localizations.

[Transport of the ramification index](../../../lean/Ramification/Ramification/BranchTensor.lean#L21)
ensures both maps use the same normalized valuation. For any finite normal
separable splitting field, branch identification and parameter, the
[local tensor calculation](../../../lean/Ramification/Ramification/TensorLoss.lean#L50)
gives $\mathcal L_{D_P\otimes N_P,v_P}=\mathcal L_P^{\rm sep}+\mathcal L_P^{\rm ins}$
at every real argument. For $q=1$, the completed image contains every element,
so its colength vanishes and the identity map gives the required second factor.

[On the curve](../../../lean/Ramification/Ramification/CurveTensor.lean#L37),
the local tensor losses have finite support and their residue-degree weighted
sum equals the previously constructed factor loss.
[`riemannHurwitz_tensorLoss`](../../../lean/Ramification/Ramification/TensorFormula.lean#L31)
therefore gives $\chi_k(X)=n_s\chi_k(Y)-\mathcal L_f'(0)$ and
$\mathcal L_f'(0)\ge 0$ on the constructed intermediate curve.

### Comparison of intermediate curves

For any fixed intermediate field embedding, the
[unique isomorphism](../../../lean/Curves/Curves/IntermediateIso.lean#L54)
between two regular models respects both factor maps. It also
[respects the maps to the twist](../../../lean/Curves/Curves/IntermediateIso.lean#L115)
when their composites with the cover have the same first projection.

The isomorphism identifies the [completed images](../../../lean/Curves/Curves/CompletedIso.lean#L69)
and all powers of the maximal ideals. Hence the dimensions of
$B/(A+\mathfrak m_B^{qj})$ agree for every $j$. Successive differences
give the same Smith multiplicities, so the
[local normalization losses](../../../lean/Ramification/Ramification/NormalizationIso.lean#L88)
agree as functions. [Reindexing with the residue degrees](../../../lean/Curves/Curves/ClosedIso.lean#L41)
gives equality of the global normalization losses.
[`tensorLoss_eq_iff_separable`](../../../lean/Ramification/Ramification/ModelComparison.lean#L34)
then cancels this common summand.

## Verification

Build the library and check its exported results from the repository root.

```bash
cd lean/Ramification
lake --wfail build Ramification Curves
lake env lean -j1 -DautoImplicit=false -DwarningAsError=true ../../papers/ramification/lean-blueprint/Targets.lean
```

The 3,040 `#print axioms` checks report only `propext`, `Classical.choice` and
`Quot.sound`. Record any extra hypotheses alongside each future theorem, especially
Stöhr's conductor formulas and the Hilario–Stöhr
stabilization bound. Mark a manuscript result complete only after checking its full
statement and deriving every additional input.
