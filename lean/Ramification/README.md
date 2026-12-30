# Ramification

Lean formalization of
[Riemann–Hurwitz and Geometric Singularities via Arithmetic Tensor Geometry](../../papers/ramification/main.tex).
The [proof plan](../../papers/ramification/lean-blueprint/README.md) prioritizes
Theorems A, B and C and the prerequisites needed for each. [Theorem A](Ramification/GlobalLoss.lean#L126),
[Theorem B(1)](Ramification/TheoremBOne.lean),
[Theorem B(2)](Ramification/TheoremBTwo.lean), its
[explicit linear system](Ramification/TheoremBLinear.lean) and
[Theorem B(3)](Ramification/TheoremBThree.lean) are proved. [TheoremC](Ramification/TheoremC.lean)
recovers both losses and the weighted indices from the full loss for tame
covers in positive characteristic. [TameEven](Ramification/TameEven.lean)
proves the second assertion of Theorem C. The even derivatives at zero
determine the separable loss and all residue-weighted tame indices greater
than one, without either degree as input.
[GeneralLoss](Ramification/GeneralLoss.lean) proves its Euler characteristic
identity. [LossAgreement](Ramification/LossAgreement.lean) proves equality with
the loss of Theorem A and vanishing of the linear correction under its hypotheses.
[TwistFactorization](../Curves/Curves/TwistFactorization.lean) proves Lemma 6.2.
[CompletedHullStalk](../Curves/Curves/CompletedHullStalk.lean) proves the Euler
formula for the completed local defects of a torsion-free coherent sheaf.
[LayerEuler](Ramification/LayerEuler.lean) proves the slope formula for each layer.
[GeneralDegree](Ramification/GeneralDegree.lean) identifies the linear correction
with the difference of vector-bundle degrees. [LayerDeterminant](Ramification/LayerDeterminant.lean)
identifies this difference with the degree of the determinant line.
[TheoremSixOne](Ramification/TheoremSixOne.lean) proves Theorem 6.1 in positive
characteristic, including agreement with the weighted tensor formula for a reduced twist.

Use `import Ramification` for the paper or import individual modules such as
`Ramification.Definition`. The [library root](Ramification.lean) collects the
proofs. Reusable curve theory belongs in the separate [Curves project](../Curves/README.md).
The local Lake dependency on Curves supplies mathlib and TauCeti.

## Verified foundations

[Finite support](../Curves/Curves/FiniteSupport.lean) in Curves gives the Euler
characteristic formula for a coherent sheaf of finite support. For an injection
on a regular curve with generically zero cokernel, it computes the difference
of Euler characteristics from the weighted local cokernel lengths.
For a finite separable cover, the [trace pairing](../Curves/Curves/Pairing.lean)
gives such an injection. The [trace formula](../Curves/Curves/TraceFormula.lean#L141)
expresses the difference between the Euler characteristic of the dual bundle
and that of the source curve as a weighted sum over the base curve.

For a finite extension of DVRs with separable fraction-field extension, the
[local calculation](../Curves/Curves/Different.lean) identifies the trace
cokernel with the inverse different modulo the upper ring. Its length over
the base is the different exponent times the residue degree.
The [semilocal formula](../Curves/Curves/SemilocalTrace.lean) sums these
contributions over all primes above the base point.
The [stalk comparison](../Curves/Curves/StalkTrace.lean#L124) identifies
the sheaf pairing with this algebraic pairing. The [Euler characteristic
formula](../Curves/Curves/DifferentFormula.lean#L122) now sums different
exponents with both relative and ground-field residue degrees. The
[branch correspondence](../Curves/Curves/CoverBranches.lean#L156) and
[source formula](../Curves/Curves/SourceDifferent.lean#L197) rewrite this sum
over the closed points of the source, each weighted by its degree over the ground field.
Applying [Riemann–Roch for a bundle and its dual](../Curves/Curves/RiemannRoch.lean#L49)
to the direct image gives [separable Riemann–Hurwitz](../Curves/Curves/RiemannHurwitz.lean#L30)
in terms of the different.

The `Ramification.DVR` namespace contains the [image filtration](Ramification/Filtration.lean),
[Definition 2.1](Ramification/Definition.lean) and [scalar extension](Ramification/BaseChange.lean).
For Remark 2.2, see [composition](Ramification/Composition.lean),
[the scalar and direct-sum rules](Ramification/Rules.lean) and
[uniqueness](Ramification/Uniqueness.lean). The `Ramification.Curve` namespace
defines [global loss](Ramification/Global.lean) and proves finite support.
Proposition 2.3 covers [derivatives](Ramification/Derivatives.lean),
[torsion in the cokernel](Ramification/Torsion.lean), the
[rank-drop bound and equality criteria](Ramification/RankDrop.lean), and
[tensor products of maps](Ramification/Tensor.lean).
[Theorem 2.4](Ramification/Duality.lean#L122) proves conductor duality, the
five equivalent symmetry conditions and the exact count of reflected pairs
whose sum falls short by one.
[Lemma 2.5](Ramification/Galois.lean#L102) in `Ramification.Dedekind` gives the
Smith exponents of the [Dedekind embedding](Ramification/Embedding.lean)
from congruence counts. It factors the Hilbert polynomial and proves that
all its complex roots are roots of unity.

The [initial slope in Theorem 2.6(3)](Ramification/EmbeddingSlope.lean#L160)
holds for every finite separable extension of complete discretely valued
fields, without a monogenicity hypothesis. The [trace matrix](Ramification/EmbeddingTrace.lean#L89)
determines the [cokernel length](Ramification/EmbeddingLength.lean#L156)
of the Dedekind embedding. After normalization the initial slope is half
the different exponent. The [whole loss function vanishes](Ramification/EmbeddingSlope.lean#L107)
exactly when that exponent is zero.

[Theorem 2.6](Ramification/WeightedRank.lean) combines the symmetry and
slope formulas with zero location and strict alternating signs for the
even derivatives of nonconstant monogenic blocks. The sign proof uses the
differential equation for the hyperbolic tangent and a doubling identity
for geometric sums. [Corollary 2.7](Ramification/GroupRecovery.lean)
recovers all lower group orders by reconstructing conjugate counts from
the ordered Smith exponents and applying orbit–stabilizer.

[Corollary 4.3](Ramification/FiniteModulus.lean) is proved. The conductor
formula bounds the degree by $2G$. Clearing the two denominators produces
at most $8G+2$ exponential terms. The first $4G$ odd derivatives starting
with the third suffice by [finite moment detection](Ramification/Moments.lean).
[Corollary 4.5](Ramification/TheoremBTwo.lean) recovers the geometric genus
under the stated genus bound.

[Lemma 5.1](Ramification/PositiveSmith.lean) now includes strict positivity
of every coefficient through the degree of each geometric factor.
For a quadratic factor the Smith pairing gives a pair summing to one,
so the linear coefficient is positive.

[Example 5.2](Ramification/ExampleFiveTwo.lean) constructs the regular projective
model and its purely inseparable degree-eight cover with coordinate $x^4$.
[EightTwist](Ramification/EightTwist.lean) computes the geometric deltas
$\{1,1,2\}$. [EightMatrix](Ramification/EightMatrix.lean) computes all nine
matrix entries. Under $2\delta_{\max}<8$, the third, fifth and seventh derivatives
$(132,-5520,40992)$ determine this multiset by
[EightRecovery](Ramification/EightRecovery.lean).

[Example 5.3](Ramification/ExampleFiveThree.lean) computes the two cusp ranks
and the rank at an Artin–Schreier pole of order three. It gives the exact
complex zeros, proves $W_2=W_{\mathrm{sep}}$ and checks that centering preserves zeros.

[Corollary 5.4](Ramification/CorollaryFiveFour.lean) is proved.
[CircleCover](Ramification/CircleCover.lean) clears the denominators of the
separable exponents. [EvenSeparation](Ramification/EvenSeparation.lean)
separates the two symmetric products by coprimality on the unit circle.
[EvenFactors](Ramification/EvenFactors.lean) detects the substitution
power before recovering the oriented factors. This argument uses polynomial
uniqueness in place of Hadamard factorization.

[Lemma 4.6](Ramification/MatchingFactors.lean) is proved for the two local models.
[PoleLoss](Ramification/PoleLoss.lean) computes the Artin–Schreier factor at a reduced pole.
[CuspLoss](Ramification/CuspLoss.lean) computes the completed monomial cusp factor and
[CuspDelta](Ramification/CuspDelta.lean) gives $2\delta=q(p-1)$ and higher odd vanishing.

[Proposition 4.7](Ramification/PropositionFourSeven.lean) is proved. [SharpModels](Ramification/SharpModels.lean) constructs both
regular covers and checks their separable and inseparable degrees.
[SharpPair](Ramification/SharpPair.lean) proves that both curves are geometrically integral
and have arithmetic genus $q(p-1)/2$. Both normalized twists are smooth.
The first genus drop is the full arithmetic genus and the second is zero.
[SharpArithmetic](Ramification/SharpArithmetic.lean) uses the tame projection onto the $y$-line.
[SharpGenus](Ramification/SharpGenus.lean) uses the two reduced Artin–Schreier poles.
[SharpSmooth](Ramification/SharpSmooth.lean) computes both geometric genera and proves smoothness
of the second curve. [SharpSeparable](Ramification/SharpSeparable.lean) computes both separable losses.
[SharpCharts](Ramification/SharpCharts.lean) rules out other singular branches, including at infinity.
[CuspRecognition](Ramification/CuspRecognition.lean) uses the two powers and the colength to
identify the completed image. [SharpEquality](Ramification/SharpEquality.lean) proves equality of
the global losses and computes the first geometric delta multiset.

`Ramification.Sharp.propositionFourSeven` takes $e>0$ and $a\notin k^p$.
The four sharpness conclusions are fields of `SharpPair`.
[SharpWitness](Ramification/SharpWitness.lean) gives the completed image $k[[u^p]][u^{q+1}]$
on the normalized twist in `Source.cusp_witness`. Its `rational_examples` specializes
to $k=k_0(a)$ for any constant field of characteristic $p$, including
$k_0=\overline{\mathbb F}_p$.

[Theorem 4.8](Ramification/TheoremFourEight.lean) is proved in
`Ramification.Four.theoremFourEight`. For $m\ge 1$, the family has one cover
for each $0\le r\le m$. The proof takes $q=2$ throughout. It works over
$k_0(a)$ for any algebraically closed field $k_0$ of characteristic two
and specializes to $k_0=\overline{\mathbb F}_2$.

[FourMarks](Ramification/FourMarks.lean) verifies the conditions on
ramified marks $S$ and split marks $T$. [FourTable](Ramification/FourTable.lean)
classifies the branches. [FourCount](Ramification/FourCount.lean) counts
one cusp above each mark in $S$ and two above each mark in $T$.
[FourStable](Ramification/FourStable.lean) identifies the geometric
deltas as $2m-r$ copies of one. The arithmetic genus is $2m$ and the geometric
genus is $r$.

[FourFiber](Ramification/FourFiber.lean) sums the local tensor losses
with residue degrees. Write $U(t)=-\log((1+e^{-2t})/2)$. Every cover contributes
$U(t)$ at infinity, $2U(t)$ at each of the same $m$ finite marks and zero at
all other closed points. The global loss is $(2m+1)U(t)$.

For [Theorem A in the separable case](Ramification/Separable.lean#L134),
the [completed branch loss](Ramification/BranchLoss.lean#L70) uses a normal
closure at each point. [Base change](Ramification/EmbeddingBaseChange.lean#L50)
gives [independence of the splitting field](Ramification/Intrinsic.lean#L98),
including the [tensor formula with the identity](Ramification/Intrinsic.lean#L126).
The [global loss](Ramification/Separable.lean#L92) sums over the support
of the different. Its derivative at zero is the nonnegative difference
between the degree times the Euler characteristic of the target and the
Euler characteristic of the source.

For Lemma 2.8 the [power series parameter](Ramification/Parameter.lean)
gives [free lattices of equal rank](Ramification/Normalization.lean#L118).
The [truncated colengths](Ramification/Normalization.lean#L91) recover the
Smith exponents independently of the uniformizer. The [normalization
loss](Ramification/NormalizationLoss.lean#L118) has initial slope equal to
the colength over the ground field divided by the residue degree.
[Base change and tensor additivity](Ramification/NormalizationBaseChange.lean#L63)
identify this function with the normalization contribution over a splitting ring.

For a finite modification of proper integral curves that is injective on
points, [Curves](../Curves/Curves/CompletedDelta.lean#L93) computes the
Euler characteristic increase as the sum of completed colengths. Suppose
the source is regular and all local q-th powers at closed points come from
the target, with q positive. [ModificationLoss](Ramification/ModificationLoss.lean#L60)
passes this inclusion to completions and applies Lemma 2.8. The weighted
sum of local losses has finite support and its derivative at zero equals
the Euler characteristic increase.

[Proposition 2.11](Ramification/ConstantNormalization.lean#L33) applies this
formula to the normalization of the reduction after a purely inseparable
change of constants. The [identity](Ramification/NormalizationIdentity.lean#L33)
subtracts the Euler characteristic of the nilradical. The [reduced case](Ramification/ConstantNormalization.lean#L44)
uses the normalization of the base change directly.

For a geometrically integral source, the [Frobenius specialization](Ramification/ConstantNormalization.lean#L55)
uses the iterated Frobenius as the field structure map. Given a finite
separable cover and a finite modification of the twist with the same regular
source, [adding their losses](Ramification/FactorLoss.lean#L45) gives the
[numerical formula of Theorem A](Ramification/ConstantNormalization.lean#L72).
The [separable factorization](../Curves/Curves/SeparableFactor.lean) constructs
the intermediate curve and identifies both degrees. The
[twist modification](../Curves/Curves/TwistModification.lean) is constructed
at the exponent determined by the inseparable degree.
[`riemannHurwitz_factorLoss`](Ramification/Factorization.lean#L61) applies
both constructions to the original cover and proves the identity and
nonnegativity of the slope.

The [completed branch comparison](../Curves/Curves/BranchCompletion.lean)
puts both factors over one splitting ring. The
[local tensor loss](Ramification/TensorLoss.lean) is independent of the
finite normal separable splitting field, the identification of the branch
and the uniformizer. It uses the identity for the second factor in degree
one. [CurveTensor](Ramification/CurveTensor.lean) proves finite support
and identifies the weighted sum with the sum of the two contributions.
[`riemannHurwitz_tensorLoss`](Ramification/TensorFormula.lean#L31) gives the
formula and nonnegative slope for this sum on the constructed factorization.

[NormalizationIso](Ramification/NormalizationIso.lean) compares the
dimensions that determine each Smith multiplicity, then transports the
weighted sum along the isomorphism of models.
[ModelComparison](Ramification/ModelComparison.lean#L34) reduces equality
of the two global tensor losses to equality of the separable losses.

[SeparableIso](Ramification/SeparableIso.lean) compares the completed
extensions over the same base and transports their Dedekind losses.
[ModelIndependence](Ramification/ModelIndependence.lean) completes the comparison.
[GlobalLoss](Ramification/GlobalLoss.lean) defines `coverLoss`, proves uniqueness
among all realizations and combines both cases in `theoremA`. The separate
`globalLoss` in Remark 2.2 applies to a map of vector bundles.

## Theorem B

[Analyticity](Ramification/AnalyticLoss.lean) and [odd derivative recovery](Ramification/OddRecovery.lean)
identify the even function H. [Slope limits](Ramification/SlopeLimits.lean)
and [residue rules](Ramification/ResidueRules.lean) give existence of its limit.
[`coverResidue_eq`](Ramification/CoverResidue.lean#L170) compares arbitrary covers.
[SeparableResidue](Ramification/SeparableResidue.lean) computes the separable
contribution and the tensor residue. [CoverGenus](Ramification/CoverGenus.lean)
identifies the genus drop in the first conductor formula. Using
[Tate divisibility](../Curves/Curves/Tate.lean), [TheoremBOne](Ramification/TheoremBOne.lean)
proves the genus congruence and the two-cover comparison in every positive
characteristic. Nonnegativity of the residue in Proposition 4.1 remains separate.

## Recovery and smoothness

[Separable symmetry](Ramification/SeparableSymmetry.lean) removes the separable
factor from every odd derivative of order at least three.
[Delta recovery](Ramification/DeltaRecovery.lean) then recovers the normalization
loss, the multiset and, for a nonempty multiset, the inseparable degree.
[Finite recovery](Ramification/FiniteRecovery.lean) gives a uniform finite
cutoff for fixed degree by stabilizing kernels in a finite-dimensional space.

[StableModel](Ramification/StableModel.lean) applies this to the intrinsic cover
under explicit geometric hypotheses. [GeometricBranches](Ramification/GeometricBranches.lean)
identifies the branch multiset with [geometricDeltas](../Curves/Curves/GeometricDeltas.lean)
when the normalization support has separable residues.
[StabilizedRecovery](Ramification/StabilizedRecovery.lean) reduces B(2) to that
separability. [ConductorTate](Ramification/ConductorTate.lean) proves local
conductor divisibility before stabilization. Combined with the pointwise geometric
bound it proves B(3) for all primes.
[WeightedConductor](Ramification/WeightedConductor.lean) tracks the inseparable
residue degree. [RecoveryOne](Ramification/RecoveryOne.lean) proves B(2) for
inseparable degree equal to the characteristic and geometric genus recovery
for every positive exponent when twice the genus is below $p(p-1)$.
[DefectGrowth](Ramification/DefectGrowth.lean) and [Stabilization](Ramification/Stabilization.lean)
extend the argument to every positive exponent. [TheoremBTwo](Ramification/TheoremBTwo.lean)
proves recovery in B(2) and Corollary 4.5. [FiniteTheoremB](Ramification/FiniteTheoremB.lean)
proves that a uniform finite prefix suffices at fixed degree.

[TheoremBLinear](Ramification/TheoremBLinear.lean) proves the revised
[fixed-degree assertion](../../papers/ramification/main.tex#L266) in
`Ramification.Curve.theoremB_linear`. [ReconstructionMatrix](Ramification/ReconstructionMatrix.lean)
forms the candidate set and proves full column rank for the matrix of
odd derivatives of orders $3$ through $2L+1$, where $L$ is the sum of
the candidate degrees. [ReconstructionSolve](Ramification/ReconstructionSolve.lean)
solves the normal equations over the reals. The resulting multiplicities
recover the geometric delta multiset, including repeated values.

[SmoothCover](Ramification/SmoothCover.lean) proves smoothness implies vanishing
without these hypotheses. [ExactGenus](Ramification/ExactGenus.lean) proves exact
genus drop recovery below the modulus.

[GorensteinColength](Ramification/GorensteinColength.lean) proves Lemma 2.9.
[ConductorQuotient](Ramification/ConductorQuotient.lean) implements the older
self-annihilating ideal proof used in [TwistConductor](Ramification/TwistConductor.lean).
[NaturalResidue](Ramification/NaturalResidue.lean) proves nonnegativity and integrality.
[CoverSymmetry](Ramification/CoverSymmetry.lean) identifies zero residue with
vanishing of the higher odd derivatives and the real functional equation.
[GenusSmoothness](Ramification/GenusSmoothness.lean) proves the smoothness criterion
when twice the genus drop is below $q(p-1)$.

[Theorem 2.10](Ramification/TheoremTwoTen.lean) is proved in
`Ramification.Normalization.Parameter.theoremTwoTen`. The proof applies
conductor duality to the normalization lattice. Exactly $d(qm-c)$ pairs
satisfy $a_i+a_{n-1-i}+1=m$. This formulation also covers $c=0$.
Rescaling the centered rank gives twice its derivative at zero as $qm-c$
and identifies evenness with $q\mid c$. For $0<c\le q$ the exponents are
zeros and ones, so [BinaryRank](Ramification/BinaryRank.lean) gives the full complex
zero set. [NormalizationSymmetry](Ramification/NormalizationSymmetry.lean) supplies
the slope, real functional equation and higher odd derivative criterion.

[Theorem 4.2](Ramification/TheoremFourTwo.lean) is proved in
`Ramification.Curve.theoremFourTwo` for any maximal separable intermediate
curve when $q=p^e>1$. [CenteredPolynomial](Ramification/CenteredPolynomial.lean)
defines $\Xi(z)=e^{qNz/2}P(e^{-qz})$ and computes its derivative by restricting
to the real axis. The identity theorem extends evenness from the real axis
to the complex plane. For the normalization polynomial this gives
$2\Xi'(0)=R_f$. Evenness, zero residue, divisibility of every conductor by
$q$, the real functional equation for the inseparable loss and vanishing of
the higher odd derivatives of the full loss are equivalent.

[Example 6.5](Ramification/ExampleSixFive.lean) is proved in
`Ramification.Constants.exampleSixFive`. For $F=k(a^{1/p})$ with $a\notin k^p$,
[ChangeConstants](Ramification/ChangeConstants.lean) constructs the two finite covers
of degree $p^2$ defined by $k(t^p)$ and $F(t^{p^2})$ inside $F(t)$.
The constant algebra after the second Frobenius base change is
$k[\epsilon]/(\epsilon^p)$ and the reduced twist is $\mathbb P^1_k$.
[PureLinear](Ramification/PureLinear.lean) proves that regularity of the reduced
twist kills the normalization losses. The two losses are $(1-p)t$ and $0$.
Their higher odd derivatives agree, but the first slopes differ modulo
$p^2(p-1)/2$, including when $p=2$.

## Build and check

Run from `lean/Ramification`.

```bash
lake --wfail build Ramification Curves
lake env lean -j1 -DautoImplicit=false -DwarningAsError=true ../../papers/ramification/lean-blueprint/Targets.lean
```

The first command builds both the paper and the Curves library used in the audit. Lake shares dependencies in
`lean/.lake/packages` and writes the paper's build products to `lean/Ramification/.lake/build`.
