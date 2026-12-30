# Finite duality and canonical sheaves

## FD5. Fixed-base dual action

For an $R$-algebra automorphism $\sigma$ of $B$ and an $R$-module $M$,
[FixedDualAction](Surfaces/Eff/FixedDualAction.lean) constructs the unique
action on $\operatorname{Hom}_R(B,M)$ satisfying
$(\sigma^*\varphi)(\sigma b)=\varphi(b)$. It is precomposition with
$\sigma^{-1}$. Lean verifies the identity and composition laws, compatibility
with multiplication by $B$, evaluation at one, and arbitrary scalar extension.
The contraction $B^\vee\otimes_R M\to\operatorname{Hom}_R(B,M)$ is
equivariant when the action fixes $M$.

[PerfectForm](Surfaces/Eff/PerfectForm.lean) constructs the $B$-linear
isomorphism $b\mapsto b\varphi$ for a perfect multiplication pairing.
It is equivariant exactly when $\varphi$ is fixed. For a finite algebra
$A$ over a field $k$, a Frobenius form stays perfect over every $k$-algebra
$R$. A coordinate substitution preserving that form on $R\otimes_k A$
is automatically invertible. Its adjoint is a left inverse, hence surjective,
and every surjective endomorphism of this finite module is injective.

## FD6. Canonical frames on finite torsors

[canonical_character_descent_independent](Surfaces/Eff/TorsorIndependence.lean)
proves the finite-order character statement of Lemma 8.1 for each of the
three group cases. It assumes the finite torsor, exact constants upstairs,
the two top dualizing lines in the same degree and finite canonical order
upstairs. It constructs the comparison and the linearization. One character
works for every Hopf model and bi-invariant integral.
[canonical_order_of_torsor](Surfaces/Eff/TorsorAgreement.lean) states the
order and power formulas without mentioning a choice of action on frames.

### From the trace to an identification of lines

1. [specComparison](Surfaces/Eff/FiniteSpecGenerator.lean) identifies
   the FD3 right adjoint on affine schemes with coextension by uniqueness
   of right adjoints. A Frobenius form gives a generator on $\operatorname{Spec} A$.
2. [generatedIso](Surfaces/Eff/FiniteTwist.lean) uses the projection formula
   for the dual vector bundle to show that a relative generator identifies
   the finite dual of a vector bundle with its pullback.
3. [SplitChart.canonical](Surfaces/Eff/SplitCanonical.lean) applies FD4 to
   two cartesian squares. The projection $T\times H\to T$ is both a base
   change of $H\to\operatorname{Spec} k$ and a base change of $q:Y\to X$.
   Pulling the resulting isomorphism back to the marked section compares
   the lines there. This step uses a finite affine cover with affine
   overlaps on the test base.
4. [canonicalLink](Surfaces/Eff/TorsorCanonical.lean) applies this construction
   at the identity point of $Y$. The resulting identification
   $K_Y\simeq q^*K_X$ transports the quotient linearization.
   [FrameLink](Surfaces/Eff/FrameLink.lean) proves compatibility of the frame
   maps with restriction and scaling on arbitrary test schemes.

### Dependence on coordinates

On an affine test with algebra $R$, let $g$ be the substitution from a
[marked chart](Surfaces/Eff/ChartCoordinates.lean) to torsor coordinates.
For a perfect functional $\varphi$ in the marked chart and the extended
integral $I_R$, [ChartRatio](Surfaces/Eff/ChartRatio.lean) finds the unique
unit $u$ satisfying $\varphi(bu)=I_R(g(b))$ for all $b$. Evaluation at the
marked point gives the scale factor. These units commute with scalar
extension and [glue](Surfaces/Eff/AffineTest.lean) for the chosen integral.
[ChartTransport](Surfaces/Eff/ChartTransport.lean) uses conjugation
invariance to prove transport for arbitrary perfect functionals on affine
tests. This includes tests with nilpotents.

[canonicalPairing](Surfaces/Eff/CanonicalPairing.lean) supplies every field
of `PairingFrames`. In the preferred chart the scale factor is one.
[PairingFrames.toSplitDuality](Surfaces/Eff/PairingFrames.lean) derives
the global chart-change law. Exact constants ensure that changing the
identification of lines cannot change the transported action.
[action_unique](Surfaces/Eff/TorsorAgreement.lean) also identifies it with
any action admitting the split comparison, including the action of the
older `FiniteFrameDuality` interface when supplied.

**Scope.** The construction is specific to the torsor. Agreement with a
separately defined action on hypersurface symbols requires a further
comparison. The general interface for all actions and finite flat maps
is used in the original proof of Example 8.4. FD7 gives a second proof.

## FD4. Canonical trace and base change

For a finite map over a field with locally Noetherian target and the FD3
cover hypotheses, [dual_trace](Surfaces/Eff/FiniteTrace.lean#L93) proves
duality upstairs in the same degree $n$. If $t_X$ represents duality for a
finitely presented $W$, the new trace is
$t_X\circ H^n(\epsilon_W)\circ E^{-1}$, where $E$ is the affine direct image
comparison and $\epsilon_W$ is the counit. The
[projection identity](Surfaces/Eff/FiniteTrace.lean#L61) allows multiplication
by any global function from the base.

Given a second finitely presented representative $R$ upstairs with trace
$t_Y$, [canonical_iso_unique](Surfaces/Eff/FiniteTrace.lean#L104) identifies
$R$ with $f^\flat W$ uniquely for these traces. Composing its pushforward
with the counit gives [canonicalTrace](Surfaces/Eff/FiniteTrace.lean#L120).
It is the [unique map](Surfaces/Eff/FiniteTrace.lean#L129) $t:f_*R\to W$
with $t_Y=t_X\circ H^n(t)\circ E^{-1}$. These results assume the stated
representing properties and do not require flatness.

### Scheme base change

Write $p:Y'\to Y$ and $g:X'\to X$ for a cartesian square with vertical
maps $f'$ and $f$. For affine vertical maps with finitely presented
direct image algebras and FD3 covers on both sides,
[baseChangeIso](Surfaces/Eff/FiniteBaseChange.lean#L174) constructs
$p^* f^\flat W\simeq (f')^\flat g^*W$ for quasi-coherent $W$ when $g$
is flat or $f_*\mathcal O_Y$ is locally free. The
[counit square](Surfaces/Eff/FiniteBaseChange.lean#L180) characterizes this
isomorphism. The proof compares the multiplication pairings on pure
tensors in [FinitePairing](Surfaces/Eff/FinitePairing.lean) and uses
base change of internal Hom. The [audit](FiniteDualityAudit.lean#L224)
specializes both cases to finite maps over locally Noetherian targets.

For automorphisms $p,g$ with $fp=gf$, a chosen isomorphism $g^*W\simeq W$
induces [unique transport](Surfaces/Eff/FiniteTransport.lean#L67)
$p^* f^\flat W\simeq f^\flat W$ compatible with the counit.
[transport_trace](Surfaces/Eff/FiniteTransport.lean#L100) proves trace
invariance when the chosen base isomorphism preserves the base trace.
It computes the action through $H^n(X,f_*R)$ and $E$. Identifying that
action with an independently defined cohomology pullback along $p$ and
comparing the result to the split torsor action are separate questions.

## FD3. Global adjunction

[upperFlat](Surfaces/Eff/FiniteDualityAdjunction.lean#L61) constructs
$f^\flat$ on quasi-coherent sheaves. Its
[adjunction](Surfaces/Eff/FiniteDualityAdjunction.lean#L65) gives a natural bijection

$$
\operatorname{Hom}_Y(N,f^\flat W) \simeq \operatorname{Hom}_X(f_*N,W).
$$

The construction works for an affine morphism $f:Y\to X$ with $Y$ quasi-separated
and a finite affine cover of $X$ with affine pairwise intersections.
[affineCover](Surfaces/Eff/FiniteDuality.lean#L76) supplies the cover for a
quasi-compact separated target. The [finite map test](FiniteDualityAudit.lean#L170)
derives quasi-separatedness of $Y$ and checks the bijection on finitely presented
sources. This covers the proper targets over a field in the surface application.
The note also allows nonseparated Noetherian targets without the cover hypothesis.

On $U=\operatorname{Spec} A$ with inverse image $\operatorname{Spec} B$,
[pieceEquiv](Surfaces/Eff/FiniteDualityChart.lean#L119) represents local maps
$f_*N|_U\to W|_U$ by the direct image on $Y$ of the sheaf associated to
$\operatorname{Hom}_A(B,W(U))$. The
[transition maps](Surfaces/Eff/FiniteDuality.lean#L55) transpose the restrictions
of these local counits. The [kernel](Surfaces/Eff/FiniteDuality.lean#L105) of the
difference of the two overlap maps represents compatible families. Finiteness of
the products ensures quasi-coherence. Gluing morphisms downstairs gives the
[global bijection](Surfaces/Eff/FiniteDuality.lean#L176).
[counit_apply](Surfaces/Eff/FiniteDualityAdjunction.lean#L76) proves that on each
chart the counit evaluates the projected functional at one.

### Restriction and coherence

For a finite map over a locally Noetherian target with the cover above,
[pushforwardIso](Surfaces/Eff/FiniteCoherence.lean#L59) identifies the underlying
module on the base for every quasi-coherent $W$.

$$
f_* f^\flat W \simeq \mathcal{H}om_X(f_*\mathcal O_Y,W).
$$

The [affine projection formula](Surfaces/Eff/FiniteProjection.lean#L65)
identifies $f_*\mathcal O_Y\otimes Q$ with $f_*f^*Q$ for quasi-coherent $Q$.
The pullback and finite duality adjunctions then give the
[internal Hom comparison](Surfaces/Eff/FiniteProjection.lean#L139).
The [trace square](Surfaces/Eff/FiniteRestriction.lean#L71) identifies the
map induced by a chart projection with the internal Hom map induced by
$W\to j_*j^*W$, where $j$ includes the chart into $X$. This is an
isomorphism on the chart. Affine pushforward detects the resulting
isomorphism upstairs.

Consequently [chartEquiv](Surfaces/Eff/FiniteRestriction.lean#L130)
identifies the restriction of the kernel to $f^{-1}U$ with the associated
sheaf of $\operatorname{Hom}_A(B,W(U))$. If $W$ is finitely presented,
this Hom module is [finitely presented over $B$](Surfaces/Eff/FiniteCoherence.lean#L30)
without assuming flatness. Descent along the cover proves
[dual_fp](Surfaces/Eff/FiniteCoherence.lean#L68).
The [coherent trace test](FiniteDualityAudit.lean#L192) applies §3 to this
object and its counit in any degree. FD4 supplies the comparison with a separately chosen trace.

## FD2. Base change for coextension

For commutative $A$-algebras $B,S$ and an $A$-module $M$,
[Coextension.compare](Surfaces/Eff/Coextension.lean#L33) sends
$s\otimes\varphi$ to the functional $t\otimes b\mapsto st\otimes\varphi(b)$.
[compare_smul](Surfaces/Eff/Coextension.lean#L70) proves linearity over
$S\otimes_A B$. On the source, $B$ acts by precomposition with multiplication.
On the target, $S\otimes_A B$ acts by the same rule over $S$.

| Equivalence | Hypotheses |
| --- | --- |
| [projective](Surfaces/Eff/Coextension.lean#L113) | $B$ is finite projective over $A$. Any $S$ works. |
| [flat](Surfaces/Eff/Coextension.lean#L117) | $B$ is finitely presented as an $A$-module and $S$ is flat over $A$. |
| [localization](Surfaces/Eff/Coextension.lean#L121) | $B$ is finitely presented as an $A$-module and $S$ localizes $A$ at any submonoid. |

All three have the same forward map. [CoextensionLaws](Surfaces/Eff/CoextensionLaws.lean)
proves naturality in $M$, compatibility with evaluation at one, and
identity and iterated base change on arbitrary tensors. The tower law
uses the canonical identifications
$T\otimes_S(S\otimes_A M)\simeq T\otimes_A M$ for the functional,
its argument and its value. These laws hold before imposing the
hypotheses for invertibility. [moduleCatEquiv](Surfaces/Eff/CoextensionLaws.lean#L93)
identifies the concrete module with Mathlib's categorical coextension
and respects its counit and morphisms.

The [import tests](FiniteDualityAudit.lean#L120) show how to enable the
local scalar actions and specialize the equivalences to principal opens.
Local instances avoid changing how Lean interprets scalars on other Hom
modules. FD3 proves restriction using the internal Hom comparison.
FD4 uses the multiplication pairing for scheme base change. A direct
comparison of its chart maps with FD2’s tensor formula remains open.

## FD1. Inventory

This audit follows `~/math/eff/finite-duality-note.tex` (source fingerprint
`5547d9a6a5ae6f97b0e838307902fdce246c10c94671c7e1df8a7ccfdbc0f48e`).
It uses [Lean](lean-toolchain) and the [locked revisions](lake-manifest.json)
of Mathlib and TauCeti. The [standalone audit](FiniteDualityAudit.lean)
checks the declarations and includes the following FD1 tests. The assumptions of the surface theorems have not changed.

## What Lean checked

| Note | Verified result | Scope |
| --- | --- | --- |
| §1, Proposition 1.1 | [Counit at one](FiniteDualityAudit.lean#L29) | The counit of Mathlib's restriction–coextension adjunction evaluates at 1 by definition. No finiteness hypothesis is needed. |
| §2, base change | [base_change_test](FiniteDualityAudit.lean#L76) | Under the Hom base change isomorphism, $s\otimes\varphi$ evaluated at $1\otimes 1$ gives $s\otimes\varphi(1)$. |
| §2, Proposition 2.1 | [affine_test](FiniteDualityAudit.lean#L88) | An actual equivalence of Hom sets for associated sheaves on affine schemes. It uses full faithfulness of tilde and the pushforward comparison. FD3 proves naturality and glues the counits. |
| §3, Proposition 3.1 | [finite_trace_test](FiniteDualityAudit.lean#L104) | In every degree, a finitely presented candidate upstairs with a counit satisfying adjunction on finitely presented modules inherits duality under a finite map over a field with locally Noetherian target. |

The last test generalizes the argument in
[DualizingAt.adjunction](Surfaces/Eff/DualizingAt.lean) for the coherent
objects used here. Its proof uses vanishing of higher direct images for
quasi-coherent sheaves under affine morphisms. It drops the homeomorphism
hypothesis, adds finite presentation of the candidate upstairs and only
tests the adjunction on finitely presented sources. FD3 supplies a finitely presented
candidate and counit for coherent $W$ under its cover hypotheses. Then
[trace_iso_unique](Surfaces/Eff/CanonicalUnique.lean) gives uniqueness
of the isomorphism preserving the chosen traces. A bare isomorphism of
line bundles does not specify how an action transports a trace.

## Reusable declarations and remaining work

### §§1–2. Modules, base change and sheaves

* Mathlib's `ModuleCat.restrictCoextendScalarsAdj` uses
  `ModuleCat.coextendScalars`. The two Hom maps implement
  $g\mapsto(n\mapsto(b\mapsto g(bn)))$ and evaluation at one.
  `ModuleCat.CoextendScalars.smul_apply` uses right multiplication in
  the argument, which agrees with the note over commutative rings.
  For towers, `ModuleCat.restrictScalarsComp'` and
  `CategoryTheory.Adjunction.rightAdjointUniq` provide the ingredients
  for composition. The explicit composite counit remains to be checked.
* Mathlib's `Module.FinitePresentation.isBaseChange_map` handles a
  finitely presented source and flat scalar extension.
  `Module.FinitePresentation.isLocalizedModule_mapExtendScalars` handles
  localization. TauCeti's `LinearMap.isBaseChange_baseChangeHom` handles
  a finite projective source and arbitrary scalar extension.
  `IsBaseChange.linearMapLeftRight_of_projective` also accepts chosen
  base change maps. Use the projective case on finite locally free charts.
* TauCeti's `tildeRestrictScalarsIsoPushforward` and `tildeIhomIso` give
  the affine comparisons. The latter requires a finitely presented source.
  `isQuasicoherent_ihom_of_isFinitePresentation` handles internal Hom.
  `TauCeti.ModulesGlueData.restrictGluedIso` needs a suitable diagram of
  opens and compatible local data. `Scheme.Modules.isIso_pushforwardBaseChange_app`
  concerns ordinary pushforward along a quasi-compact quasi-separated map
  with flat base change. It does not by itself identify the coextended modules.
* I found no general construction in the checked libraries assembling these
  maps into $f^\flat$ with its counit and both base change laws. The existing
  [relative_adjunction](Surfaces/Red/Canonical/Adjunction.lean#L143) uses
  a divisor model with normality and height-one hypotheses. The
  [finite_trace](Surfaces/Red/Canonical/FiniteMap.lean) result computes
  the downstairs pairing in degree two.

### §§4–6. Generators and equivariance

[MonogenicDual](Surfaces/Eff/MonogenicDual.lean) proves perfection of the
highest-coefficient pairing for a binomial over an arbitrary commutative
ring. [TwistDuality](Surfaces/Eff/TwistDuality.lean) handles a special
graded cover. These results do not supply the general line-valued
pairing theorem of §4 or the general twisted additive cover formula of §6.

For **Lemma 8.1**, the group acts over a fixed base. The project already
constructs [bi-invariant functionals](Surfaces/Eff/Integral.lean) in the
three cases of the note, proves [conjugation invariance](Surfaces/Eff/PreservesDual.lean)
and proves [character descent](Surfaces/Eff/TorsorIndependence.lean)
using the torsor comparison of FD6. The universal group point detects
infinitesimal actions. The elliptic translation argument also uses the
action of the full elliptic curve.

For **Example 8.4**, the projection to $x$ can have a moving base.
Section 5 fixes the base and therefore needs an extension for this use.
Under $x\mapsto ax$, $y\mapsto by$ with $b^r=1$, the relative functional
$L$ satisfies $L(\sigma z)=b^{-1}L(z)$. Pullback on the dual uses
$\sigma^{-1}$ and contributes $b$. Pullback of $dx$ contributes $a$.
[MonogenicComparison](Surfaces/Eff/MonogenicComparison.lean) derives
the determinant law from functorial transport of perfect forms.
[SplitDuality.change](Surfaces/Eff/SplitDuality.lean#L40) applies to
changes preserving the chosen form. For the top coefficient this would
force $b=1$. FD7 handles the moving base for the binary scaling actions.

Section 7 gives the derived interpretation. The proper schemes in the
character argument admit the top-degree approach in §3. This audit
does not establish the wider nonproper formulas discussed in §§6–7.

## FD7. Moving base on the binary models

[ScalingGap](Surfaces/Eff/ScalingGap.lean) proves that the Mayer–Vietoris
boundary of $y^{r-1}/x$ spans $H^1(\mathcal O)$ and is nonzero.
For a scaling $(a,b)$ the substitution on both charts multiplies the
representative by $a^{-1}b^{r-1}$. After extension to any coefficient
algebra, [Scaling.trace_iff](Surfaces/Eff/GapAction.lean) proves that
preserving the pairing with this boundary determines the inverse
multiplier uniquely. This works over rings with nilpotents. Since
$b^r=1$, the inverse is $ab$. The action on a globally framed line is
constructed by [dualAction](Surfaces/Eff/DualFrameAction.lean) using
this inverse. The binary model uses its trivial dualizing line.

[FiberLiftTest](Surfaces/Eff/FiberLiftTest.lean) tests a chart lift on
the free coordinate and the marked fiber. On affine tests this forces
$p(X)=aX$ and $\sigma(y)=by$. [FiberDifferential](Surfaces/Eff/FiberDifferential.lean)
computes the pullback of $dx$ using Kähler differentials. It writes
each perfect form as the last coefficient multiplied by a unique unit
of the fiber algebra, then evaluates the unit at the marked section.
If $\psi(\sigma z)=p'(x)\varphi(z)$, the resulting units differ by $ab$.

[Scaling.comparison](Surfaces/Eff/GapAction.lean) verifies the scalar
and change laws of the fiber comparison for this action.
[Scaling.symbol and Model.comparison_cover](Surfaces/Eff/DiagonalTrace.lean)
give equivariance of the hypersurface symbol and the comparison over
the geometric center times the full group scheme. The original
`FiberComparison` quantifies over every action of a supplied
`FiniteFrameDuality`. Its restriction to one action is `ActionComparison`.

[example_8_4_of_products](Surfaces/Eff/DiagonalExample.lean#L169) uses
FD6 on the elliptic isogeny and the surface quotient. The trivial
canonical class downstairs on the elliptic curve forces the translation
character to be trivial. The binary character is tautological. The proof
uses the product law to multiply these characters and obtains the four
orders without assuming fixed adjunction or a general finite duality package.

## FD8. Exterior products and top cohomology

**Status.** The FD8 comparison for Example 8.4 uses
`ProductDuality`, proved in [PD7](#pd7-ample-lines-on-proper-integral-curves).
Lean supplies the unit splitting, the nonzero class
and the character calculation for all four rows. PD8 constructs the
canonical lines on the quotients.

[ExteriorFrames](Surfaces/Eff/ExteriorFrames.lean) pulls frames through
the two projections and tensors them. The construction commutes with
restriction to another test scheme and multiplies the two scalars.
[ExteriorAction](Surfaces/Eff/ExteriorAction.lean) constructs the action
for globally framed factors with specified eigencharacters. Under exact
constants on the product, `tensorFrames_iff_action` identifies the
product law with equality of the two actions on every local frame.

The calculation uses the universal action and projection from
$H\times Y$ to $Y$, where $Y=E\times D$ and $q:Y\to Z$ is the torsor.
Take a frame of $q^*L$ for the dualizing line $L$ on $Z$. If the action
has weight $v$ on structure sheaf cohomology, an invariant class of
$H^2(Y,q^*L)$ forces the frame character to be $v^{-1}$ provided the
class detects scalars. [CohomologyWeight](Surfaces/Eff/CohomologyWeight.lean)
proves this by comparing both pullbacks in the chosen frame.
[ClassFaithful](Surfaces/Eff/ClassFaithful.lean) proves detection for
every nonzero class by flat base change along the full group scheme.

[SplitTopClass](Surfaces/Eff/SplitTopClass.lean) proves nonvanishing of
top cohomology downstairs by duality. A splitting of the adjunction
unit gives injectivity of pullback in degree two by the affine edge map.
[AffineEffacement](Surfaces/Eff/AffineEffacement.lean) embeds any
quasi-coherent module on a compact separated scheme in an acyclic one
using a finite affine cover. [FlatComposition](Surfaces/Eff/FlatComposition.lean)
then proves composition of flat pullbacks in every degree. Applied to
the torsor square this makes the pulled-back class invariant.

[BoundaryProducts](Surfaces/Eff/BoundaryProducts.lean) applies the FD7
calculation to the two pullbacks of a top class. The required boundary
description gives weight $v=s^{-1}$ for the universal group element
$s$. [Model.productComparison_of_top](Surfaces/Eff/DiagonalCohomology.lean)
combines the two calculations and proves the FD7 product law for every
Hopf model, integral and pair of factor frames. The resulting
`example_8_4_of_cohomology` covers all four rows.

[MuExpansion](Surfaces/Eff/MuExpansion.lean) expands sections over
$\mu_n\times T$ in the character basis. [MuAverage](Surfaces/Eff/MuAverage.lean)
takes the degree-zero coefficient and proves compatibility with base change.
[MuOrbit](Surfaces/Eff/MuOrbit.lean) proves that averaging a section along
an orbit is independent of its starting point.
[MuDescent](Surfaces/Eff/MuDescent.lean) descends the average, and
[MuSplitting](Surfaces/Eff/MuSplitting.lean) assembles the section maps
into a retraction of the adjunction unit for every quasi-coherent module
on the quotient when the total space is Noetherian. The argument works
for every positive $n$, including when the characteristic divides $n$.

[BoundaryWitness](Surfaces/Eff/BoundaryWitness.lean) uses the duality
pairing and exact constants to prove that any nonzero class spans
$H^2(Y,q^*\mathcal O_Z)$. Both test maps pull back constants equally.
Consequently a single boundary pair gives all of `BoundaryProducts`.
[BoundaryMap](Surfaces/Eff/BoundaryMap.lean) recovers a common linear map
from the inverse-weight equation by choosing a functional taking the
binary gap class to one.

### Constructing the nonzero product class

Write $v:E\to F$ for the elliptic torsor. Choose [two affine opens](Surfaces/Eff/EllipticCover.lean)
$A,B$ covering $F$ and let $C_0,C_1$ be the binary charts on $D$.
On $(A\cap B)\times(C_0\cap C_1)$ take the product of a section $f$ on
$A\cap B$ and the binary gap function. [DoubleCover](Surfaces/Eff/DoubleCover.lean)
applies the connecting map for the binary charts first, then the one
for $A,B$. [DoubleFunction](Surfaces/Eff/DoubleFunction.lean) proves
naturality for the resulting class with pulled-back coefficients.

[ProductSpan](Surfaces/Eff/ProductSpan.lean) proves that varying $f$
gives every class in $H^2(F\times D,\mathcal O)$. The outer connecting
map is surjective because the two strips have vanishing second
cohomology. For the inner map, [LocalBoundary](Surfaces/Eff/LocalBoundary.lean)
allows an injective comparison with cohomology of the open subscheme.
[AffineSpan](Surfaces/Eff/AffineSpan.lean) applies flat base change to
[the binary generator](Surfaces/Eff/GapSpan.lean).
[ReadProduct](Surfaces/Eff/ReadProduct.lean) identifies its multiples
with the [inner connecting classes](Surfaces/Eff/InnerSpan.lean).

Duality supplies a nonzero class on $F\times D$. Its pullback along
$v\times\mathrm{id}_D$ [remains nonzero](Surfaces/Eff/NonzeroProduct.lean)
by the splitting above. The first factor of the cocycle is invariant
under translation. The [gap function](Surfaces/Eff/GapFunction.lean)
has weight $s^{-1}$ on [every open in the overlap](Surfaces/Eff/GapLocal.lean).
[ProductGrid](Surfaces/Eff/ProductGrid.lean) transports this calculation
through both connecting maps. Thus the weight holds over the entire
group scheme, including its infinitesimal points.

## PD1. Product duality from Künneth comparisons

[ProductTrace.of_kunneth](Surfaces/Eff/ProductKunneth.lean) proves the
product formula for proper integral curves with ample lines and specified
dualizing lines $K,L$, conditional on two compatible comparisons. For all
line bundles $P,Q$ on the factors the comparisons identify

- $H^1(P) \otimes H^1(Q)$ with $H^2(P \boxtimes Q)$,
- $H^0(P^\vee K) \otimes H^0(Q^\vee L)$ with
  $H^0((P \boxtimes Q)^\vee (K \boxtimes L))$.

The square in `Kunneth.natural` requires multiplication by a pair of
sections to commute with the top comparison. Lean transports the
[tensor product of the curve traces](Surfaces/Eff/TraceTensor.lean)
along the first comparison at $K,L$. The square identifies the
[resulting pairing](Surfaces/Eff/ExteriorPairing.lean) on each exterior
line with the tensor product of two perfect pairings.

[ExteriorTest](Surfaces/Eff/ExteriorTest.lean) extends this single trace to
all finitely presented modules by testing powers of an ample exterior
line. [ProductVanishing](Surfaces/Eff/ProductVanishing.lean) proves the
required degree-three vanishing by Mayer–Vietoris using two affine opens
on each curve. [ProductDimension](Surfaces/Eff/ProductDimension.lean)
computes the dimension without assuming the product is integral.

## PD2. Degree-zero Künneth

[exteriorSections](Surfaces/Eff/SectionKunneth.lean) constructs the linear
equivalence $H^0(P) \otimes_k H^0(Q) \simeq H^0(P \boxtimes Q)$. Only the
second factor needs properness and finite-dimensional $H^0(Q)$.
Flat base change identifies the pushforward of the pullback of $Q$ to
the first factor with the pullback of the direct image of $Q$ on the
point. The projection formula then tensors that sheaf with $P$.
[SectionSum](Surfaces/Eff/SectionSum.lean) uses a single basis of $H^0(Q)$
both for this free sheaf and for the coordinates of the tensor product.

For the Hom lines, equality of line bundle classes gives an isomorphism
between the exterior product of the two Hom lines and the Hom line on
the product. [degreeZero](Surfaces/Eff/TopKunneth.lean) accepts the
isomorphism explicitly. This allows the compatibility proof to choose
the identification appropriate for multiplication.

## PD3. Products of pulled-back sections

[pureComparison_tmul](Surfaces/Eff/PureComparison.lean) proves that the
degree-zero equivalence `pureComparison` sends $s \otimes t$ to
$p_1^*s \otimes p_2^*t$ under the defining isomorphism of the exterior
line. Both factors are proper, with finite-dimensional spaces of sections.

The proof constructs the [bilinear map](Surfaces/Eff/PureSections.lean)
directly. Expand a tensor as $\sum_i b_i \otimes t_i$ using a basis of
sections on the first factor. On an affine chart of the second factor,
write each $t_i$ in a local frame. [Flat base change](Surfaces/Eff/PureBase.lean)
makes the pulled-back $b_i$ independent over the chart's coordinate ring.
[Cancellation of the frame](Surfaces/Eff/PureRelations.lean) then forces
every coefficient to vanish if the image vanishes. This gives injectivity.
The equivalence constructed in PD2 gives equality of the two finite
dimensions, hence surjectivity. Equality of the two implementations of
the equivalence has not been proved.

## PD4. The double boundary map

[doubleMap](Surfaces/Eff/MVExterior.lean) constructs the $k$-linear map
$H^1(P) \otimes_k H^1(Q) \to H^2(P \boxtimes Q)$ for a chosen pair of
two-affine covers. The covers exist for proper integral curves with ample
lines and dimension one by [affine_pair](Surfaces/Eff/MVCriterion.lean).

For covers $U_0,U_1$ and $V_0,V_1$, represent the two input classes by
sections $s,t$ on the respective overlaps. Pull them to the common
rectangle and tensor them. The formula `doubleMap_first` applies the
connecting map for the $V$ cover on the strip above $U_0 \cap U_1$, then
the connecting map for the $U$ cover on the product. This fixes the order
of the two boundaries.

[Exactness](Surfaces/Eff/MVClasses.lean) describes the kernel of each
representative map by differences of restrictions. A difference in the
second input dies at the inner boundary. For the first input,
[restriction of the inner boundary](Surfaces/Eff/MVRestriction.lean)
gives a difference of restrictions of degree-one classes. The outer
boundary kills that difference. Thus the [pairing](Surfaces/Eff/MVPairing.lean)
[descends to classes](Surfaces/Eff/MVProduct.lean) and is
[linear over the base field](Surfaces/Eff/MVLinear.lean).

## PD5. Evaluation on a rectangle

[boxCompatible](Surfaces/Eff/BoxCompatible.lean) proves the local multiplication
identity for arbitrary pairs of covers. For lines $P,Q$ and targets $K,L$,
write $H=P^\vee K$ and $J=Q^\vee L$. The proof constructs the identification
of $H\boxtimes J$ with the Hom line on the product by specifying evaluation.
[Interchanging the middle factors](Surfaces/Eff/BoxExchange.lean) puts the
two arguments next to their Hom factors. The [two pulled-back evaluations](Surfaces/Eff/BoxPullback.lean)
then give a map to $K\boxtimes L$. [Tensor cancellation](Surfaces/Eff/BoxEvaluation.lean)
along $P\boxtimes Q$ gives the desired identification. The formula on
[local sections](Surfaces/Eff/BoxLocal.lean) applies after restriction to
any open contained in the inverse images of the two argument domains.

[doubleMap_natural](Surfaces/Eff/MVExterior.lean) transfers the identity
to cohomology. Thus [pureTop_of_bijective](Surfaces/Eff/BoxCompatible.lean)
derives the whole comparison from bijectivity of the fixed double boundary
map on each pair of test lines.

## PD6. Bijectivity of the double boundary

[doubleBijective](Surfaces/Eff/DoubleBijective.lean) proves that the PD4 map
is bijective for every pair of two-affine covers of proper schemes over a
field and every pair of test lines. The proof uses the following description
of the inverse.

1. On the common [affine rectangle](Surfaces/Eff/RectSections.lean), write
   a section as a sum of products of overlap sections. [read_tile](Surfaces/Eff/RectLift.lean)
   sends a product to the tensor of the two first boundary classes.
2. This map kills [restrictions from all four sides](Surfaces/Eff/RectSides.lean).
   By [exactness in the two rows](Surfaces/Eff/DoubleKernel.lean) it kills
   the kernel of the composite boundary. Vanishing in degree two on the
   strips gives surjectivity of that boundary.
3. The [composite on a product](Surfaces/Eff/DoubleReduction.lean) recovers
   its double boundary. Products generate the rectangle sections, and the
   first boundaries surject onto both first cohomology groups. Thus the
   descended map inverts the linear product. Changing coefficients by the
   exterior line isomorphism gives the result for the original PD4 map.

Together with PD5 this proves `ProductTrace.of_ample` for integral curves
with ample lines and the given top dualizing lines. The [applications](Surfaces/Eff/DoubleExamples.lean)
supply the ample lines directly. The Picard examples for primes two and
three have no remaining comparison hypothesis. The PD6 proof of Example 8.4 needs only
`CanonicalExists` over each of the four ground fields.

## PD7. Ample lines on proper integral curves

[CurveAmple.ample](Surfaces/Eff/CurvePencil.lean) proves existence of
an ample line on every proper integral curve over a field. The argument
allows singular curves and arbitrary residue fields.

1. Choose a closed point and an affine chart containing it. A nonzero
   function vanishing at the point cuts out a finite set of closed points.
   This set is closed in the whole curve, so the local principal ideal
   extends by the unit ideal to an [effective Cartier divisor](Surfaces/Eff/CurveDivisor.lean)
   $D$ with nonempty support.
2. [Choose a nonnegative multiple](Surfaces/Eff/CurveMultiple.lean) $nD$
   minimizing the dimension of $H^1(𝒪(nD))$. The restriction sequence
   gives a surjection from this group onto $H^1(𝒪((n+1)D))$, since $D$
   is finite. Minimality makes the surjection an isomorphism. A generator
   of the restricted line on $D$ therefore lifts to a global section.
3. The lifted section and the section cutting out $(n+1)D$ have no common
   zero. They give a nonconstant map to a projective line. This map is
   finite, so the pullback of an ample line is ample.

[productDuality](Surfaces/Eff/CurveAmple.lean) combines the result with
PD6. Given dualizing lines on the proper integral curves, their exterior
product is dualizing on the product. This proves the full
[`ProductDuality` statement](Surfaces/Eff/ProductDuality.lean) over every
field.

## PD8. Canonical lines on the diagonal quotients

[example_8_4_unconditional](Surfaces/Eff/DiagonalCanonical.lean) proves
all four rows with no external hypotheses. The proof constructs a canonical
line on each quotient. The general [CanonicalExists](Surfaces/Eff/NormalInputs.lean)
statement for arbitrary regular surfaces remains open in this project.

Let $q:Y→X$ be the diagonal torsor and $A=q_*𝒪_Y$. PD7 supplies a
dualizing trace on the trivial line upstairs. The weight-zero projection
splits the unit $𝒪_X→A$ even in characteristics dividing the group order.

1. By the [projection formula](Surfaces/Eff/SplitUnit.lean) the splitting
   gives a natural retraction of $M→q_*q^*M$ for quasi-coherent $M$.
   [Adjunction and the upstairs trace](Surfaces/Eff/SplitLift.lean)
   identify maps $M→A$ with linear functionals on $H^2(X,q_*q^*M)$
   for finitely presented $M$.
2. Pulling functionals back along the retraction gives a natural choice
   of representatives for the dual of $H^2(X,M)$. The resulting
   [idempotent on $A$](Surfaces/Eff/SplitBundle.lean) has a finite locally
   free fixed part $W$. Its [restricted trace](Surfaces/Eff/SplitTrace.lean)
   represents the dual of top cohomology.
3. By [finite duality and uniqueness](Surfaces/Eff/QuotientTrace.lean),
   the finite dual of $W$ is $𝒪_Y$. Pushing forward gives an isomorphism
   between $A$ and the internal Hom from $A$ to $W$. The rank of $A$
   is positive. [Local rank cancellation](Surfaces/Eff/SplitRank.lean)
   gives rank one for $W$ everywhere.

The [μₙ quotient theorem](Surfaces/Eff/QuotientLine.lean) supplies the line
needed for the character calculation. The canonical orders are $4,3$ in
characteristic two and $2,3$ in characteristic three. The [lower bound
of 60](OrderFive/Optimal.lean) is unconditional by PD9c.

## PD9 order-five quotient

**PD9a.** [LocalDuality](OrderFive/LocalDuality.lean) proves that
`YDuality` is equivalent to the existence of a `TopDuality` structure
in degree two for the specific normalized determinant `yOmega` over
$\ell$. The equivalence transports the trace and all its pairings
along the natural cohomology isomorphism. Finite presentation is
included. [OrderFive](OrderFive.lean) and the [two lower bounds](OrderFive/Optimal.lean)
use this statement, proved below for this specific quotient.

**PD9b.** The map $\rho:S\to Y$ is finite and a homeomorphism on
underlying spaces. Both surfaces have regular local rings, so the
[flatness lemma](Surfaces/Eff/TwistedCover.lean) applies. For the
splitting we use the [Euler derivation](OrderFive/EulerProjection.lean)
$D$ on $L=K(S)$ with $D^5=D$. Then $P=1-D^4$ lands in $M=\ker D$,
is $M$-linear and fixes $1$. Each of the four chart rings is stable
under $D$. For a fraction $r/b$ at a point of a chart we have

$$
P(r/b)=P(rb^4)/b^5.
$$

The numerator belongs to the invariant chart ring. The denominator
is invariant and avoids the contracted prime. Thus the projection
preserves regularity at every stalk. [RationalSplit](OrderFive/RationalSplit.lean)
extends it to an $\mathcal O_Y$-linear retraction on all opens by
uniqueness of sections with prescribed generic germ.

[Descent](OrderFive/Descent.lean) applies PD8 to this retraction without
a torsor hypothesis. [PD9b.3](OrderFive/Upper.lean) supplies the upstairs
trace and proves `canonical_line`, the existence of a canonical line on $Y$.
PD9c identifies this line with
`yOmega`, the explicit line whose fifth power was computed.

### Testing duality on the covering surface

[CoverDuality](OrderFive/CoverDuality.lean) identifies `SDuality` with the original
degree-two `TopDuality` for the structure sheaf. It also gives an equivalent
[rank test](OrderFive/SurfaceRanks.lean). Choose a line $L$ whose global
sections have affine nonvanishing loci covering $S$. The two tests are

1. $H^2(S,\mathcal O_S)\ne 0$.
2. For arbitrarily large integers $i$, $h^2(S,L^{-i})\le h^0(S,L^i)$.

Indeed any nonzero linear functional on $H^2(S,\mathcal O_S)$ gives an
injection from $H^0(S,L^i)$ to the dual of $H^2(S,L^{-i})$. Multiplication
by a nonzero section is surjective on top cohomology because its cokernel
is supported on a divisor. Thus the upper bound forces a perfect pairing.
[TracePowers](Surfaces/Eff/TracePowers.lean) extends these pairings to all
coherent modules. Global generation holds for all sufficiently large twists,
so every presentation can use an exponent from the specified cofinal set.

For any three affine opens covering $S$, [Triple](OrderFive/Triple.lean)
identifies $H^2$ by two Mayer–Vietoris boundaries. Sections on the triple
intersection surject onto it. The kernel consists precisely of sums of
restrictions from the three pairwise intersections.
[SectionTest](OrderFive/SectionTest.lean) consequently asks for one section
of the trivial line outside this kernel and, for the selected twists, at
most $h^0(S,L^i)$ generators modulo these restrictions. The existence of
a three-open affine cover is proved. The first test now follows from
`noncoboundary` for every such cover. The generation bound follows from
`sDuality_iff_sections` and `sDuality`.

### Nonvanishing on the four original charts

[TopNonzero](OrderFive/TopNonzero.lean) proves $H^2(S,\mathcal O_S)\ne0$
unconditionally. Write $D$ for the first derivation, with
$D(c_1)=1$, $D(c_2)=t$, $D(t)=w$, $D(w)=0$ and $D^5=0$.
The representative on the common torus is
$$
x=D^4(c_1^4c_2^4t^{-1}w^{-1}).
$$
It is invariant. [Laurent](OrderFive/Laurent.lean) constructs the
coefficient functional $R$ extracting $c_1^4c_2^4t^{-1}w^{-1}$ over
$\ell$. The two coefficient derivatives miss the top term in the
$p$-basis. The term $w\partial_t$ cannot contribute to $t^{-1}$.
Thus $R(Df)=0$ on Laurent polynomials.

[Residue](OrderFive/Residue.lean) proves that $F(z)=R(c_1^4z)$
satisfies $F(x)=24\ne0$ by four applications of the product rule.
For invariant $z$ one may also use $F(z)=R((t/w)^4z)$, since
$c_1^4-(t/w)^4$ is a derivative of a Laurent polynomial.
[Edges](OrderFive/Edges.lean) uses the first formula on the rays
$(1,0),(0,1)$ and the second on $(-1,-2),(-2,-5)$ to show that
$F$ vanishes on each of the four adjacent overlaps.

[AtlasCover](OrderFive/AtlasCover.lean) identifies both opposite
intersections with the torus. [Grid](OrderFive/Grid.lean) groups
the four charts into rows and columns. [Read](OrderFive/Read.lean)
identifies restriction of sections with the chart ring inclusions.
Exactness of the two Mayer–Vietoris sequences then shows that the
class represented by $x$ is nonzero.

### PD9b.3. The upper bound for all line bundles

[Boundary](OrderFive/Boundary.lean) proves that the double boundary
$\partial:\Gamma(T,M)\to H^2(S,M)$ on the common torus is surjective
for every quasi-coherent $M$ and kills restrictions from all four sides.
For a functional $f$ on $H^2(S,M)$ and a section $m$ on $T$, consider
$$
F_m(x)=f(\partial(D^4(x)m))
$$
on the upstairs Laurent ring. The fourth derivative is invariant since
$D^5=0$. On each ray, [Rays](OrderFive/Rays.lean) bounds the weight loss
per derivative by $0,0,1,3$, respectively, for terms above the required
threshold. Thus $F_m$ vanishes on all terms of sufficiently high weight
when $m$ extends to that side. [TorusFunctional](OrderFive/TorusFunctional.lean)
extends this bound to arbitrary $m$ by affine base change.

[Representation](OrderFive/Representation.lean) uses three of these bounds
to confine the support to a finite rectangle. Nondegeneracy of the top
coefficient pairing over $\ell$ gives a unique Laurent polynomial $y_m$
such that $F_m(x)=R(xy_m)$. Integration by parts gives $D(y_m)=0$.
If $m$ extends to a chart, the adjacent bounds imply regularity of $y_m$
there. On the ray $(-2,-5)$ the initial estimate allows weights $-4$
through $-1$. [InvariantBounds](OrderFive/InvariantBounds.lean) excludes
each in turn because the lowest term of $D$ differentiates in $t$ with
a nonzero coefficient at those weights.

[Extend](OrderFive/Extend.lean) and [GlobalRepresentative](OrderFive/GlobalRepresentative.lean)
glue $m\mapsto y_m$ to a morphism $M\to\mathcal O_S$. Evaluating at
a fixed $z$ with $D^4(z)=1$ recovers $f\circ\partial$. For $M=Q^\vee$
these morphisms correspond to global sections of $Q$. Surjectivity of
$\partial$ gives [s_upper](OrderFive/Upper.lean) for every line bundle $Q$,
$$
h^2(S,Q^\vee)\le h^0(S,Q).
$$
Together with `s_lower` this proves equality. The cofinal criterion
`sDuality_iff_upper` now gives `sDuality` without additional hypotheses.

### PD9c. Identifying the canonical line on the quotient

[Comparison](OrderFive/Comparison.lean) proves `line_comparison` for every
canonical line $W$ on $Y$. The basis of absolute differentials on $\ell$
identifies `yOmega` with the absolute determinant $D_Y$ called `yTop`.
The argument has three steps.

1. Evaluate a local top form by its coefficient relative to the rational
   reference volume, divided upstairs by $q_1^4$. By the
   [Jacobian calculation](../Eff/YOrder.lean) the generators have values
   $\psi_a$. [WeightStalk](OrderFive/WeightStalk.lean) proves that these are
   units at the corresponding points on $S$. Conversely, a regular value
   $z$ upstairs with $zq_1^4$ invariant under the Euler derivation comes
   from a form locally. This uses the normalized projection to descend
   $z/\psi_a$.
2. [Weight](OrderFive/Weight.lean) shows that the four-chart residue witness has
   Euler weight $-1=4$ in characteristic five, while $q_1^4$ has weight one.
   Thus it gives a section over the common torus of $Y$.
   [FormClass](OrderFive/FormClass.lean) proves that its double boundary
   is nonzero. The four side restrictions have zero residue, and the
   witness has nonzero residue. In particular $H^2(Y,D_Y)\ne0$.
3. Choose a functional taking this class to one. Duality for $W$ gives
   $a:D_Y\to W$. The splitting of the adjunction unit and duality on $S$
   give $b:W\to\rho_*\mathcal O_S$ with $ba\ne0$.
   [FormRatio](OrderFive/FormRatio.lean) shows that $ba$ differs from the
   rational evaluation in step 1 by a global function on $S$. It is a
   nonzero constant. Consequently $ba$ sends the local generators to
   units upstairs. Since the stalk maps of $\rho$ are local,
   [FormIso](OrderFive/FormIso.lean) proves that $a$ is an isomorphism.

The resulting `yDuality` gives [order_five_unconditional](OrderFive.lean)
and both [unconditional lower bounds](OrderFive/Optimal.lean). The
least-exponent results still use the corresponding uniform upper bounds.

## Reproduce

From `lean/Surfaces`, build the audit imports and run the strict check.
The extra TauCeti modules may be absent from an ordinary surface build.

```bash
lake build $(awk '/^import / {print $2}' FiniteDualityAudit.lean)
lake env lean -DautoImplicit=false -DwarningAsError=true FiniteDualityAudit.lean
```

Run `lake build OrderFive.Optimal` followed by
`lake env lean -DautoImplicit=false -DwarningAsError=true OrderFiveAudit.lean`
for PD9a through PD9c and the order-five example.

The FD1–FD8 and PD1–PD8 axiom checks reported only `propext`, `Classical.choice` and
`Quot.sound`. The `#check` commands verify the remaining API signatures.
