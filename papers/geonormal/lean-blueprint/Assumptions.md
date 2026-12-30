# Remaining hypotheses for Proposition 7.5

[Blueprint](README.md) · [Result register](Results.md#result-7-5) · [Lean checks](Targets.lean#L368) · [Manuscript proof](../ranktwo.tex#L176)

[`excludedOfSuppliedRuling`](../../../lean/Surfaces/Surfaces/Geonormal/SuppliedRuling.lean#L99) proves the first assertion for $p\ge7$ under the resolution and local hypotheses. For $p\ge13$, [`rankOneExclusion`](../../../lean/Surfaces/Surfaces/Geonormal/RankOneExclusion.lean#L108) starts with maps and divisors on the contracted setup. It constructs the resolution and the ruling. The open inputs are listed [below](#assumption-register).

## Next proof

[The global argument](Global.md#theorem-76) now uses `rankOneExclusion` through [`Transported.impossible`](../../../lean/Surfaces/Surfaces/Geonormal/NonnormalCases.lean#L105). The [proof of Lemma 7.3](Global.md#lemma-73) constructs the maps from the chosen contraction.

For the first normalization, Lean proves that the [source conductor misses the generic point](../../../lean/Surfaces/Surfaces/Geonormal/ConductorDivisor.lean#L25) and that all its stalk ideals are nonzero. [The divisor construction](../../../lean/Surfaces/Surfaces/Geonormal/ConductorDivisor.lean#L57) chooses generators in the codimension-one DVRs, divides their orders by $p-1$ and proves finite support using the open complement of the conductor.

[`TransportInputs.nt24`](../../../lean/Surfaces/Surfaces/Geonormal/NormalizedTransport.lean#L101) assumes [divisibility over finite extensions](../../../lean/Surfaces/Surfaces/Geonormal/ConductorTransfer.lean#L103) for the contracted surface. This is the input from NT24, Corollary 5.10 cited in [Lemma 2.1](../setup.tex#L42). The field map may be Frobenius, which is finite at this stage of the proof. [`NormalizationData`](../../../lean/Surfaces/Surfaces/Geonormal/NormalizedTransport.lean#L55) now concerns rationality and local resolution data.

For the composite, Lean proves the [transfer to algebraic extensions](../../../lean/Surfaces/Surfaces/Geonormal/ConductorTransfer.lean#L113) used in [Lemma 7.3](../ranktwo.tex#L101).

1. Eff’s `FieldLimit.exists_stage` descends the given modification and its base change square to a finitely generated subextension. Algebraicity makes this field finite over the original field. Finiteness of the map descends by faithfully flat descent and [normality descends on stalks](../../../lean/Surfaces/Surfaces/Geonormal/ConductorTransfer.lean#L27).
2. [Flat base change](../../../lean/Surfaces/Surfaces/Geonormal/ConductorTransfer.lean#L87) identifies the source conductor upstairs with the extended ideal. [Going down and incomparability](../../../lean/Surfaces/Surfaces/Geonormal/ConductorTransfer.lean#L37) preserve codimension one.
3. [The order of an extended generator](../../../lean/Surfaces/Surfaces/Geonormal/ConductorTransfer.lean#L66) is the downstairs order times the ramification index. Any other generator has the same order, hence divisibility by $p-1$ holds upstairs.

The [conditional statements](Global.md#lemma-73) keep three groups of inputs explicit in `TransportInputs`.

1. `ContractionGeometry` supplies projectivity, crepancy and the local Cartier index bound. Part (1) derives canonical triviality using pullback injectivity.
2. `nt24` supplies finite-extension divisibility. Part (2) and the composite conductor construction use this same input.
3. `data` supplies rationality of the geometric normalization and `ResolutionLocalData`, including exceptional genera, local kernels and double covers. The general resolution hypothesis of Theorem 7.6 is passed separately.

### Picard rank

For [Lemma 7.3(1)](../ranktwo.tex#L69), [`BadContraction.picard_one`](../../../lean/Surfaces/Surfaces/Geonormal/NormalizedRank.lean#L177) proves $ρ(X')=1$ in the nonnormal anisotropic case assuming projectivity of $X'$. The line class relation on $X'$ gives the upper bound directly. Dimension two supplies a prime curve on $X'$. Its strict transform on $X$ pairs positively with the pullback of an ample class. This gives the lower bound using the original contraction, independently of the local Cartier index.

For [Lemma 7.3(3)](../ranktwo.tex#L71), the proof gives $ρ(S')=1$.

* For the [upper bound](../../../lean/Surfaces/Surfaces/Geonormal/NormalizedRank.lean#L111), pull two line classes on $X'$ back to $X$ and adjoin the contracted curve. Rank two gives a relation modulo algebraic equivalence. Intersecting with the negative curve eliminates its coefficient. Numerical triviality on the counterexample then gives a [relation of line classes](../../../lean/Surfaces/Surfaces/Geonormal/ContractedAmple.lean#L120) on $X'$. Each prime on $S'$ has a [positive multiple pulled back from $X'$](../../../lean/Surfaces/Surfaces/Geonormal/ContractedSurface.lean#L202). Clearing the multiplicities on a Cartier representative shows that [some positive power](../../../lean/Surfaces/Surfaces/Geonormal/NormalizedRank.lean#L30) of every line class descends. Thus no two classes on $S'$ are independent.
* For the [lower bound](../../../lean/Surfaces/Surfaces/Geonormal/NormalizedRank.lean#L147), take a prime in the first conductor and its corresponding prime on $S'$. On a regular resolution its strict transform pairs positively with the pullback of an ample class. Algebraically trivial classes pair to zero, so the ample class has infinite order in the Néron–Severi group. The resolution comes from the existing hypothesis of Theorem 7.6.


## Finite adjunction

For the composite $ν$ and its unscaled divisorial conductor $E$, [finite adjunction](../../../lean/Surfaces/Surfaces/Geonormal/ConductorHartogs.lean#L174) gives a map $ν_*\mathcal O(-E) \to \mathcal O$ inducing the Hom bijection for every module sheaf. The proof uses normality of the source and the Cohen–Macaulay property of the target.

1. The contracted surface is normal of dimension two. [Integral flat base change](../../../lean/Surfaces/Surfaces/Geonormal/ConductorHartogs.lean#L45) preserves the Cohen–Macaulay property here because the fibres are zero-dimensional. This works for the algebraic closure as well as the first field extension.
2. At a prime divisor the order bound puts a section in the stalk of the source conductor. [The stalk calculation](../../../lean/Surfaces/Surfaces/Geonormal/ConductorHartogs.lean#L112) puts it in the image of the local ring downstairs. [Serre’s condition $S_2$](../../../lean/Surfaces/Surfaces/Geonormal/ConductorHartogs.lean#L81) extends the rational function across the remaining points. This constructs the [counit](../../../lean/Surfaces/Surfaces/Geonormal/ConductorAdjunction.lean#L50).
3. Conversely a map from a pushforward to the structure sheaf gives a linear functional at the generic point. Multiplication by arbitrary sections upstairs gives the [conductor order bound](../../../lean/Surfaces/Surfaces/Geonormal/ConductorAdjunction.lean#L114). The functional therefore defines a unique map into $\mathcal O(-E)$, proving the [Hom bijection](../../../lean/Surfaces/Surfaces/Geonormal/ConductorAdjunction.lean#L151).

## Conductor comparison

[Flat base change and composition](../../../lean/Surfaces/Surfaces/Geonormal/ConductorTower.lean#L48) put the source conductor of the composite inside the pullback of the first source conductor. [The iterated normalization](../../../lean/Surfaces/Surfaces/Geonormal/ConductorTower.lean#L157) satisfies the hypotheses of this inclusion. At a prime $i$ above $j(i)$, the pulled-back generator divides the composite conductor generator. [Taking orders](../../../lean/Surfaces/Surfaces/Geonormal/ConductorTower.lean#L84) and cancelling $p-1$ gives $e_i C_1'(j(i)) \le D'(i)$, as required by [`transportConductor`](../../../lean/Surfaces/Surfaces/Geonormal/ConductorDescent.lean#L109).

[Effectivity](../../../lean/Surfaces/Surfaces/Geonormal/ConductorTower.lean#L176) follows from nonnegative orders. If the first divisor vanished, the conductor would be a unit at every prime curve. [Serre’s criterion](../../../lean/Surfaces/Surfaces/Geonormal/ConductorTower.lean#L212) would then imply normality of the first base change, contradicting the Frobenius criterion.

## Checked in Phase 4

1. [`descendDouble`](../../../lean/Surfaces/Surfaces/Geonormal/ConductorDescent.lean#L47) proves that a nonzero effective first conductor descends after multiplication by $2p$. The height-one condition gives ramification multipliers dividing $p$, and every doubled Weil divisor on $X'$ is assumed Cartier. [`targetOfSetup`](../../../lean/Surfaces/Surfaces/Geonormal/ConductorDescent.lean#L153) transports the identity to $S'$ and constructs an ample Cartier divisor with Weil divisor $2pC$, where $0<C\le D'$.
2. [`resolveCanonical`](../../../lean/Surfaces/Surfaces/Geonormal/ConductorDescent.lean#L178) uses resolution theory on a proper surface over an algebraically closed field. For 7.6, `Transported.impossible` derives this theory from `SurfaceResolution` via Eff’s `resolutionTheory_iff_resolution`. It gives a minimal modification $\mu:T'\to S'$, the pullback $H$ and a lifted canonical formula. [Positivity off the exceptional locus](../../../lean/Surfaces/Surfaces/Geonormal/RankOneResolution.lean#L55) gives nefness.
3. Write $h=H^2$, $M=-K\cdot H$ and $a=H\cdot F$. For strict transforms the [intersection formulas](../../../lean/Surfaces/Surfaces/Geonormal/RankOneSetup.lean#L67) give $h=2p(\widetilde C\cdot H)>0$ and $M=(p-1)(\widetilde{D'}\cdot H)$. Thus $2p\mid h$, $(p-1)\mid M$ and $(p-1)h\le2pM$.
4. For a Cartier multiple $dD'$, [negativity](../../../lean/Surfaces/Surfaces/Geonormal/RankOneSetup.lean#L108) gives an effective exceptional correction. [The decomposition](../../../lean/Surfaces/Surfaces/Geonormal/RankOneSetup.lean#L155) uses rank one to obtain $-nK\equiv mH+U$ with $n=dh$, $m=dM$ and $U$ effective and exceptional. Pairing with $H$ gives $nM=mh$. Pairing with the fibre gives $ma\le2n$, hence [the slope inequality](../../../lean/Surfaces/Surfaces/Geonormal/RankOneSetup.lean#L230) $Ma\le2h$.
5. [`rankOneOfSetup`](../../../lean/Surfaces/Surfaces/Geonormal/RankOneSetup.lean#L253) applies at $p\ge7$ with the canonical and fibre identifications. At $p\ge13$, [`rulingOfSetup`](../../../lean/Surfaces/Surfaces/Geonormal/RankOneSetup.lean#L263) gives Lemma 7.4. [`baseOfSetup` and `localOfSetup`](../../../lean/Surfaces/Surfaces/Geonormal/ConductorExclusion.lean#L67) use the chosen section and tower to supply the earlier exclusion theorem.

## Checked in Phase 5

1. [`resolveCanonical`](../../../lean/Surfaces/Surfaces/Geonormal/HirzebruchTower.lean#L57) retains the dualizing sheaf witness needed by the contraction theorem. [`shortOfSetup`](../../../lean/Surfaces/Surfaces/Geonormal/HirzebruchTower.lean#L31) tests divisors against $H$ and the finitely many exceptional curves. Vanishing of those intersections implies numerical triviality, so the tests bound the length of every sequence of point blowdowns from this resolution.
2. [`disjointComponent`](../../../lean/Surfaces/Surfaces/Geonormal/SectionContraction.lean#L54) uses $(K+A)\cdot F_0<0$ to choose a component $D$ in a reducible fibre. Connectedness forces $D^2<0$. Adjunction and $A\cdot D\ge0$ then give $D^2=K\cdot D=-1$ and $A\cdot D=0$.
3. [`contractSection`](../../../lean/Surfaces/Surfaces/Geonormal/SectionContraction.lean#L113) contracts such curves by induction on the length bound. The resulting ruling factors the original map up to an isomorphism of bases. Orthogonality gives exact total transform identities for the section and fibre at each step.
4. On the relatively minimal endpoint, [`hirzebruchSpan`](../../../lean/Surfaces/Surfaces/Geonormal/SectionContraction.lean#L31) subtracts the fibre degree times the section from a prime. The remaining line class descends to the base, and its degree gives the integral fibre coefficient. The [section adjunction formula](../../../lean/Surfaces/Surfaces/Geonormal/SectionContraction.lean#L163) follows from the isomorphism with the genus-zero base and descends along the sequence.
5. [`towerOfSetup`](../../../lean/Surfaces/Surfaces/Geonormal/HirzebruchTower.lean#L99) supplies the entire tower at $p\ge13$. [Every closed fibre](../../../lean/Surfaces/Surfaces/Geonormal/HirzebruchTower.lean#L113) of the endpoint is a reduced prime of genus zero as a divisor. This supplies the Hirzebruch surface properties used here. An explicit isomorphism with $\mathbb P(\mathcal O\oplus\mathcal O(b))$ remains outside this construction.

## Checked in Phase 6

1. [`occupiedIffReducible`](../../../lean/Surfaces/Surfaces/Geonormal/FibreBlocks.lean#L129) identifies the occupied points with fibres whose full effective cycle has more than one prime component. A total transform over a point has square $-1$ and pairs to zero with the fibre. These properties preclude a single component. The component bound proves the converse.
2. For each fibre, [`fibreIndex`](../../../lean/Surfaces/Surfaces/Geonormal/FibreIndex.lean#L106) writes the full cycle and the total transforms in the prime components. Pairing with the section and the negatives of the transforms gives a right inverse. The component bound makes the matrix square. The [cofactor identity](../../../lean/Surfaces/Surfaces/Geonormal/FibreIndex.lean#L46) gives absolute determinant $m$ upon omitting the surviving component. [`blockIndex`](../../../lean/Surfaces/Surfaces/Geonormal/FibreBlocks.lean#L63) multiplies these indices, including the empty product for a bundle.
3. In the ordered basis $F,A,L_1,\ldots,L_N$, the intersection matrix has a plane of determinant $-1$ orthogonal to $-I_N$. Lean proves [unimodularity](../../../lean/Surfaces/Surfaces/Geonormal/TowerGram.lean#L91), the [Gram identity](../../../lean/Surfaces/Surfaces/Geonormal/TowerGram.lean#L72) and the [span relation](../../../lean/Surfaces/Surfaces/Geonormal/TowerGram.lean#L135) by clearing denominators with the adjugate. [`exceptionalBasis`](../../../lean/Surfaces/Surfaces/Geonormal/ExceptionalLattice.lean#L81) uses the rank count to identify the section and the retained components with all exceptional primes exactly once.
4. For a point $z$ under exceptional curves, let $M_z$ denote their intersection matrix. [`LocalKernels`](../../../lean/Surfaces/Surfaces/Geonormal/LocalKernels.lean#L177) specifies a distinguished occupied point $s_0$. For every prime $q\ne p$, the kernel modulo $q$ is zero except possibly at $(s_0,2)$. At $s_0$ the kernel modulo four has exactly one nonzero element. [`detModFour`](../../../lean/Surfaces/Surfaces/Geonormal/LocalKernels.lean#L50) proves $\det M_{s_0}\equiv2\pmod4$ by replacing a column and applying Cramer's rule. The [prime divisibility argument](../../../lean/Surfaces/Surfaces/Geonormal/LocalKernels.lean#L121) yields $|\det M_z|=p^{e_z}$ elsewhere and $2p^{e_z}$ at $s_0$.
5. [`determinantProduct`](../../../lean/Surfaces/Surfaces/Geonormal/ExceptionalDeterminant.lean#L76) proves that intersections between different blocks vanish and factors the determinant. Thus $\Delta=2p^e$ with $e=\sum_z e_z$. [`latticeOfRuling`](../../../lean/Surfaces/Surfaces/Geonormal/LatticeExclusion.lean#L60) constructs the lattice from the local discriminants. [`determinantOfRuling`](../../../lean/Surfaces/Surfaces/Geonormal/LocalKernels.lean#L222) gives $2p^e a^2=H^2\prod_{F_0}m_{F_0}^2$ from the modular kernels.

## Checked in Phase 7

1. [`longFibreOfTower`](../../../lean/Surfaces/Surfaces/Geonormal/LongFibre.lean#L64) constructs the original fibre transform $u=F_0-L_1-L_2$ and the consecutive differences $L_i-L_{i+1}$ as rational primes. The [intersection calculation](../../../lean/Surfaces/Surfaces/Geonormal/BranchChain.lean) identifies the latter with $v,C,w_1,\ldots,w_{N-3}$. The survivor is $G=L_N$.
2. [`branchLocus`](../../../lean/Surfaces/Surfaces/Geonormal/BranchLocus.lean#L153) places all exceptional primes over the special point and proves that $B=v+w_1+w_3+\cdots+w_{N-3}$ is nonzero and reduced with disjoint components. The section and $u$ pair to zero with $B$. The other exceptional primes pair to $-2$ or $2$.
3. A [local witness](../../../lean/Surfaces/Surfaces/Geonormal/QuadraticCover.lean#L29) supplies a normal integral Noetherian surface with Japanese affine rings and a relation $B_{\rm loc}-2E=\operatorname{div}(b)$. A coefficient of one makes $b$ a nonsquare. [`RootWitness.cover`](../../../lean/Surfaces/Surfaces/Geonormal/QuadraticCover.lean#L105) constructs a finite normal integral cover with generic basis of degree two. Lean also proves even ramification over the branch components. Identifying the local model with the strict henselian base change and constructing the witness remain open.
4. [`LiftedResolution.columns`](../../../lean/Surfaces/Surfaces/Geonormal/LiftedIntersections.lean#L85) uses the assumed splitting and projection laws to label the two pairs of lifts. Other exceptional primes are fixed by the assumed involution law, so their contributions cancel in the difference of the two $u$ columns. Trivial kernels modulo primes other than $p$ give absolute determinant $p^r$ by `ordinaryDet`. The matrix and its comparison laws are inputs. Lean does not yet construct the intersection pairing on the local resolution.
5. [`coverOfRuling`](../../../lean/Surfaces/Surfaces/Geonormal/CoverExclusion.lean#L92) applies this calculation to the same tower and exponent as the lattice proof. The [exclusion theorem](../../../lean/Surfaces/Surfaces/Geonormal/CoverExclusion.lean#L98) uses the resulting `CoverGeometry` internally.

## Checked in Phase 8

1. For $p\ge7$, [`excludedOfSuppliedRuling`](../../../lean/Surfaces/Surfaces/Geonormal/SuppliedRuling.lean#L99) constructs a contraction preserving the supplied section. Picard number one gives the rank equality. The lattice and cover proofs use the same assembled model with the exponent determined by `LocalKernels`. The proof uses the two conclusions of 7.4 directly.
2. [`rationalModification`](../../../lean/Surfaces/Surfaces/Geonormal/RationalResolution.lean#L50) transfers rationality from $S'$ to its resolution. [`shortOfRational`](../../../lean/Surfaces/Surfaces/Geonormal/RationalResolution.lean#L30) finds a factorial affine chart inside a common open with the affine plane. This bounds the number of point contractions without assuming a ruling.
3. [`positiveOrRuled`](../../../lean/Surfaces/Surfaces/Geonormal/RationalResolution.lean#L154) contracts primes of negative square and negative canonical degree. A square-zero prime of negative canonical degree gives a ruling by the library's pencil and Stein factorization theorems. If all primes on the endpoint have positive square, `PlaneSquare` supplies $K^2=9$.
4. On the preceding blowup, [`planeContact`](../../../lean/Surfaces/Surfaces/Geonormal/RationalResolution.lean#L69) uses adjunction and the rank-one intersection identity. For a prime of anticanonical degree $d$ meeting the centre with multiplicity $m$, $d\le 3m$ forces a square-zero strict transform of negative canonical degree. If every prime has $d>3m$, then $-\pi^*K-3E$ pairs positively with every prime, has square zero and has negative canonical degree. Riemann–Roch gives an effective nonzero multiple up to linear equivalence, a contradiction. [`rulingAbovePlane`](../../../lean/Surfaces/Surfaces/Geonormal/RationalResolution.lean#L102) thus supplies the ruling, which lifts along the preceding steps.
5. For $p\ge13$, the occupied exceptional centre supplies a [negative curve](../../../lean/Surfaces/Surfaces/Geonormal/RankOneExclusion.lean#L29), excluding a positive starting model. The exceptional section is isomorphic to the base, so its assumed genus zero gives [the base genus and 7.4](../../../lean/Surfaces/Surfaces/Geonormal/RankOneExclusion.lean#L43). [`excludedOfConductorData`](../../../lean/Surfaces/Surfaces/Geonormal/RankOneExclusion.lean#L93) constructs the minimal resolution. [`rankOneExclusion`](../../../lean/Surfaces/Surfaces/Geonormal/RankOneExclusion.lean#L108) also performs the conductor descent and comparison from the given maps and divisor hypotheses.

## Assumption register

Here `A` models $T'$, `Z` denotes $S'$, and `B` is the endpoint of the separate contraction sequence $\pi$. The manuscript's section is `R.A`. The last column names proposed constructions.

| Phase | Lean inputs | Evidence still to construct | Proposed theorem |
|---|---|---|---|
| 4 | Maps and divisor hypotheses of `targetOfSetup` | [The normalization maps](Global.md#lemma-73) and prime correspondence are checked. [Cartier doubles and ampleness](Global.md#lemma-73) follow from the local index bound and projectivity in the anisotropic case. | `ContractionGeometry.index` and `ContractionGeometry.projective` |
| 4 | Conductors, duality, `pic` | The [comparison](#conductor-comparison), effectivity and nonvanishing follow from the conductor orders. [Picard rank one](#picard-rank) follows from the contraction and resolution. Prove [finite-extension divisibility](#next-proof) and crepancy. Cartier multiples follow from doubles on $X'$. | `conductorOfContraction` |
| 4 | [`Resolved`](../../../lean/Surfaces/Surfaces/Geonormal/RankOneSetup.lean#L43) | Lean checks properness and dimension two on the iterated normalization. Supply `ResolutionExists k` and `CanonicalExists k` to the checked construction. | `resolvedOfContraction` |
| 5 | [`RulingConclusion`](../../../lean/Surfaces/Surfaces/Geonormal/SuppliedRuling.lean#L33) | For the first assertion the statement supplies the unique horizontal exceptional section and the numerical alternatives. For the second, Lean derives them using 7.4. | Checked in Phase 8 |
| 6 | [`LocalKernels`](../../../lean/Surfaces/Surfaces/Geonormal/LocalKernels.lean#L177) | Identify the special centre and prove the kernel conditions above using the punctured fundamental groups in 6.1–6.2, the Kummer sequence in 6.3 and the exceptional tree in 6.4. Compare the local matrices with the blocks on the global resolution. | `kernelsOfContraction` |
| 7 | [`CoverTheory`](../../../lean/Surfaces/Surfaces/Geonormal/CoverExclusion.lean#L34) | Use [6.3](../localpi1.tex#L64) for the local square root. Prove regularity, splitting, the involution and projection laws in [`LiftedResolution`](../../../lean/Surfaces/Surfaces/Geonormal/LiftedIntersections.lean#L31). Identify the punctured Stein factor with the connected double cover and apply 7.3(5) and 6.3 for the upstairs kernels. | `coverTheoryOfKummer` |
| 8 | [`PlaneSquare`](../../../lean/Surfaces/Surfaces/Geonormal/RationalResolution.lean#L61) | Prove $K^2=9$ for a rational positive endpoint, for instance by identifying it with the plane via the [classification of rational surfaces](../ranktwo.tex#L297). | `planeSquareOfClassification` |
| 8 | Rationality and exceptional genera | Establish rationality of $S'$ and genus zero of every exceptional prime on the minimal resolution from 7.3(3,5). The latter combines with the Phase 6 and 7 inputs in [`ResolutionLocalData`](../../../lean/Surfaces/Surfaces/Geonormal/RankOneExclusion.lean#L83). | `localDataOfContraction` |

## Dependency graph

Arrows point from evidence to its use. The assembly node includes the checked rank count, transversality and incidence theorems. The modular kernel calculation determines the exponent used in the cover hypothesis.

```mermaid
flowchart TD
  maps["7.3 · maps, conductors and target hypotheses"] --> target["targetOfSetup"]
  target --> setup["resolveCanonical"]
  setup --> rank["4 · rankOneOfSetup"]
  ruling --> rank
  setup --> existence["8 · rulingOfRationalResolution"]
  geometry["Rationality and PlaneSquare"] --> existence
  kernels -->|"negative curve"| existence
  existence --> ruling["Ruling on T′"]
  setup --> lemma["7.4 · section and alternatives"]
  ruling --> lemma
  rank -->|"primality and square divisibility"| lemma
  lemma --> tower["5 · towerOfRuling"]
  supplied["7.4 conclusions supplied for p ≥ 7"] --> tower
  setup --> bound["shortOfSetup"]
  geometry --> rationalBound["shortOfRational"]
  rationalBound --> existence
  bound --> tower
  setup --> assembly["Assembled model"]
  tower --> base["baseOfSection and localFibres"]
  base --> assembly
  assembly --> lattice["6 · latticeOfTower"]
  kernels["6.1–6.4 · local kernels"] --> disc["LocalDiscriminants"]
  disc --> lattice
  disc --> cover
  assembly --> cover["7 · coverOfLongChain"]
  localData["6.3 and 7.3(5) · local cover data"] --> cover
  setup --> lattice
  lattice --> exclusion["7.5 · excludedOfSuppliedRuling"]
  cover --> exclusion
  rank --> exclusion
  curves["Exceptional genera zero"] --> contradiction
  lemma --> contradiction
  exclusion --> contradiction["8 · rankOneExclusion for p ≥ 13"]
  existence --> contradiction
  contradiction --> globalProof["9 · anisotropic branch of 7.6"]
```

The $p\ge7$ theorem accepts [`RulingConclusion`](../../../lean/Surfaces/Surfaces/Geonormal/SuppliedRuling.lean#L33) directly. Only the derivation of that hypothesis and of the ruling in the second assertion uses $p\ge13$.
