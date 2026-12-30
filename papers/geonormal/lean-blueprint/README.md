# Lean 4 blueprint for geometric normality and smoothness

[Global inputs](Global.md) · [Assumption register](Assumptions.md) · [Result register](Results.md) · [Checked Lean declarations](Targets.lean) · [Manuscript](../main.tex) · [Bibliography](../ref.bib)

**Main results.** Lean checks [Theorem A(1)](../../../lean/Surfaces/Surfaces/Geonormal/MainResults.lean#L243), [Theorem B(1–2)](../../../lean/Surfaces/Surfaces/Geonormal/MainResults.lean#L259) and [Theorem 8.1(2)](../../../lean/Surfaces/Surfaces/Geonormal/MainResults.lean#L213) under [explicit geometric hypotheses](Global.md#theorem-81). The proof uses [geometric normality](../../../lean/Surfaces/Surfaces/Geonormal/Theorem76.lean#L212) and applies Theorem 8.3 to a local resolution in the noncrepant case. The characteristic-eleven and small-prime examples are tracked separately in the [result register](Results.md#section-1).

The [register](Results.md) covers all 65 numbered entries, including definitions, assumptions and remarks. It records the paper's labels, the hypotheses in use, proposed dependencies and individual proof obligations. It links to the original statements for full quantifiers and to separately located proofs. The plans below use the numbering of the current [introduction](../intro.tex).

## Next steps for the December 28 manuscript

The immediate goal is to reduce the extra hypotheses of [Theorem 7.6](Global.md#theorem-76), which feeds both universal results. Keep [Theorem 8.3](Global.md#theorem-83) conditional on local resolution.

1. **Bounded checks restored.** The conductor modules and their callers build with one worker under an 8 GiB limit for the whole job and swap disabled. Keep these settings for further checks.
2. **Keep [Lemma 7.3](Global.md#lemma-73) conditional.** Parts (1), (2) and (4) have separate Lean statements for the conclusions used in Proposition 7.5. The [assumption register](Assumptions.md#next-proof) separates contraction geometry, NT24 divisibility and the data for the geometric normalization.
3. **Reduce the genus-one hypothesis.** The [closed-fibre proof of 5.2](Global.md#proposition-52) and [numerical implications of 4.3 and 5.13](#3-the-genus-one-branch-and-the-global-proof) are checked under local hypotheses. Next derive the numerical bound of [Lemma 5.5](Results.md#result-5-5) from the discriminant degree and purely inseparable point degree. The local calculation in 4.3 has special hypotheses and cannot discharge NT24 in step 2.
4. **Track examples separately.** For A(2) compare the existing characteristic-eleven witness with [9.1](Results.md#result-9-1). The paper now uses [8.8](Results.md#result-8-8) to detect nonnormality. For D the new [8.7](Results.md#result-8-7) identifies the blowup centre in the degree-five case.

## Milestones

**[Theorem 8.3](../singularities.tex#L5) is checked conditionally.** The exported [theorem_8_3](../../../lean/Surfaces/Surfaces/Geonormal/Theorem83.lean#L64) has one extra hypothesis, [HasLocalResolution](../../../lean/Surfaces/Surfaces/Geonormal/Theorem83.lean#L23). The spectrum of the local ring at the given singular point must admit a proper birational modification with regular source. Lean proves the type A or geometric genus dichotomy using this local input. The [statement and conventions](Global.md#theorem-83) explain how the Lean definitions correspond to the paper. Proving resolution existence is a separate project.

| Phase | Status | Completion criterion |
|---|---|---|
| 1. Numerical exclusion | Checked | [`noRuling`](../../../lean/Surfaces/Surfaces/Geonormal/Ruling.lean#L392) excludes all coefficient cases given the numerical constraints, alternatives and double-cover input. |
| 2. Fibre geometry and rank | Conditional | [`contractedOfPicardNumber`](../../../lean/Surfaces/Surfaces/Geonormal/PicardNumber.lean#L126) derives the component conditions for a supplied tower and resolution. |
| 3. Lemma 7.4 | Conditional | `rulingLemma` proves both conclusions for $p\ge13$ from the ruling and rank-one setup. |
| 4. Lemma 7.3 and numerical inputs | Conditional | [Descent, minimal resolution, discrepancy and `RankOne`](Assumptions.md#checked-in-phase-4) are checked under explicit geometric hypotheses. Lean constructs [both normalization maps](Global.md#lemma-73) from the contraction. The determinant and punctured cover in 7.3(5) enter phases 6 and 7. |
| 5. Hirzebruch contraction | Conditional | [The section tower](Assumptions.md#checked-in-phase-5) is constructed from the resolved setup and a genus-zero ruling. Lean proves relative minimality, pullback identities, adjunction and integral numerical generation. |
| 6. Exceptional lattice | Conditional | [The lattice construction](Assumptions.md#checked-in-phase-6) proves the index, Gram matrix, span and determinant formula. The modular kernel conditions remain geometric inputs. |
| 7. Branched double cover | Conditional | [The long-chain argument](Assumptions.md#checked-in-phase-7) derives `CoverGeometry` given a local square root, comparison of exceptional primes and intersections, and trivial prime-to-characteristic kernels upstairs. |
| 8. Proposition 7.5 | Conditional | [Both assertions](Assumptions.md#checked-in-phase-8) use local kernel and cover hypotheses. The second derives a ruling using rationality, genus zero of exceptional curves and the numerical classification input `PlaneSquare`. |
| 9. Global results | Conditional | [The global proofs](Global.md) combine the two cases of 7.6, construct the minimal resolution, exclude the noncrepant case and count the exceptional chains in 8.1. |

### Completion criteria

- **Checked numerical result.** Lean verifies the implication for the specified numbers, lists or matrices. Record where the geometry must supply those inputs.
- **Conditional geometric result.** Lean proves the claimed conclusion for explicit geometric data. Keep each unconstructed input in the register until a checked theorem supplies it.
- **Complete manuscript result.** The exported theorem matches the paper's hypotheses and all conclusions. Every extra input has been derived, including fields of bundled assumptions. Follow the [proof review](#proof-review-and-reproduction) and link the declaration from [Results.md](Results.md).

## What has been checked

[Targets.lean](Targets.lean) compiles in the [Surfaces](../../../lean/Surfaces/README.md) environment. It checks the original target statements against the two conditional proofs. The unconditional assertions and the example comparisons for Theorems A and B remain open.

| Declaration in `GeonormalPlan` | What the Lean check establishes | What remains |
|---|---|---|
| `NormalityTarget` | [`normalityOfInputs`](Targets.lean#L398) for arbitrary k with `[CharP k p]` | Establish [the field and case hypotheses](Global.md#open-inputs-to-76). |
| `SmoothnessTarget` | [Theorem 8.1(2)](../../../lean/Surfaces/Surfaces/Geonormal/MainResults.lean#L213) proves smoothness for p ≥ 23 under the [chain bounds](../../../lean/Surfaces/Surfaces/Geonormal/MainResults.lean#L114). [smoothnessOfInputs](Targets.lean#L402) checks the earlier profile version. | Supply the hypotheses of 7.6, crepancy and the chain bounds. |
| `normalityBridge` | The `SurfaceLib` and TauCeti stalkwise normality predicates are equivalent. | Apply the equivalence to each pullback when passing between conventions. |
| `p11Nonnormal` | The existing characteristic-eleven surface fails geometric normality in the TauCeti convention. | Transfer the projectivity, constants and canonical sheaf data to the chosen common interface. |
| `picardTrivial` | 3.3(1) for an arbitrary numerically trivial line class under 3.1 | The canonical specialization is used twice in 7.6. Convert equality of classes to an isomorphism for the sheaf formulation. |
| `additiveBound` | For primes $p\ge 11$, $(p-1)\mid b$ and $0\le b\le11$ force $b=0$ or $(p,b)=(11,10)$. | [Both numerical branches of 5.13](#3-the-genus-one-branch-and-the-global-proof) are checked. Apply 5.12 in the smooth case. |
| `singularPrime` | For primes $p\ge13$, the bound $p-1\le21$ leaves $13,17,19$. | Prove the rank bound, exponent and uniqueness of the singularity. |
| `noBundle` | For primes $p\ge7$ and $a=1,2$, divisibility of $a(2p^e+2)$ by $p-1$ is impossible. | The ruling module derives the identity. The geometric construction remains open. |

The last successful audit covered all 742 checks, including six for [Proposition 5.2](Global.md#proposition-52), sixty-seven for [Lemma 7.3](Global.md#lemma-73), ten for [Lemma 7.1 and Corollary 7.2](Global.md#corollary-72), ten for [Proposition 3.3](Global.md#proposition-33-and-the-case-split), ten for Theorem 7.6 and twelve checks for the main results using Theorem 8.3. The tame degree table uses no axioms. The remaining checks reported only `propext`, `Classical.choice` and `Quot.sound`. The finite-extension divisibility hypothesis is visible in `TransportInputs.nt24`. Read the full type alongside `#print axioms`.

## Dependency map

Arrows show the direction of use. The split between classification and examples keeps the proof of the universal bounds independent of the sharpness constructions.

```mermaid
flowchart TD
  prelim["2.1–2.6 · Conductor, contractions, lattices"] --> split["3.2 · Dichotomy"]
  localDVR["4.3 · Local discrepancy bound"] --> genus["5.2 · Genus-one case"]
  prelim --> localDVR
  localPi["6.1–6.4 · Exceptional determinants"] --> ruling["7.2–7.5 · Anisotropic case"]
  prelim --> ruling
  split --> gn["7.6 · Geometric normality"]
  genus --> gn
  ruling --> gn
  gn --> crep["8.5 · Crepancy"]
  localPi --> structure["8.2 · Resolution alternatives"]
  structure --> crep
  genusBound["8.3 · Local genus bound"] --> crep
  crep --> cls["8.1 · Classification and bounds"]
  rdp["6.5 · Geometric double points"] --> cls
  cls --> A["Theorem A"]
  orderTwo["8.8 · Local normalization"] --> p11["9.1 · Characteristic 11"]
  p11 --> A
  cls --> B["Theorem B"]
  small["10.1 · Examples at 13, 17, 19"] --> B
  structure --> C["8.10 · Corollary C"]
  splitInputs["3.3 · Nonnormal case"] --> C
  rdp --> C
  localPi --> D["11.1 · Theorem D"]
  field["8.7 · Fitting subscheme"] --> D
  cls --> E["Corollary E · Index"]
  D --> E
  E --> F["Corollary F · Families"]
  C --> F
  D --> F
  cls --> F
```

[Phase 9](Global.md) uses 3.2 and the [closed-fibre inputs to 5.2](Global.md#proposition-52), proves [7.2](Global.md#corollary-72) under the contraction and cone hypotheses, and applies the Phase 8 proof of 7.5. [`resolutionAlternative`](../../../lean/Surfaces/Surfaces/Geonormal/Crepancy.lean#L39) starts from geometric normality independently of 7.6, so the rational-or-crepant alternative is available for the small-characteristic applications of 8.2.

## Existing Lean code and the interfaces to use

Paths below are relative to [lean/](../../../lean/README.md). The nested `lean/Surfaces` project imports the parent example library and TauCeti. Use its Lake environment for the blueprint.

| Source | Declarations to reuse | Scope |
|---|---|---|
| `Surfaces/Surfaces/Red/Statements.lean` | `Surfaces.Red.RegularSurface`, `IsCanonical`, `TestDegrees` | Integral dimension two, regular stalks, properness with an ample line, exact constants, top-degree duality and degree tests on integral closed curves. |
| `Surfaces/Surfaces/Eff/Statements.lean` | `Surfaces.Eff.GeomNormal`, `NumTrivial`, `numTrivial_mk` | Convert numerical triviality of an invertible sheaf to a statement on line bundle classes. |
| `Surfaces/Surfaces/Inseparable/Normality/Scheme.lean` | `Surfaces.Normality.rootNormality` | Normality of the Frobenius pullback implies geometric normality. Use the contrapositive for 3.4 and 7.3. The Frobenius base map must be identified with the chosen root extension. |
| `Surfaces/Surfaces/Eff/BranchTermination.lean` | `Surfaces.Eff.regularCase` | For $p ≥ 7$ the anti-nef case gives geometric integrality for $X$ and the auxiliary cover over $k(a)$. |
| `Surfaces/Surfaces/Eff/CaseCFive.lean` | `Surfaces.Eff.line_trivial_ge_seven` | Proves 3.3(1) under the nonnormality hypothesis of 3.1. |
| `Surfaces/Surfaces/Red/Main.lean` | `Surfaces.Red.regularCase_of_projective_line_bundle` | Broader nef case under `ProjectiveLineHypotheses`. Inspect the numerical, canonical, geometry and model fields before using it. |
| `Geonormal/P11/Example.lean` | `Geonormal.P11.p11_example`, `p11_canonical` | The four-chart construction gives a witness for the nonnormality part of A. The specific fibration of §9 needs a further comparison. |
| `Geonormal/Example.lean` | `Geonormal.p19_example`, `p19_canonical` | The five-chart construction gives nonsmoothness at 19. Its theorem statement does not include the elliptic fibration or the unique geometric $A_{18}$ point. |

**Two separate comparisons matter for the examples.** The parent library defines projectivity by a graded presentation. Transfer that witness to properness plus an ample line in `RegularSurface` and identify the two global scalar maps. Its `xOmega` is the normalized determinant of absolute differentials. To identify it with the canonical line, both `p11_canonical` and `p19_canonical` take `SurfaceLib.Canonical.GeneralClassicalAdjunction`. Compare `TopDuality` with `IsCanonical` using the trace pairing and uniqueness. A proof of the existence claims A(2) and B(3) may choose a different witness from the manuscript. A claim about a particular fibration or its special fibres requires identifying that model.

### Mathematical conventions to fix before extending the files

- Use `Scheme.{u}` over the specified field. Preserve `[CharP k p]` in each public declaration. A section variable that occurs nowhere in a definition may disappear from its type. Check the exported binders.
- Use `TestDegrees k X ω (· = 0)` for numerical triviality and `TestDegrees k X ω (· ≤ 0)` for nefness of the anticanonical class. The test quantifies over singular integral curves too. Keep a separate predicate for an isomorphism with the trivial line.
- Quantify over a canonical line with its duality evidence in the two universal targets. Also supply existence for the surfaces where the theorem is applied. Check the passage from proper plus ample to a projective structure morphism. A theorem with no instantiable canonical line would have little value.
- Keep normality of X, normality of its geometric base change, regularity of stalks and smoothness over k as separate propositions. Prove the base change comparisons used in each direction. Do not extend regularity across an arbitrary inseparable extension.
- Define the index using the gcd of degrees of all closed points, with finite residue extensions. Prove its divisibility property for zero-cycles. A degree-one zero-cycle need not give a rational point.
- Use integers for signed divisors, determinants, Euler characteristics and changes of valuations. Use natural numbers for lengths, multiplicities and dimensions. State sign bounds when casting. Keep the local differential order χ in §4 distinct from the Euler characteristic.

## Proof details and later work

The ruling module uses the namespace `Surfaces.Geonormal`. Keep the original theorem labels in declaration docstrings. The example libraries already use the namespace `Geonormal` for examples, so use a distinct namespace for the new declarations.

### 1. Exceptional lattices and the ruling

For [Lemma 7.4](../ranktwo.tex#L124), [existence](../../../lean/Surfaces/Surfaces/Geonormal/HorizontalSection.lean#L48) follows from Picard number one, Cartier multiples on the target and the pullback description of $H$. If all exceptional curves were vertical, $H^2 F-(H\cdot F)H$ would be orthogonal to $H$ and every exceptional curve, hence numerically trivial. Its intersection with $F$ is $-(H\cdot F)^2<0$.

The [degree bound](../../../lean/Surfaces/Surfaces/Geonormal/HorizontalSection.lean#L173) uses the integral form $-nK\equiv mH+U$ of Lemma 7.3(4), with $U$ effective, $n>0$ and $2pm\ge n(p-1)$. On each horizontal exceptional prime $A_i$ set $C_i=\max(n-U_i,0)$ and let $C=\sum C_i A_i$. Adjunction gives $C^2\ge-2n(C\cdot F)$. The index inequality for $2nF+C$ gives $H^2(C\cdot F)\le 2n(H\cdot F)^2$. If the total horizontal degree were at least two, then $C\cdot F\ge 2n-U\cdot F=m(H\cdot F)$. This contradicts $mH^2>2n(H\cdot F)$ for $p\ge13$ and $H^2\ge2p$. The degree-one map is an isomorphism by normality of the base.

Write $a=H\cdot F$, $h=H^2$ and $w=-A^2$ for the section found above. The fibre equation gives [$a\le4$](../../../lean/Surfaces/Surfaces/Geonormal/HorizontalSection.lean#L272). Applying the [index inequality](../../../lean/Surfaces/Surfaces/Geonormal/RulingAlternatives.lean#L80) to $hF+a^2A$ gives $h\le a^2w$. Adjunction and $U_A\le U\cdot F=2n-ma$ give $(a(p-1)-2p)w\le4p$. The [classification](../../../lean/Surfaces/Surfaces/Geonormal/RulingAlternatives.lean#L110) uses primality and $2p\mid h$ to obtain the following cases.

| Fibre degree | Further conclusions |
|---|---|
| $a\le2$ | No further restriction from Lemma 7.4 |
| $a=3$ | $p\in\{13,17\}$ and $h=2p$ |
| $a=4$ | $p=13$, $h=26$ and $A^2=-2$ |

[Ruling.lean](../../../lean/Surfaces/Surfaces/Geonormal/Ruling.lean) checks [the numerical part of 7.5](../ranktwo.tex#L176). The `RulingData` record contains p, $a=H\cdot F>0$, $b=-A^2$, $h=H^2$, $M=-K_{T'}\cdot H$, exponent e and a finite family of reducible fibres. Each fibre has a multiplicity m and an ordered list of coefficients $c_i$ for its blowups. Let N count all coefficients. [RulingGeometry.lean](../../../lean/Surfaces/Surfaces/Geonormal/RulingGeometry.lean) derives the following identities for the extracted data.

$$
h+\sum c_i^2=a^2 b,\qquad M+\sum c_i=a(b+2),\qquad
2p^e a^2=h\prod m^2.
$$

The proof starts with a `RuledModel` over `RegularSurface k X`, including a `NegativeRuling` and divisors $K,H,A,F$. The assembly theorem replaces its fibre list with one constructed from the contraction sequence. [`RuledModel.data`](../../../lean/Surfaces/Surfaces/Geonormal/RulingGeometry.lean#L201) computes the numbers from the Weil divisor pairing and cycle multiplicities.

[TotalTransforms.lean](../../../lean/Surfaces/Surfaces/Geonormal/TotalTransforms.lean) records the steps of the contraction in a `PointSequence`. Reading the steps in reverse pulls each exceptional divisor up to the final surface. Over an algebraically closed field, [`ofReaches`](../../../lean/Surfaces/Surfaces/Geonormal/TotalTransforms.lean#L167) converts any run of the existing surface program into such a sequence. Over other fields each exceptional curve must have weight one.

Lean proves effectivity, self-intersection and canonical degree $-1$, pairwise orthogonality, and orthogonality to all divisors pulled back from the base. For the composite $\pi$ and arbitrary signed Weil divisors $D,E$, [`pairing`](../../../lean/Surfaces/Surfaces/Geonormal/TotalTransforms.lean#L308) proves

$$
D\cdot E+\sum_i(L_i\cdot D)(L_i\cdot E)=\pi_*D\cdot\pi_*E.
$$

Over an algebraically closed field, [`groupFibres`](../../../lean/Surfaces/Surfaces/Geonormal/FibreIncidence.lean#L608) assigns each transform to a closed point using a component of its support. The whole transform lies in that fibre. [`assembled_spec`](../../../lean/Surfaces/Surfaces/Geonormal/FibreIncidence.lean#L639) records exactly one block per occupied point, with the original order inside each block. Flattening the blocks gives a permutation of the original list.

Each vertical prime downstairs has positive integral intersection with the section, and the whole fibre has section degree one. This forces a single component of multiplicity one. If the prime pushforward is already known, [`crossingsOfFibre`](../../../lean/Surfaces/Surfaces/Geonormal/FibreReduction.lean#L167) starts there directly. Adjunction gives genus zero from self-intersection zero and canonical degree $-2$.

For the reduced support, [`Configuration.step`](../../../lean/Surfaces/Surfaces/Geonormal/NormalCrossings.lean#L126) preserves genus zero, pairwise intersection at most one and a triangle-free intersection graph under point blowup. Adjunction bounds each branch multiplicity by one. Three branches through the centre would form a triangle. Lean proves that [each component is a projective line](../../../lean/Surfaces/Surfaces/Geonormal/NormalCrossings.lean#L215), [no three share a point](../../../lean/Surfaces/Surfaces/Geonormal/NormalCrossings.lean#L245) and [two meeting components intersect in a single reduced point](../../../lean/Surfaces/Surfaces/Geonormal/NormalCrossings.lean#L254). The total fibre can still have multiplicities.

Lean expresses $\rho(S')=1$ as `Module.rank ℤ (NeronSeveri q) = 1`, using the [Picard group modulo algebraic equivalence](../../../lean/Surfaces/Surfaces/Eff/AlgebraicEquivalence.lean#L55) for the structure map $q$ of $S'$. For a resolution over the same field, [algebraically trivial classes pull back to numerically trivial divisors](../../../lean/Surfaces/Surfaces/Geonormal/PicardNumber.lean#L52) by constancy of degree on each prime curve. Any two classes downstairs satisfy a nontrivial integral relation. Taking one to be the class defining $H$, positivity of $H^2$ forces the coefficient of the other class to be nonzero. This [proves numerical proportionality after pullback](../../../lean/Surfaces/Surfaces/Geonormal/PicardNumber.lean#L108) even if the Néron–Severi group has torsion.

The [rank argument](../ranktwo.tex#L191) compares two counts on each closed fibre. With $c$ centres above it, the [component list](../../../lean/Surfaces/Surfaces/Geonormal/ContractedComponents.lean#L28) has at most $c+1$ distinct entries. Since $H$ has positive fibre degree, at least one component lies outside the set of vertical exceptional primes. Thus the fibre contains at most $c$ of those primes. Summing gives $r\le N$.

For the [reverse inequality](../../../lean/Surfaces/Surfaces/Geonormal/RankCount.lean#L119), take an integral combination $D$ of total transforms orthogonal to every vertical exceptional prime. It is orthogonal to the section and fibre as well. The divisor $V=H^2D-(H\cdot D)H$ is orthogonal to $H$ and all exceptional primes. Numerical rank one makes $V$ orthogonal to every pullback. Taking a Cartier multiple of each prime downstairs and removing its exceptional part shows that $V$ is [numerically trivial](../../../lean/Surfaces/Surfaces/Geonormal/RankCount.lean#L42). Pairing with the fibre gives $H\cdot D=0$. Pairing with each total transform then kills every coefficient. The resulting injection $\mathbb Z^N\hookrightarrow\mathbb Z^r$ proves $N\le r$.

Equality of the global totals forces equality on each fibre, giving [exactly one surviving component](../../../lean/Surfaces/Surfaces/Geonormal/ContractedComponents.lean#L100). On the other components, negative self-intersection and minimality give self-intersection at most $-2$, so [adjunction gives nonnegative canonical degree](../../../lean/Surfaces/Surfaces/Geonormal/ContractedComponents.lean#L142).

The [proximity theorem](../../../lean/Surfaces/Surfaces/Geonormal/FibreIncidence.lean#L192) applies to every pair $i<j$ in a block. Both $L_i$ and $F_0-L_i$ have canonical degree $-1$, so they contain the unique component where the canonical degree can be negative. Since $L_j$ also contains it, the blowup intersection formula gives $L_j\le L_i$ and $L_i+L_j\le F_0$ coefficientwise. Applying nefness gives the two inequalities on the $c_i$.

| Geometric inputs still needed | What Lean derives |
|---|---|
| Use `ResolutionTheory k` and a negative ruling with genus-zero base. For $p\ge13$ the [Phase 8 argument](Assumptions.md#checked-in-phase-8) supplies the ruling. | [`contractSection`](../../../lean/Surfaces/Surfaces/Geonormal/SectionContraction.lean#L113) constructs the sequence preserving the section. [`towerOfSetup`](../../../lean/Surfaces/Surfaces/Geonormal/HirzebruchTower.lean#L99) supplies `SectionTower` at $p\ge13$. |
| Relative minimality and a section of degree one hold at the constructed endpoint. | [`hirzebruchSpan`](../../../lean/Surfaces/Surfaces/Geonormal/SectionContraction.lean#L31) gives `SectionFibreSpan`. Lean derives the expansion of $\pi_*H$ and transversality at every step. |
| Verify the [target and resolution hypotheses](Assumptions.md#assumption-register) for the contraction. | `localOfSetup` derives the component conditions using minimality, the section and [rank equality](../../../lean/Surfaces/Surfaces/Geonormal/PicardNumber.lean#L120). |
| [`LocalKernels`](../../../lean/Surfaces/Surfaces/Geonormal/LocalKernels.lean#L177) gives the prime-to-characteristic kernel conditions at each exceptional centre and the order-two kernel modulo four at the special point. | Lean derives $\Delta=2p^e$ and constructs [`Lattice`](../../../lean/Surfaces/Surfaces/Geonormal/ExceptionalLattice.lean#L119) with index $\prod m$. |
| Supply the characteristic, $p\ge7$ and the [resolved conductor data](../../../lean/Surfaces/Surfaces/Geonormal/RankOneSetup.lean#L43). For $7\le p<13$, supply the section condition and `Alternatives` separately. | `rankOneOfSetup` gives primality, $p\ge7$, $2p\mid H^2$, $(p-1)\mid M$ and $Ma\le2H^2$. For $p\ge13$, `rulingOfSetup` gives both conclusions of 7.4. |
| [`CoverTheory`](../../../lean/Surfaces/Surfaces/Geonormal/CoverExclusion.lean#L34) supplies a local square root and comparison data for the normalized cover, including trivial modular kernels upstairs. | [`coverOfLongChain`](../../../lean/Surfaces/Surfaces/Geonormal/CoverExclusion.lean#L38) derives `CoverGeometry` for a single fibre with $a=m=2$, all coefficients one and even $N\ge4$. The four columns give the vector $A_+-A_-+b(u_+-u_-)$ via `SplitCurves.vector`. |
| For $p\ge13$, assume rationality of the target, [`PlaneSquare`](../../../lean/Surfaces/Surfaces/Geonormal/RationalResolution.lean#L61) and [`ResolutionLocalData`](../../../lean/Surfaces/Surfaces/Geonormal/RankOneExclusion.lean#L83) in addition to resolution theory and the conductor hypotheses. | [`rulingOfRationalResolution`](../../../lean/Surfaces/Surfaces/Geonormal/RationalResolution.lean#L178) produces a ruling. [`conclusionOfResolution`](../../../lean/Surfaces/Surfaces/Geonormal/RankOneExclusion.lean#L43) proves its base has genus zero and supplies the section and alternatives. |

The geometric hypotheses for the specific target, the Kummer sequence and its local consequences, and the local comparison for the branched cover remain open. [`occupiedIffReducible`](../../../lean/Surfaces/Surfaces/Geonormal/FibreBlocks.lean#L129) identifies the points used in the index calculation with the reducible fibres.

| Checked theorem | Numerical conclusion |
|---|---|
| `noRuling_four` | `fourCoefficients` proves that the list is a permutation of $[2,1,1]$. A coefficient one forces multiplicity four with only three centres. |
| `noRuling_three` | $p+2N=21$. Two centres are insufficient at 17. At 13 the four centres lie in one fibre whose coefficient sum contradicts the canonical identity. |
| `noRuling_bundle` | The identities give $b=2p^e$ and $M=a(b+2)$, so `noBundle` applies. |
| `noRuling_two` | Oddness of $p^e$ forces a single fibre. For $N=2$ the identities give $2b-1=p^e$. For longer chains `dvdDetOfMulVec` applies the adjugate to prove $2b-1\mid |\det A|$, hence $2b-1$ is a power of $p$. Both cases give $M\equiv4$ modulo $p-1$. |

### 2. Local genus and classification

For [8.3](../singularities.tex#L5), use [theorem_8_3](../../../lean/Surfaces/Surfaces/Geonormal/Theorem83.lean#L64). Steps 1–23 below describe the local algebra and cohomology. Steps 24–44 study ways of supplying the local resolution.

1. **Checked.** From $Dt=1$, [Taylor.split](../../../lean/Surfaces/Surfaces/Geonormal/TaylorSection.lean#L150) constructs the section modulo $t^p$ by the iterated Leibniz rule in degrees below p. No hypothesis on $D^p$ is needed. Lean proves $t$ has nonzero cotangent class and [lifts polynomial relations](../../../lean/Surfaces/Surfaces/Geonormal/TaylorSection.lean#L191) simultaneously.
2. **Checked under the local hypotheses.** [Taylor.local_equations](../../../lean/Surfaces/Surfaces/Geonormal/PowerSeriesPresentation.lean#L315) constructs the surjection from $F[[u,x_1,\ldots,x_{c+1}]]$ to $\widehat R$ and proves that its kernel is generated by $c$ equations $f_i(x)+u^ph_i(u,x)$ with $f_i\in(x)^2$. The [complete intersection input](Global.md#theorem-83) requires a regular sequence generating the kernel. Lean derives its length from the dimension.
3. Write $s=\lfloor p/6\rfloor$ and $J=(t^{2s},x_1,\ldots,x_{c+1})$, where c is the codimension. [Taylor.local_slice](../../../lean/Surfaces/Surfaces/Geonormal/SliceDescent.lean#L129) constructs the ideal. Lean identifies $R/J$ with $F[t]/(t^{2s})$, gives a basis of $J/J^2$ over $R/J$ and checks passage to completion for every $R/J^k$. [Taylor.local_quadratic_count](../../../lean/Surfaces/Surfaces/Geonormal/QuadraticCount.lean#L542) proves the lower bound $2s(\binom{c+1}{2}-c)$ for the degree-two quotient after killing two basis classes. It gives at least $2s$ for $c\ge2$ and for a hypersurface with no quadratic term.
4. **Checked given a short exact Koszul complex and resolution data.** [Taylor.genus_comparison](../../../lean/Surfaces/Surfaces/Geonormal/KoszulComparison.lean#L146) bounds the counted dimension by $p_g$ using the connecting map on sheaf cohomology. This gives $p_g\ge 2s$ in the two cases above. Steps 8–10 supply the pairs and exactness from [surface principalizations](Global.md#theorem-83).
5. **Rank one checked given normalized coordinates and resolution data.** [Slice.rankOne_genus](../../../lean/Surfaces/Surfaces/Geonormal/RankOneGenus.lean#L112) proves $p_g\ge s$ using the independent classes $t^sy,\ldots,t^{2s-1}y$. It requires [normal affine charts and the Koszul sequence for the specified pair](Global.md#theorem-83).
6. **Rank two checked in normalized coordinates.** [RankTwo.presented_typeA](../../../lean/Surfaces/Surfaces/Geonormal/RankTwoGenus.lean#L366) identifies the completed domain with $K[[t,x,y]]/(xy+t^n)$ for some $n\ge3$ when the fiber equation has quadratic term $xy$.
7. **Binary reduction and dichotomy checked conditionally.** [Binary.normalized_slice](../../../lean/Surfaces/Surfaces/Geonormal/BinaryQuadratic.lean#L221) puts the quadratic term in one of the three forms and lifts the coordinates to the original local ring. [Taylor.local_genus](../../../lean/Surfaces/Surfaces/Geonormal/BinaryQuadratic.lean#L374) gives the type A completion or $p_g\ge s$ in every positive codimension, given the [complete intersection and resolution inputs](Global.md#theorem-83) and either integrality of the completion or the differential bound.
8. **Rank-one generation checked.** [Slice.rankOne_generates](../../../lean/Surfaces/Surfaces/Geonormal/RankOneGeneration.lean#L151) proves that $x,t^{2s}$ generate the transformed ideal on a normal principalizing cover. [Binary.Geometry.ofPrincipalization](../../../lean/Surfaces/Surfaces/Geonormal/RankOneGeneration.lean#L197) uses this with the resolution data and short exactness for generating pairs.
9. **Koszul exactness checked.** [Taylor.koszul_shortExact](../../../lean/Surfaces/Surfaces/Geonormal/KoszulExact.lean#L242) proves short exactness when two sections generate the ideal and it has a basis of affine charts with a non-zero-divisor as generator. [Principalization.hasKoszulPair](../../../lean/Surfaces/Surfaces/Geonormal/KoszulExact.lean#L303) now supplies the comparison for a generating pair extending to a conormal basis on an integral principalization of a nonzero ideal.
10. **General pair checked.** [Principalization.general_pair](../../../lean/Surfaces/Surfaces/Geonormal/GeneralPair.lean#L322) chooses two generators extending to a conormal basis. [Taylor.local_genus_of_principalizations](../../../lean/Surfaces/Surfaces/Geonormal/GeneralPair.lean#L390) proves the type A or genus dichotomy in all positive codimensions given the local algebra and proper integral surface principalizations. Lean derives the dimension bound on the exceptional fiber, generation and Koszul exactness.
11. **Minimal presentations checked.** [Taylor.completeIntersection_iff_onePresentation](../../../lean/Surfaces/Surfaces/Geonormal/MinimalPresentation.lean#L144) transfers the regular-sequence condition from one minimal power series presentation to every other one.
12. **Closed-point reduction checked.** [Taylor.surface_point_genus](../../../lean/Surfaces/Surfaces/Geonormal/SurfacePoint.lean#L86) derives the dimension of the stalk, the residue field condition and positive embedding codimension from the geometry. The [completion checklist](Global.md#theorem-83) records the inputs still needed to recover the paper's statement.
13. **Formal double crossing excluded under a differential bound.** [PuncturedDifferentialBound.exclude_node](../../../lean/Surfaces/Surfaces/Geonormal/NodeExclusion.lean#L108) shows that the equation $xy=0$ forces a fiber of $\Omega_{R/K}$ of rank at least three away from the closed point. This gives a route to the theorem without proving the completion is a domain.
14. **Conormal estimate checked.** [Taylor.punctured_of_normal](../../../lean/Surfaces/Surfaces/Geonormal/PuncturedCotangent.lean#L96) derives the bound on the punctured spectrum of a two-dimensional normal local domain from [ResidueDifferentialBound](../../../lean/Surfaces/Surfaces/Geonormal/PuncturedCotangent.lean#L74).
15. **Residue field bounds checked.** [Taylor.differential_rank_le_trdeg](../../../lean/Surfaces/Surfaces/Geonormal/FieldDifferentials.lean#L61) and [Taylor.surface_residue_bound](../../../lean/Surfaces/Surfaces/Geonormal/StalkDifferentials.lean#L102) discharge the field hypotheses. The normal surface theorem now excludes a formal double crossing directly from the surface assumptions.
16. **Principalization from blowup models checked.** [Taylor.SurfaceBlowupModels.principalizations](../../../lean/Surfaces/Surfaces/Geonormal/BlowupPrincipalization.lean#L176) obtains the affine generators from the exceptional divisor and global functions from Hartogs extension. The existence and cohomology of the models remain open.
17. **Punctured spectrum checked.** [Taylor.slice_blowup_iso](../../../lean/Surfaces/Surfaces/Geonormal/PuncturedBlowup.lean#L38) identifies the blowup over the puncture with the puncture itself. [Taylor.slice_blowup_regular](../../../lean/Surfaces/Surfaces/Geonormal/PuncturedBlowup.lean#L93) proves that this open is regular. [Taylor.SliceResolution.model](../../../lean/Surfaces/Surfaces/Geonormal/PuncturedBlowup.lean#L136) then supplies the dense section from a resolution preserving regular opens.
18. **Dimension checked.** [Taylor.slice_blowup_integral](../../../lean/Surfaces/Surfaces/Geonormal/SliceBlowup.lean#L27) and [Taylor.slice_blowup_dim](../../../lean/Surfaces/Surfaces/Geonormal/SliceBlowup.lean#L60) prove that each slice blowup is an integral surface. [Taylor.SliceResolution.dim](../../../lean/Surfaces/Surfaces/Geonormal/PuncturedBlowup.lean#L124) proves dimension two for every resolution preserving regular opens. The resolution data no longer include a dimension bound.
19. **First cohomology checked.** [PointBlowup.h1Equiv](../../../lean/Surfaces/Surfaces/Eff/BlowupComparison.lean#L56) constructs a $K$-linear equivalence for one regular point blowup. [BlowupTower.h1Equiv](../../../lean/Surfaces/Surfaces/Eff/BlowupComparison.lean#L75) proves existence of such an equivalence for the composite. Over a field this transfers finite-dimensionality and dimension once they are known on the reference resolution.
20. **Principalization checked.** [regular_principalize](../../../lean/Surfaces/Surfaces/Eff/RegularPrincipalization.lean#L125) applies the existing point blowup induction to any ideal sheaf on a noetherian integral regular scheme of dimension at most two. [ReferenceResolution.principalize](../../../lean/Surfaces/Surfaces/Geonormal/SliceTower.lean#L63) gives a Cartier pullback and preserves the puncture.
21. **One resolution suffices.** [ReferenceResolution.model](../../../lean/Surfaces/Surfaces/Geonormal/SliceTower.lean#L107) transfers first cohomology to the tower and supplies the proper factor through the slice blowup. [Taylor.genus_of_reference_resolution](../../../lean/Surfaces/Surfaces/Geonormal/SliceTower.lean#L144) applies this construction to every primary slice.
22. **Finiteness checked.** [ReferenceResolution.finite](../../../lean/Surfaces/Surfaces/Geonormal/ResolutionFinite.lean#L147) proves finite-dimensionality over the ground field at a rational closed point. [Taylor.genus_on_resolution](../../../lean/Surfaces/Surfaces/Geonormal/ResolutionFinite.lean#L169) derives the type A completion or the lower bound on [ReferenceResolution.h1Dim](../../../lean/Surfaces/Surfaces/Geonormal/ResolutionFinite.lean#L160) without a separate genus hypothesis.
23. **Resolution independence checked.** [ReferenceResolution.dominate](../../../lean/Surfaces/Surfaces/Geonormal/ResolutionComparison.lean#L40) constructs a tower over one resolution mapping to the other. [ReferenceResolution.h1Dim_eq](../../../lean/Surfaces/Surfaces/Geonormal/ResolutionComparison.lean#L122) identifies their first cohomology dimensions. [Taylor.local_geometric_genus_bound](../../../lean/Surfaces/Surfaces/Geonormal/ResolutionGenus.lean#L39) gives the lower bound for the resulting geometric genus in the branch without a type A completion.
24. **Localization checked.** [ReferenceResolution.ofNeighborhood](../../../lean/Surfaces/Surfaces/Geonormal/LocalResolution.lean#L88) constructs a resolution of the local scheme. [modification_punctured_iso](../../../lean/Surfaces/Surfaces/Geonormal/LocalResolution.lean#L30) proves that the puncture is unchanged. [ReferenceResolution.exists_of_projective_model](../../../lean/Surfaces/Surfaces/Geonormal/LocalResolution.lean#L100) connects the construction to the existing projective resolution input.
25. **Compactification checked.** [normal_projective_model](../../../lean/Surfaces/Surfaces/Geonormal/Compactification.lean#L46) constructs a normal projective model of the same dimension as the affine neighborhood. [ReferenceResolution.exists_of_resolutionExists](../../../lean/Surfaces/Surfaces/Geonormal/Compactification.lean#L81) reduces local resolution to the existing projective resolution assumption. The original surface need not be proper.
26. **Isolation checked.** [singular_finite](../../../lean/Surfaces/Surfaces/Geonormal/SingularLocus.lean#L71) proves finiteness for integral normal surfaces of finite type over a perfect field. For surfaces locally of finite type, [exists_affine_isolated](../../../lean/Surfaces/Surfaces/Geonormal/SingularLocus.lean#L80) finds an affine neighborhood containing no other singularities. The genus bound now reduces to [IsolatedResolutionExists](../../../lean/Surfaces/Surfaces/Geonormal/SingularLocus.lean#L112) together with the local presentation and derivation hypotheses.
27. **First normalized blowup.** [isolated_blowup_step](../../../lean/Surfaces/Surfaces/Geonormal/NormalizedBlowup.lean#L105) constructs an integral normal modification and confines its remaining singular points to the exceptional fiber. Termination remains open.
28. **Conditional termination.** [SingularityRank.resolve](../../../lean/Surfaces/Surfaces/Geonormal/BlowupIteration.lean#L129) constructs a finite sequence of normalized blowups ending in a regular surface given a [SingularityRank](../../../lean/Surfaces/Surfaces/Geonormal/BlowupIteration.lean#L73) in a well-founded order. Constructing such a rank remains open.
29. **Singular branches.** [singularStep_of_blowup](../../../lean/Surfaces/Surfaces/Geonormal/SingularBranch.lean#L87) proves that each transition gives a strict local extension with principal extended maximal ideal. [local_geometric_genus_of_noInfiniteBranch](../../../lean/Surfaces/Surfaces/Geonormal/SingularBranch.lean#L154) derives the dichotomy assuming [NoInfiniteSingularBranch](../../../lean/Surfaces/Surfaces/Geonormal/SingularBranch.lean#L115). Proving this hypothesis remains open.
30. **Jacobian obstruction.** [branch_length_bound](../../../lean/Surfaces/Surfaces/Geonormal/BranchJacobian.lean#L148) bounds the length of a branch with compatible images in a fixed Noetherian local ring of positive characteristic when two derivations have a nonzero initial Jacobian. General termination remains open.
31. **Divisorial case.** [no_divisorial_branch_of_surface](../../../lean/Surfaces/Surfaces/Geonormal/DivisorialBranch.lean#L159) rules out an infinite branch with compatible local maps into a fixed essentially finite type DVR in the surface function field. The initial image must be the image of the surface stalk in this field. [local_model_branch_bound](../../../lean/Surfaces/Surfaces/Geonormal/DivisorialBranch.lean#L128) also bounds lengths for other essentially finite type local domains under the same birationality condition.
32. **Dominating valuation.** [valuation_of_branch](../../../lean/Surfaces/Surfaces/Geonormal/BranchValuation.lean#L145) constructs a valuation dominating every stalk in a hypothetical infinite branch. In positive characteristic over an algebraically closed field, [noInfiniteBranch_iff_noNonDivisorialBranch](../../../lean/Surfaces/Surfaces/Geonormal/BranchValuation.lean#L252) reduces termination to excluding [HasNonDivisorialBranch](../../../lean/Surfaces/Surfaces/Geonormal/BranchValuation.lean#L242).
33. **Residue field checked.** [divisorial_of_transcendental_residue](../../../lean/Surfaces/Surfaces/Geonormal/BranchResidue.lean#L102) forces a proper valuation with transcendental residue to be a DVR essentially of finite type. Hence [ValuedBranch.residue_bijective](../../../lean/Surfaces/Surfaces/Geonormal/BranchResidue.lean#L142) identifies the residue field of a hypothetical infinite branch with the algebraically closed ground field. Termination for these branches remains open.
34. **Exceptional parameters checked.** [parameter_sequence](../../../lean/Surfaces/Surfaces/Geonormal/BranchParameters.lean#L150) gives nondecreasing multiplicative values along the branch. For a Noetherian dominating valuation ring, [eventually_fixed_parameter](../../../lean/Surfaces/Surfaces/Geonormal/BranchParameters.lean#L180) gives a single parameter on all sufficiently late charts, and [fixed_parameter_expansion](../../../lean/Surfaces/Surfaces/Geonormal/BranchParameters.lean#L232) gives polynomial approximations to every finite order. Neither result establishes termination.
35. **Noetherian valuation case.** [union_eq_valuation](../../../lean/Surfaces/Surfaces/Geonormal/BranchUnion.lean#L126) identifies the valuation ring with the union of the branch stalks. By [stable_generates](../../../lean/Surfaces/Surfaces/Geonormal/BranchUnion.lean#L134), the stable exceptional parameter generates its maximal ideal.
36. **Formal curve checked.** In positive characteristic over an algebraically closed field, [quotient_onto](../../../lean/Surfaces/Surfaces/Geonormal/BranchCompletion.lean#L153) and [formal_curve](../../../lean/Surfaces/Surfaces/Geonormal/BranchCompletion.lean#L166) give surjections from sufficiently late stalks onto all finite valuation quotients and from their completions onto the completed DVR. The kernel in the completion is a nonzero prime contracting to zero in the stalk.
37. **Compatible curves checked.** For a Noetherian dominating valuation ring, [curve_comap](../../../lean/Surfaces/Surfaces/Geonormal/BranchTransform.lean#L94) identifies the contraction of the next curve ideal with the current ideal. By [curve_division](../../../lean/Surfaces/Surfaces/Geonormal/BranchTransform.lean#L160), dividing a pulled-back equation by the exceptional parameter gives another equation of the curve.
38. **Orders along the branch checked.** On a stable tail, [curve_iff_orders](../../../lean/Surfaces/Surfaces/Geonormal/BranchTransform.lean#L234) characterizes curve equations by vanishing to order at least $k$ after $k$ transitions for every $k$. By [eventual_unit](../../../lean/Surfaces/Surfaces/Geonormal/BranchTransform.lean#L256), every other element becomes a power of the parameter times a unit on a later completed chart.
39. **Differentials on completed charts checked.** By [hat_differential_onto](../../../lean/Surfaces/Surfaces/Geonormal/BranchDifferentials.lean#L109), the original differentials generate those of the completion in positive characteristic with perfect residue field. For a stable branch with Noetherian valuation ring, [curve_local_rank](../../../lean/Surfaces/Surfaces/Geonormal/BranchDifferentials.lean#L248) bounds the rank of the differential fiber at the formal curve by two.
40. **Conormal sequence checked.** The residue field at the formal curve prime has a nonzero differential by [curve_differential](../../../lean/Surfaces/Surfaces/Geonormal/BranchConormal.lean#L203). Formal smoothness gives injectivity of the conormal map, and [curve_principal](../../../lean/Surfaces/Surfaces/Geonormal/BranchConormal.lean#L221) proves that the localized maximal ideal is principal.
41. **Generic regularity checked.** The Cohen–Macaulay dimension formula gives height one for the formal curve prime. Under the Noetherian valuation hypothesis, [curve_regular](../../../lean/Surfaces/Surfaces/Geonormal/BranchConormal.lean#L284) proves that its local ring is regular of dimension one on every stable chart. Regularity at a later closed point remains open.
42. **Principalization of the extended ideal checked.** After [clear_principal_prime](../../../lean/Surfaces/Surfaces/Geonormal/BranchPrincipal.lean#L46) clears a common denominator, [eventually_principal](../../../lean/Surfaces/Surfaces/Geonormal/BranchPrincipal.lean#L155) gives one original equation whose pullback generates the extended ideal on all sufficiently late charts.
43. **Saturation checked.** By [curve_saturation](../../../lean/Surfaces/Surfaces/Geonormal/BranchPrincipal.lean#L243), saturating this extension by all nonzero elements of the new uncompleted chart recovers its formal curve ideal. By [eventually_uniformizer](../../../lean/Surfaces/Surfaces/Geonormal/BranchPrincipal.lean#L334), one fixed equation pulls back to a uniformizer at every sufficiently late curve prime.
44. **Bound for saturation checked.** For each intermediate chart, [curve_power_bound](../../../lean/Surfaces/Surfaces/Geonormal/BranchPrincipal.lean#L355) gives a further stage where one power of the exceptional parameter carries every pulled-back curve equation into the extended original ideal.

[crepant_of_slices](../../../lean/Surfaces/Surfaces/Geonormal/MainResults.lean#L98) derives the contradiction in Corollary 8.5 using [positive_genus_bound](../../../lean/Surfaces/Surfaces/Geonormal/MainResults.lean#L42). The [main proof](Global.md#theorem-81) counts the curves over a single singular point for smoothness and over a pair of points for uniqueness. The K3 and splitting hypotheses enter different conclusions.

For [8.6](../singularities.tex#L159) prove the minor of size $p-2$ has determinant of absolute value $p-1$. The finite-height input is $\rho\le22-2h$ and the supersingular input is a rank-22 lattice with discriminant group $(\mathbb Z/p)^{2\sigma}$. Check the outputs at 13, 17 and 19 in order. The finite-height upper bounds are 4, 2 and 1, and the Artin invariant bounds are 5, 3 and 2.

### 3. The genus-one branch and the global proof

[Proposition 4.3](../local-genusone.tex#L90) concerns good Jacobian reduction over an excellent equal-characteristic DVR with separably closed residue field and reduced special fibre. Write $[k_0:k]=p^n$ for its field of constants. Complete the base using 4.2, lift a parameter to construct the splitting DVR, and identify the conductor $\pi^b B$ by finite duality. Shifted monomials give $b\ge n(p-1)$. If $n=0$ the model is smooth and $b=0$. For $n=1$ maximize the order $m$ of a lift difference and use the resulting basis to prove $b=(p-1)m$. Thus $0<b<2(p-1)$ implies $n=1$ and $b=p-1$. Record the equality criterion separately. [Remark 4.4](../local-genusone.tex#L161) computes Smith exponents and is optional for 5.13.

[LocalBounds.small](../../../lean/Surfaces/Surfaces/Geonormal/AdditiveReduction.lean#L26) proves the final numerical implication of 4.3 from three explicit hypotheses. They are $n=0\Rightarrow b=0$, $n(p-1)\le b$ and $n=1\Rightarrow(p-1)\mid b$. The DVR arguments establishing these hypotheses remain open.

For [Proposition 5.13](../genusone.tex#L442), Lean checks both numerical branches.

* **Potentially good reduction.** [GoodChange](../../../lean/Surfaces/Surfaces/Geonormal/AdditiveReduction.lean#L63) records the allowed discriminant valuations of 5.9, the tame degree and weight formulas, $b_P\le1$ and the identity $b'+w_X=db_P+w_J$ of 5.11. The [upper bound](../../../lean/Surfaces/Surfaces/Geonormal/AdditiveReduction.lean#L86) gives $b'\le2d-1\le11$. For $p\ge11$ a positive $b'$ lies below $2(p-1)$, so 4.3 gives $n=1$ and $b'=p-1$. The [alternative](../../../lean/Surfaces/Surfaces/Geonormal/AdditiveReduction.lean#L95) uses [additiveBound](../../../lean/Surfaces/Surfaces/Geonormal/AdditiveReduction.lean#L46) and the seven discriminant values to force $p=11$, $\delta=10$, $d=6$, $b_P=w_X=1$ and $b'=10$. Thus [$b'=0$ for $p\ge13$](../../../lean/Surfaces/Surfaces/Geonormal/AdditiveReduction.lean#L109).
* **Potentially multiplicative reduction.** With $a=b$ and $b+w_X=2b_P+1$, the [degree-two calculation](../../../lean/Surfaces/Surfaces/Geonormal/AdditiveReduction.lean#L117) gives $a\le3<p-1$.

The geometric steps still require a rational point of the base, the tame model and fibre hypotheses, the smoothness criterion of 4.3 or the cycle description of 5.7, and descent via 5.12. The proof of Theorem 7.6 now takes [local data on the closed fibres](Global.md#proposition-52) and derives geometric normality by Proposition 5.2.

The [assembly of 7.6](Global.md#theorem-76) uses the original surface over F-finite fields. In other fields, supply a projective model over a finitely generated subfield. Lean derives the surface and canonical hypotheses on the model. The case hypotheses remain open over F-finite separably closed fields.

### 4. Examples and applications

- Prove [C](Results.md#result-c) with 3.3, 8.2 and 6.5. For [D](Results.md#result-d), the sum of blowup centre degrees is at most nine. Handle positive first cohomology via BT22, 5.7 and the ruled formula $K_Z^2=8-8h^1(B,\mathcal O_B)$. In [11.1](../applications.tex#L6), use 6.4 to reduce the singular centre case to an A₄ chain. Apply 8.7 to identify the ideal $(x,y)$, then show the inner curves force exceptional intersection at least two, contradicting nefness.
- For [E](../intro.tex#L81), first prove the independent index lemma. A unique geometric singularity determines a closed point of purely inseparable degree, so the index is a p-power. Hau13, 5.1(iii) bounds its p-part by divisibility into $\chi=2$. The proof uses B(2) and D(2) only.
- For [F](../applications.tex#L121), show that smoothness of the closed fibre suffices by flatness, finite presentation and properness. Cases (1)–(3) use D to reduce to numerical triviality, then B, C or constancy of the Euler characteristic. In (4), lift parameters at each closed point of the special surface. Use the flat quotient and henselian finite factor to produce a generic zero-cycle of the same degree. Prove $\operatorname{ind}(X_K)\mid\operatorname{ind}(X_0)$ and apply E. No equality of indices or regularity of the base is required.
- Work on A(2) and B(3) independently of the universal proofs. For B(3), a witness satisfying the hypotheses and nonsmoothness suffices once 8.1(3) is available. For the full Example 10.1 also prove the fibration and treat 5, 7 and 11. Keep the mixed characteristic lift and the nonrational singularities as separate outputs.

## Proof review and reproduction

Use explicit arguments for the cited theorems that have no checked implementation in this plan. Keep geometric constructions specific to the paper as named proof obligations. In particular, a conditional theorem may take a comparison theorem of LLR04 or a classification result of BM77 as input. If it also takes the local discrepancy bound, the exclusion in 7.5 or the genus bound in 8.3, record each of those as unfinished work on the manuscript itself.

Before declaring any public result complete, check the following.

1. Compare its expanded type with the linked statement, including the field of definition, all characteristic restrictions, the constants hypothesis and each conclusion. Record every remaining mathematical parameter and inspect the fields of any bundled hypothesis.
2. Check the dependencies for circularity. In particular, prove 8.1 without using B(3), and use 8.1 only after constructing the characteristic-19 special fibre for 10.2. For E and F use the relevant universal clauses without importing the examples.
3. Run the file in the specified Lean environment, inspect `#print axioms` and reject placeholders or additional axioms. Check the declaration types even when the axiom report is clean. Record upgrades to the project revisions with the new audit.

### Checked environment

| Component | Revision used |
|---|---|
| Repository base commit | `a1b70f8a52c44dca1d9c6c2c9244b99f36d7601c` |
| Lean | `leanprover/lean4:v4.37.0-rc1` |
| mathlib | `31ce06eaadf4a200c0e1407c5f10953cf606b8f8` |
| TauCeti | `5b5d5152e4ad63b4ce6da9c1ba84c74226026aa4` |

The following commands record the previous audit from the repository root. Resume them only after the bounded import and single-file checks above succeed, using the same memory limit for the build and audit. The check uses the compiled dependencies in your working tree, including the local normality modules.

```bash
cd lean/Surfaces
lake build Surfaces.Geonormal.MainResults Surfaces.Geonormal.BranchPrincipal
lake env lean -DautoImplicit=false -DwarningAsError=true ../../papers/geonormal/lean-blueprint/Targets.lean
```

The blueprint is independent of the LaTeX build.
