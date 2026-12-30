# Formalizing the main results of Eff

[Revised manuscript](../../papers/eff/main.tex) · [PDF](../../papers/eff/main.pdf) · [Implementation record](EFF_STATUS.md) · [Assumption audit](EFF_ASSUMPTIONS.md) · [Public module](Surfaces/Eff.lean)

This plan follows the December 28 manuscript at commit `a8ca400`.
The revision keeps the main conclusions and clarifies proofs in Sections 3, 5
and 6. Preserve the public Lean statements and check where the revised
arguments can remove hypotheses. The paper describes the formalization as
[conditional](../../papers/eff/main.tex#L519).

**Milestones 1–3 checked in the working tree on December 29.** Lean
proves Case C for all odd primes without a general resolution argument.
The [revision review](EFF_STATUS.md#december-revision-of-the-proof) records the
scope of the new intermediate results. The [audit](EFF_STATUS.md#audit)
covered 8,233 declarations in 835 modules. These checks include uncommitted
sources. The [Geonormal checks](#3-reuse-the-verified-results-in-geonormal-76) cover the revised inputs to 7.6.

## Public statements

For 1.1 let $X/k$ be a regular projective surface with
$H^0(X,\mathcal O_X)=k$, $K_X\equiv0$ and $p=\operatorname{char}k>0$.
Write $L$ for any numerically trivial line bundle. The status column records
the [previously checked interfaces](EFF_STATUS.md#public-results).

| Paper | Target | Lean status |
| --- | --- | --- |
| [1.1(A)](../../papers/eff/main.tex#L139) | Geometrically normal implies $12K_X\sim0$. | Conditional [`caseA`](Surfaces/Eff/CaseA.lean) |
| [1.1(B)](../../papers/eff/main.tex#L144) | Geometrically nonnormal with nontrivial Albanese implies either $p=2$ and $12K_X\sim0$, or $p=3$ and $6K_X\sim0$. | Conditional [`caseB`](Surfaces/Eff/CaseB.lean#L105) |
| [1.1(C)](../../papers/eff/main.tex#L145) | Geometrically nonnormal with trivial Albanese implies $K_X\sim0$ for $p\ge7$ and $pK_X\sim0$ for $p=2,3,5$. | Unconditional [for odd primes](Surfaces/Eff/CaseCOdd.lean#L90), conditional [at two](Surfaces/Eff/StrictInputs.lean#L36) |
| [1.2](../../papers/eff/main.tex#L157) | Allow larger constants and characteristic zero. Prove $60K_X\sim0$ and $12K_X\sim0$ if $p\ne5$. | Conditional [`uniform_bound`](Surfaces/Eff/Main.lean) |
| [1.3](../../papers/eff/main.tex#L167) | Construct a geometrically nonnormal surface of canonical order five over $\mathbb F_5(s_1,s_2)$. | Unconditional [`order_five_unconditional`](OrderFive.lean) |
| [1.4](../../papers/eff/main.tex#L177) | Over separably closed $k$, prove the Albanese fibration, the isomorphism in dimension two and the diagonal quotient in dimension one. | Conditional [`albanese_structure`](Surfaces/Eff/AlbaneseStructure.lean) for a given Albanese map |
| [1.5](../../papers/eff/main.tex#L191) | In (C) assume only $-K_X$ nef. Prove the same exponents for every $L$. | Conditional [`Strict.nef_of_two`](Surfaces/Eff/StrictInputs.lean#L86) |
| [1.6](../../papers/eff/main.tex#L205) | Trivial Albanese, any characteristic, $K_X\equiv0$. Orders of $L$ lie in $\{1,2\}$ with $p$ also allowed for $p=3,5$. The least uniform exponent is 30. | Conditional [upper bound](Surfaces/Eff/Picard.lean), unconditional [necessary divisibility](OrderFive/Optimal.lean#L86) |
| [1.7](../../papers/eff/main.tex#L257) | For a geometrically integral regular projective variety with exact constants, twist a line of order $p$ trivial on the geometric normalization. Prove regularity, projectivity, exact constants over $k(t)$, canonical comparison, line trivialization and geometric nonreducedness. | Unconditional [`Twist.twisted_cover`](Surfaces/Eff/TwistedCover.lean) in arbitrary dimension |

## What may be assumed

Keep missing mathematical results as explicit arguments. Inspect the fields
of each structure and the fields of definition over which it is quantified.
A clean axiom report does not discharge those arguments. Distinguish a proof
of a public conclusion from a proof of every intermediate result in the paper.

* [`Strict.main_of_points`](Surfaces/Eff/StrictInputs.lean#L122) and
  [`Strict.nef_of_two`](Surfaces/Eff/StrictInputs.lean#L86) are the starting points
  for reducing assumptions. Keep [`main_theorem`](Surfaces/Eff/Main.lean)
  and its existing callers working. Compare new results against the
  [branch table](EFF_ASSUMPTIONS.md#sufficient-inputs-by-branch).
* [`geometry_iff_resolution`](Surfaces/Eff/CanonicalExists.lean#L72)
  identifies `SurfaceGeometry F` with `SurfaceResolution F`. For
  `SurfaceGeometryIn p` this is required over **every** field of
  characteristic $p$ in the same universe. Canonical existence,
  [Stein factorization](Surfaces/Eff/SteinProof.lean) and
  [bounded blowdowns](Surfaces/Eff/BoundedBlowdowns.lean) are proved.
* [Red 1.2](Surfaces/Eff/BranchTermination.lean#L62) gives geometric
  integrality for the anti-nef case at $p\ge7$. Use `regularCase` directly.
  Its proof does not assume general resolution. Keep the separate
  [Red proof record](RED_PLAN.md) for the local double point argument.
* Record each remaining classification, resolution, elimination, Abel map
  or Albanese input with its Lean type and consumers. When Lean takes a
  different route, describe the common conclusion and record any stronger
  manuscript assertion still open. Use no global axioms or placeholders.

## Milestones

### 1. Verify Case C in odd characteristic

These checks passed. Keep the earlier conditional interfaces for existing callers.

| File | What to verify |
| --- | --- |
| [OddCoverResolution](Surfaces/Eff/OddCoverResolution.lean) | Check `HeightCover.resolve_odd` and `AlphaCover.resolve_odd` using double point descent for $p>2$. Check `cover_program` on an already regular model. Keep the finite Frobenius assumption local to `full_resolution_odd`. |
| [CaseCFive](Surfaces/Eff/CaseCFive.lean) | Check `line_power_ge_five`, `normalized_ge_five`, `line_trivial_ge_seven` and `caseC_ge_five`. Test the first power bound at $p=5$ and triviality at $p=7$ without Albanese or general resolution arguments. |
| [OddIndex](Surfaces/Eff/OddIndex.lean) | Check the vanishing and triviality estimates at the positive endpoint, including the equality case. |
| [OddCoverRuling](Surfaces/Eff/OddCoverRuling.lean) | Check the exclusion of the extra cover in odd characteristic, the exceptional ruling and the split boundary case. |
| [CaseCOdd](Surfaces/Eff/CaseCOdd.lean) | Check `line_power_odd` for arbitrary $L$ and `caseC_odd` for $\omega_X$. Test $p=3$ with trivial Albanese. Verify descent from the finite model to the original field. |

[Surfaces.Eff](Surfaces/Eff.lean) exports the new proofs.
[EffAudit](EffAudit.lean#L734) applies them to arbitrary lines and the
canonical class at 3, 5 and 7. The [strict Case C proof](Surfaces/Eff/StrictInputs.lean#L36)
uses auxiliary inputs only in characteristic two. For [1.5](Surfaces/Eff/StrictInputs.lean#L86)
the numerically nontrivial branch still uses surface geometry.
Cases A and B retain their own hypotheses in the combined theorem.

### 2. Compare the revised proofs with Lean

The [comparison with the December revision](EFF_STATUS.md#december-revision-of-the-proof)
records the statements formalized in Sections 3, 5 and 6 and the remaining gaps.

#### Height one and conic torsors

* [3.8(2)](Surfaces/Eff/CanonicalTorsorHeight.lean#L41) now covers a resolved
  surface change and all effective twists. [The descent proof](Surfaces/Eff/RulingRoot.lean#L33)
  in the ruling branch uses this calculation for $j=1$.
  The arbitrary-dimensional version and 3.8(1) remain open.
* For [3.13 and 3.14](EFF_STATUS.md#relative-intersection-and-the-ruling),
  Lean proves the numerical criterion and obtains a cover killing numerical
  lines under additional hypotheses. Keep the Stein factor identities,
  generic nonsmoothness and geometric genus assertion as separate targets.
* [3.15](Surfaces/Eff/RuledEquality.lean#L42) is checked for a supplied
  contraction sequence preserving fiber degrees. The remaining comparison
  is to construct this sequence from the paper's MMP.

#### Case B and the Albanese morphism

[The refined bound](Surfaces/Eff/CaseBComponent.lean#L28) keeps the
multiplicity and degree of a horizontal component when descending to $X$.
The [section argument](Surfaces/Eff/RulingBound.lean#L83) for an isolated
component uses [5.3](../../papers/eff/main.tex#L1756) only in degree one.
The second column gives the bound on the pulled-back canonical class.

| Configuration | Exponent on the resolution | Exponent on $X$ |
| --- | ---: | ---: |
| $p=3$, section with $m=1$ | 2 | 6 |
| $p=2$, distinct sections | 1 | 2 |
| $p=2$, section with $m=2$ | 6 | 12 |
| $p=2$, bisection, by the degree-two norm | 2 | 4 |

[The proof of the exponent](Surfaces/Eff/CaseB.lean#L105) is independent of
[the second fibration and quotient](EFF_STATUS.md#horizontal-components-in-case-b).
Keep the full geometric assertions of [5.2](../../papers/eff/main.tex#L1697)
and existence of the Albanese map separate.

### 3. Reuse the verified results in Geonormal 7.6

**Checked.** The [Geonormal audit](../../papers/geonormal/lean-blueprint/Targets.lean)
prints the inputs and types of 7.6, A(1) and B(1–2) and checks their axioms.

* [Theorem 7.6](Surfaces/Geonormal/Theorem76.lean#L154) uses `canonicalExists`
  on the model and specializes `line_trivial_ge_seven` to the canonical class
  over the original and reduced fields.
* [The case split](Surfaces/Geonormal/NonnormalCases.lean#L128) applies
  `regularCase` to `num.nef_neg` and `line_trivial_ge_seven` to every
  numerically trivial line. [Vanishing](Surfaces/Geonormal/Vanishing.lean#L109)
  applies `regularCase` to the auxiliary cover over the rational function field.
* [Rank-one exclusion](Surfaces/Geonormal/NonnormalCases.lean#L99) uses
  `resolutionTheory_iff_resolution`. Theorem 7.6 requires `SurfaceResolution`
  only over algebraic closures of F-finite separably closed fields of
  characteristic $p$. The [other inputs](../../papers/geonormal/lean-blueprint/Global.md#open-inputs-to-76)
  remain conditional.
* [Crepancy](Surfaces/Geonormal/MainResults.lean#L67) separately requires
  resolution over the algebraic closure of the original field for A(1)
  and B(1–2). The local resolution input of 8.3 is unchanged.

### 4. Preserve the other proofs and examples

* **Common conventions.** Use [`RegularSurface`](Surfaces/Red/Statements.lean),
  [`ProjectiveSurface` and `numTrivial_mk`](Surfaces/Eff/Statements.lean)
  and [`LineBundleClass` powers](Surfaces/Eff/Powers.lean). Express $nK_X\sim0$
  as `mk ω ^ n = 1`. Test numerical triviality on all integral closed curves.
  Preserve [field and modification injectivity](Surfaces/Eff/Descent.lean).
  In [finite descent](../../papers/eff/main.tex#L573), the norm kills a
  pullback kernel by the degree, whereas height one kills it by $p$.
* **Case A and the uniform bound.** Retain the [rational or crepant
  argument](../../papers/eff/main.tex#L1567) and the
  [normal-case inputs](EFF_STATUS.md#inputs-for-the-normal-case).
  Use the smooth exponent over the algebraic closure in the crepant
  and characteristic-zero cases. For 1.2 pass to the finite constant field,
  preserving regularity, projectivity, degrees and the canonical class.
  Finite duality uses a nonzero linear functional even when the trace
  vanishes. Test the exceptional factor five separately.
* **Twisted cover.** Keep [7.1](../../papers/eff/main.tex#L2327)
  independent of surface resolution. For [7.2](../../papers/eff/main.tex#L2404)
  use `regularCase` on $X/k$ and on the twisted cover over $k(t)$.
  For a nontrivial $L$, the power bound gives exact order $p$.
  [`normalized_ge_five`](Surfaces/Eff/CaseCFive.lean#L94) gives pullback
  triviality over a finite witness field. Verify the use of this model in
  the geometric nonreducedness argument.
  Check the dimension, constants and canonical class of the cover before
  applying the second integrality result.
* **Picard bound.** Keep the [normal-case cardinality bound](Surfaces/Eff/Picard.lean#L70)
  separate from Case C. Review the Noether formula and Albanese base change
  inputs to [`picard_bound`](Surfaces/Eff/Picard.lean). A proof about
  $\omega_X$ alone cannot replace the argument for every $L$.
* **Sharpness.** Reuse [the diagonal quotients](Surfaces/Eff/DiagonalCanonical.lean#L63)
  of [8.4](../../papers/eff/main.tex#L2509), [the order-five surface](OrderFive.lean)
  of [8.5](../../papers/eff/main.tex#L2579) and [the cuspidal products](Surfaces/Eff/CuspExample.lean)
  of [8.6](../../papers/eff/main.tex#L2763).
  The [optimality proofs](OrderFive/Optimal.lean) give unconditional
  divisibility by 60 for universal canonical exponents and by 30 for
  universal Picard exponents in universe zero. Claim least exponents only
  with the corresponding upper bounds.

## Verification at each milestone

1. Use the pinned [Lean toolchain](lean-toolchain) and
   [Lake manifest](lake-manifest.json). For this workstation, establish an
   OS-enforced 8 GiB limit for the whole job with swap disabled for that job.
   Use one worker and one target at a time. Stop if the limit cannot be
   enforced or is reached. Begin with an import of a previously built module.
2. Build the affected modules incrementally in dependency order. Check that
   every new source is tracked and imported through the public entry point
   before reporting a reproducible result. Preserve existing theorem names
   as wrappers when introducing weaker hypotheses.
3. Extend the existing [Eff audit](EffAudit.lean). Check the expanded types,
   source coverage, and `#print axioms` for the new results. Permit only
   `propext`, `Classical.choice` and `Quot.sound`. Run the
   [relevant audits](README.md#building-and-checking) with warnings as errors
   under the same limit. Include [OrderFiveAudit](OrderFiveAudit.lean)
   for sharpness and [Geonormal targets](../../papers/geonormal/lean-blueprint/Targets.lean)
   when changing the consumers.
4. Record the tested revision, commands, remaining hypotheses and any
   failed checks in [EFF_STATUS.md](EFF_STATUS.md) and
   [EFF_ASSUMPTIONS.md](EFF_ASSUMPTIONS.md). Keep earlier audit counts
   attached to their own run. A source review alone cannot update them.
