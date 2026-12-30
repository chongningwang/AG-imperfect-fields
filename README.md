# Regular surfaces over imperfect fields

When does a regular projective surface with numerically trivial canonical
class remain integral or normal after base change? How large can the order of
that class be? This repository collects [three surface papers and a related
paper on ramification and genus change for curves](#papers). It records
[which surface results have been formalized in Lean](#main-results) and the
[formalization plan for curves](papers/ramification/lean-blueprint/README.md).

## Main results

Let $X$ be a regular projective surface over a field $k$ of characteristic
$p$. Unless stated otherwise, assume $H^0(X,\mathcal O_X)=k$ and
$K_X\equiv 0$. Write $A=\mathrm{Alb}_{X/k}$. A **conditional** proof uses
additional geometric hypotheses. The [Red proof record](lean/Surfaces/RED_PLAN.md) explains the unconditional argument.
The [Eff audit](lean/Surfaces/EFF_ASSUMPTIONS.md#sufficient-inputs-by-branch) lists the hypotheses still needed for Eff.

| Result | Hypotheses | Conclusion | Lean proof status |
| --- | --- | --- | --- |
| [Red 1.2](papers/red/main.tex#L99) | $p\ge 7$, $-K_X$ nef | $X$ is geometrically integral. [Counterexample at $p=5$](papers/red/main.tex#L1089). | [Unconditional](lean/Surfaces/Surfaces/Eff/BranchTermination.lean) |
| [Geonormal, Theorem A](papers/geonormal/intro.tex#L11) | $p\ge 13$ | $X_{\bar k}$ is normal and strongly $F$-regular. [Normality fails at $p=11$](papers/geonormal/counterexample.tex). | [Example at $p=11$](lean/Geonormal/README.md#proposition-propp11-at-p--11) checked. The bound remains open in Lean. |
| [Geonormal, Theorem B](papers/geonormal/intro.tex#L21) | $p\ge 13$ | For $p\ge 23$, $X$ is smooth over $k$. If $X$ is not smooth, then $p\in\{13,17,19\}$ and $X_{\bar k}$ has a unique singularity of type $A_{p-1}$. [All three cases occur](papers/geonormal/sharpness.tex). | [Example at $p=19$](lean/Geonormal/README.md) checked. The classification remains open in Lean. |
| [Eff 1.1(A)](papers/eff/main.tex#L139) | $p>0$, geometrically normal | $12K_X\sim 0$. | [Conditional](lean/Surfaces/Surfaces/Eff/CaseA.lean#L40) |
| [Eff 1.1(B)](papers/eff/main.tex#L139) | $p>0$, geometrically non-normal, $\dim A>0$ | Either $p=2$ and $12K_X\sim 0$, or $p=3$ and $6K_X\sim 0$. | [Conditional](lean/Surfaces/Surfaces/Eff/CaseB.lean#L105) |
| [Eff 1.1(C)](papers/eff/main.tex#L139) | $p>0$, geometrically non-normal, $\dim A=0$ | $K_X\sim 0$ for $p\ge 7$ and $pK_X\sim 0$ for $p=2,3,5$. | [Unconditional for odd primes](lean/Surfaces/Surfaces/Eff/CaseCOdd.lean#L90), [conditional at two](lean/Surfaces/Surfaces/Eff/StrictInputs.lean#L36) |
| [Eff 1.2](papers/eff/main.tex#L157) | Any characteristic, even without $H^0(X,\mathcal O_X)=k$ | $60K_X\sim 0$ in general and $12K_X\sim 0$ if $p\ne 5$. | [Conditional](lean/Surfaces/Surfaces/Eff/Main.lean#L63) |
| [Eff 1.3](papers/eff/main.tex#L167) | $k=\mathbb F_5(s_1,s_2)$ | A [geometrically non-normal example](papers/eff/main.tex#L2579) has $\mathrm{ord}(K_X)=5$. | [Unconditional](lean/Surfaces/OrderFive.lean#L48) |
| [Eff 1.4](papers/eff/main.tex#L177) | $p>0$, $k$ separably closed | $X\to A$ is a fibration. It is an isomorphism if $\dim A=2$. If $\dim A=1$, $X$ is a diagonal quotient of $A$ times a fiber. | [Conditional](lean/Surfaces/Surfaces/Eff/AlbaneseStructure.lean#L57) for a given Albanese map. |
| [Eff 1.5](papers/eff/main.tex#L191) | $p>0$, geometrically non-normal, $\dim A=0$. Replace $K_X\equiv 0$ by $-K_X$ nef. | Every numerically trivial line bundle $L$ satisfies $L\sim 0$ for $p\ge 7$ and $pL\sim 0$ for $p=2,3,5$. | [Conditional](lean/Surfaces/Surfaces/Eff/StrictInputs.lean#L86) |
| [Eff 1.6](papers/eff/main.tex#L205) | Any characteristic, $\dim A=0$ | Every numerically trivial line bundle $L$ satisfies $30L\sim 0$. The uniform exponent $30$ is optimal. | The [upper bound](lean/Surfaces/Surfaces/Eff/Picard.lean#L82) is conditional. Lean proves unconditionally that [every uniform exponent is divisible by $30$](lean/Surfaces/OrderFive/Optimal.lean#L86). |
| [Eff 1.7](papers/eff/main.tex#L257) | $p>0$, geometrically integral, any dimension, no restriction on $K_X$. A line bundle of order $p$ becomes trivial on the normalization of $X_{\bar k}$. | The twisted $\mu_p$-cover over $k(t)$ is regular, projective and geometrically non-reduced. | [Unconditional](lean/Surfaces/Surfaces/Eff/TwistedCover.lean#L102) |

The [geometric normality criterion](lean/Surfaces/NORMALITY.md) used in Eff
has an [unconditional Lean proof](lean/Surfaces/Surfaces/Inseparable/Normality/Scheme.lean#L70).
For any scheme over a field of characteristic $p>0$, normality over $k^{1/p}$
implies normality after every field extension.

## Papers

| Paper | Authors | Files |
| --- | --- | --- |
| **Red** · Geometric singularities of regular surfaces with nef anti-canonical divisors over imperfect fields | Chongning Wang and Lei Zhang | [PDF](papers/red/main.pdf) · [LaTeX](papers/red/main.tex) · [arXiv:2604.05293](https://arxiv.org/abs/2604.05293) |
| **Eff** · Effective nonvanishing for K-trivial regular surfaces over imperfect fields | Jingshan Chen, Chongning Wang, and Lei Zhang | [PDF](papers/eff/main.pdf) · [LaTeX](papers/eff/main.tex) · [arXiv:2610.09542](https://arxiv.org/abs/2610.09542) |
| **Geonormal** · Geometric normality and smoothness of regular surfaces with numerically trivial canonical class over imperfect fields | Chongning Wang | [Draft PDF](papers/geonormal/main.pdf) · [LaTeX](papers/geonormal/main.tex) |
| **Ramification** · Riemann–Hurwitz and Geometric Singularities via Arithmetic Tensor Geometry | Chongning Wang | [Draft PDF](papers/ramification/main.pdf) · [LaTeX](papers/ramification/main.tex) · [Lean code](lean/Ramification/README.md) · [Blueprint](papers/ramification/lean-blueprint/README.md) |

**Geonormal is a work in progress.** The author is checking and revising
its AI-assisted proofs. The [verification archive](papers/geonormal/verification-scripts.zip)
contains checks for the [characteristic-11 counterexample](papers/geonormal/p11/README.md)
and the [other examples and lift](papers/geonormal/smooth/README.md).

The separate [Lean 4 blueprint](papers/geonormal/lean-blueprint/README.md)
tracks [65 manuscript entries](papers/geonormal/lean-blueprint/Results.md).
From resolved conductor data, Lean derives the [rank-one numerical conditions](lean/Surfaces/Surfaces/Geonormal/RankOneSetup.lean#L217) for p ≥ 7 and the
[section and degree bounds in Lemma 7.4](lean/Surfaces/Surfaces/Geonormal/RankOneSetup.lean#L227) for p ≥ 13.
For a ruling over a genus-zero base it [contracts vertical curves away from the section](lean/Surfaces/Surfaces/Geonormal/SectionContraction.lean#L113).
It constructs [total transforms](lean/Surfaces/Surfaces/Geonormal/TotalTransforms.lean),
[proves simple normal crossings for the reduced fibre support](lean/Surfaces/Surfaces/Geonormal/FibreReduction.lean#L181),
[derives the rank equality from Picard number one](lean/Surfaces/Surfaces/Geonormal/PicardNumber.lean#L112),
[identifies the unique surviving component](lean/Surfaces/Surfaces/Geonormal/ContractedComponents.lean#L100),
[groups the centres by fibre](lean/Surfaces/Surfaces/Geonormal/FibreIncidence.lean#L608)
and proves the [exceptional lattice formula in Proposition 7.5](lean/Surfaces/Surfaces/Geonormal/LocalKernels.lean#L222)
under explicit geometric hypotheses. The [long-chain argument](lean/Surfaces/Surfaces/Geonormal/CoverExclusion.lean#L38)
derives the lifted columns given a local square root and comparison data.
[Both assertions of Proposition 7.5](papers/geonormal/lean-blueprint/Assumptions.md#checked-in-phase-8)
are checked under geometric hypotheses. Lean also checks the
[global normality and smoothness implications](papers/geonormal/lean-blueprint/Global.md)
under explicit field, surface and singularity hypotheses.

The conditional proofs of [Geonormal, Theorem A(1)](lean/Surfaces/Surfaces/Geonormal/MainResults.lean#L243)
and [Theorem B(1–2)](lean/Surfaces/Surfaces/Geonormal/MainResults.lean#L259) use the local genus bound below.
The [smoothness proof for $p\ge23$](lean/Surfaces/Surfaces/Geonormal/MainResults.lean#L213)
only needs the exceptional chain types and curve count after crepancy.

[Geonormal, Theorem 8.3](lean/Surfaces/Surfaces/Geonormal/Theorem83.lean#L64) is checked with one extra hypothesis.
The spectrum of the local ring at the singular point must admit a regular modification.
Lean proves that the completed singularity has a type A equation or that
the geometric genus is at least $\lfloor p/6\rfloor$.

## Examples

Lean checks all four surface constructions. Both characteristic-five examples
are unconditional. For Eff 1.3, Lean verifies [duality for the canonical line
bundle](lean/Surfaces/OrderFive/Comparison.lean#L72). The two Geonormal examples
still use an explicit adjunction hypothesis for the canonical sheaf.

| Construction | Base field | Lean statement for the canonical sheaf |
| --- | --- | --- |
| [Red, Theorem 6.1](lean/Red61/README.md#completing-theorem-61) | $\mathbb F_5(s_1,s_2)$ | [`Eff.theorem_6_1_unconditional`](lean/Surfaces/OrderFive/Red61.lean) proves $K_X\sim 0$ unconditionally. |
| [Eff, Theorem 1.3](lean/Eff/README.md) | $\mathbb F_5(s_1,s_2)$ | [`order_five_unconditional`](lean/Surfaces/OrderFive.lean#L48) proves $\mathrm{ord}(K_X)=5$. |
| [Geonormal, characteristic 11](lean/Geonormal/README.md#proposition-propp11-at-p--11) | $\mathbb F_{11}(c)$ | `Geonormal.P11.p11_canonical` gives $K_X\sim 0$. |
| [Geonormal, characteristic 19](lean/Geonormal/README.md) | $\mathbb F_{19}(c)$ | `Geonormal.p19_canonical` gives $K_X\sim 0$. |

## Build and verify

All four Lake projects pin **Lean 4.37.0-rc1** and the same mathlib revision.
The [examples](lean/README.md#building-and-verifying) use mathlib.
[Curves](lean/Curves/README.md) builds reusable curve theory on mathlib and TauCeti.
[Ramification](lean/Ramification/README.md) and
[Surfaces](lean/Surfaces/README.md#building-and-checking) both depend on Curves.
Surfaces also uses the examples. The axiom audits
allow only `propext`, `Classical.choice` and `Quot.sound`. They do not
verify the explicit geometric hypotheses.

Run each block from the repository root. The first builds and audits the
examples.

```bash
cd lean
lake exe cache get  # Optional mathlib cache
lake build
python3 verify.py
python3 verify_eff.py
python3 verify_geonormal.py
```

Build Ramification and its Curves dependency, then check the [paper declarations](papers/ramification/lean-blueprint/README.md#verification).

```bash
cd lean/Ramification
lake --wfail build Ramification Curves
lake env lean -DautoImplicit=false -DwarningAsError=true ../../papers/ramification/lean-blueprint/Targets.lean
```

The last block checks the main surface results, the order-five comparison and Picard
optimality. See the [cache instructions](lean/Surfaces/README.md#building-and-checking)
to speed up a first build.

```bash
cd lean/Surfaces
lake build
lake build OrderFive OrderFive.Optimal
lake env lean -DautoImplicit=false -DwarningAsError=true RedAudit.lean
lake env lean -DautoImplicit=false -DwarningAsError=true RedValidation.lean
lake env lean -DautoImplicit=false -DwarningAsError=true EffAudit.lean
lake env lean -DautoImplicit=false -DwarningAsError=true OrderFiveAudit.lean
```

## Licensing

- The manuscripts in `papers/`, including LaTeX sources, bibliographies and
  PDFs, are licensed under [CC BY 4.0](papers/LICENSE).
- The Lean code, Python and Singular verification scripts, recorded computation
  outputs, repository documentation and configuration files are licensed under
  the [Apache License 2.0](LICENSE). The [smooth](papers/geonormal/smooth/LICENSE)
  and [p11](papers/geonormal/p11/LICENSE) directories and the standalone
  verification archive include copies of this license.

Third-party code retains its existing [licenses and notices](lean/third_party/NOTICES.txt).
