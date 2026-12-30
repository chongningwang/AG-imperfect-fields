# Algebraic Geometry over Imperfect Fields

Four papers and their Lean 4 proofs on geometric singularities, canonical
divisors, and ramification over imperfect fields.

## Papers and Lean status

| Paper | What Lean proves |
| --- | --- |
| **Red** · [PDF](papers/red/main.pdf) · [Source](papers/red/main.tex) · [arXiv](https://arxiv.org/abs/2604.05293) | [Theorem 1.2](lean/Surfaces/RED_PLAN.md) proves geometric integrality for $p\ge 7$ under the paper’s hypotheses. Lean also verifies the [counterexample at $p=5$](lean/Red61/README.md). |
| **Eff** · [PDF](papers/eff/main.pdf) · [Source](papers/eff/main.tex) · [arXiv](https://arxiv.org/abs/2610.09542) | Lean proves the [order-five example](lean/Eff/README.md) and the odd-characteristic case of Theorem 1.1(C). The general bounds on the order of $K_X$ still require [additional hypotheses](lean/Surfaces/EFF_ASSUMPTIONS.md). |
| **Geonormal** · [Draft PDF](papers/geonormal/main.pdf) · [Source](papers/geonormal/main.tex) | Lean checks [examples at $p=11,19$](lean/Geonormal/README.md) with an adjunction hypothesis. The [normality and smoothness proofs](papers/geonormal/lean-blueprint/README.md) remain conditional. |
| **Ramification** · [Draft PDF](papers/ramification/main.pdf) · [Source](papers/ramification/main.tex) | Lean proves [Theorems A, B and C](lean/Ramification/README.md), including reconstruction from odd derivatives, and [Examples 5.2 and 5.3](papers/ramification/lean-blueprint/README.md#examples-52-and-53). [Example 4.9 and Proposition 5.5](papers/ramification/lean-blueprint/README.md#remaining-results) remain open in Lean. |

The Geonormal manuscript is under review by its author, who is checking
the AI-assisted proofs. Its [verification scripts](papers/geonormal/verification-scripts.zip)
are available separately.

## Build and verify

The projects use **Lean 4.37.0-rc1**. From the repository root, run the
command for the project you want to build.

| Project | Build command | Verification |
| --- | --- | --- |
| Surface examples | `cd lean && lake build` | [Example checks](lean/README.md#building-and-verifying) |
| Surface theorems | `cd lean/Surfaces && lake build` | [Surface audits](lean/Surfaces/README.md#building-and-checking) |
| Ramification and shared [curve theory](lean/Curves/README.md) | `cd lean/Ramification && lake --wfail build Ramification Curves` | [Ramification audit](papers/ramification/lean-blueprint/README.md#verification) |

The audits allow only `propext`, `Classical.choice`, and `Quot.sound`.
Additional hypotheses appear in the Lean theorem statements.

## Licensing

- Manuscripts, bibliographies, and PDFs in `papers/` use [CC BY 4.0](papers/LICENSE).
- Code, verification outputs, documentation, and configuration use [Apache 2.0](LICENSE).
- Third-party code retains its [original licenses](lean/third_party/NOTICES.txt).
