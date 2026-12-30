# Curves

This Lake project collects reusable results about algebraic curves. Both
[Ramification](../Ramification/README.md) and [Surfaces](../Surfaces/README.md)
depend on it. A new paper can require the local `curves` package and use
`import Curves` or import individual modules.

## Available results

| Module | Results in the `Curves` namespace |
| --- | --- |
| [GenericIntegral](Curves/GenericIntegral.lean) and [PrimeConstants](Curves/PrimeConstants.lean) | Geometric integrality via the generic field and exact constants in prime-degree extensions. |
| [NormalizationFieldGenus](Curves/NormalizationFieldGenus.lean), [GeometricFieldGenus](Curves/GeometricFieldGenus.lean) and [CompositumGenerators](Curves/CompositumGenerators.lean) | Geometric genus via a constant compositum and transport of generators. |
| [PowerGenerators](Curves/PowerGenerators.lean) and [PowerGenus](Curves/PowerGenus.lean) | Relative power fields and the genus of the intermediate curve. |
| [RadicialLine](Curves/RadicialLine.lean) and [LineConstants](Curves/LineConstants.lean) | Projective lines over finite extensions, their Euler characteristics and reduced Frobenius twists. |
| [CoordinateDegree](Curves/CoordinateDegree.lean) and [CoordinateMap](Curves/CoordinateMap.lean) | Construct power maps on regular models and compute the degree including the constant extension. |
| [RadicalFiber](Curves/RadicalFiber.lean) | Identify the base change of a radical extension with a truncated polynomial algebra when the radical lies in the new field. |
| [LineRegular](Curves/LineRegular.lean) and [LineGenus](Curves/LineGenus.lean) | Regularity of the projective line and genus of the two-chart model. |
| [LineCover](Curves/LineCover.lean) and [ModelDegrees](Curves/ModelDegrees.lean) | Regular models of finite extensions of the rational function field, with pullback and degree formulas. |
| [RationalGenerators](Curves/RationalGenerators.lean) and [RationalPresentation](Curves/RationalPresentation.lean) | Descent of generators to the constant field and change of the rational coordinate. |
| [RadicalDegree](Curves/RadicalDegree.lean), [RadicalTower](Curves/RadicalTower.lean) and [PoleAtInfinity](Curves/PoleAtInfinity.lean) | Exact heights in radical towers and pole criteria for irreducibility. |
| [PrincipalUnits](Curves/PrincipalUnits.lean) and [ArtinSchreier](Curves/ArtinSchreier.lean) | Valuations of differences of powers and degree bounds for Artin–Schreier generators. |
| [ArtinFactor](Curves/ArtinFactor.lean) and [ArtinLine](Curves/ArtinLine.lean) | Artin–Schreier equations on intermediate curves and the rational line. |
| [BranchBounds](Curves/BranchBounds.lean) and [DifferentSupport](Curves/DifferentSupport.lean) | Completed branch bounds and support of the different. |
| [PlacePoint](Curves/PlacePoint.lean), [PointPlace](Curves/PointPlace.lean) and [RationalZero](Curves/RationalZero.lean) | Closed points and places, their orders and degrees, and the unique simple zero of a rational coordinate. |
| [PointOrders](Curves/PointOrders.lean), [PointFiber](Curves/PointFiber.lean) and [ModelFiber](Curves/ModelFiber.lean) | Orders in stalks, the degree formula for rational fibers and compatibility between restriction of places and the map on closed points. |
| [DegreeDescent](Curves/DegreeDescent.lean) and [PerfectPowers](Curves/PerfectPowers.lean) | Degrees after extending constants and power fields over perfect fields. |
| [QuadraticChart](Curves/QuadraticChart.lean), [ConstantMod](Curves/ConstantMod.lean) and [SquareResidue](Curves/SquareResidue.lean) | Local generators of quadratic extensions and residue tests for parameters. |
| [PowerImage](Curves/PowerImage.lean) | Characterization of stalk images on normalized Frobenius twists by powers in the source field. |
| [RationalStalk](Curves/RationalStalk.lean), [StalkRoots](Curves/StalkRoots.lean) and [StalkSupport](Curves/StalkSupport.lean) | Surjectivity on rational branches, regular roots on twists and completed stalk images. |
| [CuspOrders](Curves/CuspOrders.lean), [CuspSpan](Curves/CuspSpan.lean) and [UniformizerBasis](Curves/UniformizerBasis.lean) | Monomial orders, diagonal spans and bases of uniformizer powers. |
| [DeterminantDegree](Curves/DeterminantDegree.lean) and [DeterminantLine](Curves/DeterminantLine.lean) | On regular curves the determinant preserves degree. The tensor product with the dual determinant realizes a degree difference. |
| [ExteriorStalk](Curves/ExteriorStalk.lean) and [ExteriorLength](Curves/ExteriorLength.lean) | Exterior powers commute with stalks. The top exterior power preserves the colength of an equal-rank inclusion in dimension at most one. |
| [ReducedTwistMap](Curves/ReducedTwistMap.lean) | The purely inseparable quotient normalizes the twist if that twist is reduced. |
| [HullDescent](Curves/HullDescent.lean) | Invariance of the normalized pullback and source quotient under descent through a quotient ring. |
| [BundleSum](Curves/BundleSum.lean) and [DirectDegree](Curves/DirectDegree.lean) | Finite direct sums, Euler characteristics and the degree of the direct image of the structure sheaf. |
| [HullMap](Curves/HullMap.lean) and [HullEuler](Curves/HullEuler.lean) | The normalization map of a coherent sheaf and the sum of local colengths for a torsion-free sheaf. |
| [HullCompletion](Curves/HullCompletion.lean) and [CompletedHullStalk](Curves/CompletedHullStalk.lean) | Completion preserves the defect at closed points, giving the Euler difference as a sum of completed colengths. |
| [TorsionBundle](Curves/TorsionBundle.lean) and [TorsionStalk](Curves/TorsionStalk.lean) | Quotient by torsion on a regular curve, with stalk and rank formulas. |
| [SingletonModule](Curves/SingletonModule.lean) | Stalk of the direct image of a module at a singleton fiber of a universally closed map. |
| [ConstantCohomology](Curves/ConstantCohomology.lean) and [ConstantLayers](Curves/ConstantLayers.lean) | Coherent cohomology after extending constants and the Euler characteristic sum over the layers. |
| [SheafFiltration](Curves/SheafFiltration.lean), [LayerDescent](Curves/LayerDescent.lean) and [ReducedRank](Curves/ReducedRank.lean) | Contracted ideal sheaves and torsion-free coherent layers on the reduction. |
| [TwistFactorization](Curves/TwistFactorization.lean) and [TwistLength](Curves/TwistLength.lean) | Unique Frobenius factorization through the normalized reduction and the generic length formula. |
| [GenericPushout](Curves/GenericPushout.lean) and [TensorLength](Curves/TensorLength.lean) | Generic stalk after a bounded constant extension and length via a rational parameter. |
| [PieceRank](Curves/PieceRank.lean) and [TwistRank](Curves/TwistRank.lean) | Positive ranks of generic layers and their sum as the rank of the direct image. |
| [GenericFiltration](Curves/GenericFiltration.lean), [GenericLayer](Curves/GenericLayer.lean) and [GenericInjection](Curves/GenericInjection.lean) | Contracted generic filtration and injectivity after bounded purely inseparable extension. |
| [NormalizedModule](Curves/NormalizedModule.lean) | Finite free pullback modulo torsion over a DVR. |
| [Curves.DVRBasis](Curves/DVRBasis.lean) | Integral bases from residue lifts and uniformizer powers. |
| [Curves.BranchTameness](Curves/BranchTameness.lean) and [TameCover](Curves/TameCover.lean) | Ramification indices and the different criterion for tameness at closed points. |
| [Curves.DeltaMultiset](Curves/DeltaMultiset.lean) | Positive local colengths of a finite modification, their sum and the isomorphism criterion. |
| [Curves.DeltaIso](Curves/DeltaIso.lean) and [SmoothDelta](Curves/SmoothDelta.lean) | Detect regularity by completed colengths and descend smoothness after extending constants. |
| [Curves.GeometricDeltas](Curves/GeometricDeltas.lean) and [GeometricGenus](Curves/GeometricGenus.lean) | Delta multiset over an algebraic closure, smoothness criterion and geometric genus formula. |
| [Curves.DeltaAdditivity](Curves/DeltaAdditivity.lean) and [DeltaMonotone](Curves/DeltaMonotone.lean) | Total delta is additive for modifications, and partial normalization gives a pointwise lower bound on the full delta. |
| [Curves.GeometricStage](Curves/GeometricStage.lean) and [StageBound](Curves/StageBound.lean) | Genus at intermediate stages, equality criterion and bounds on local lengths using geometric deltas. |
| [Curves.FiberCount](Curves/FiberCount.lean) and [ResidueDegreePower](Curves/ResidueDegreePower.lean) | Closed geometric points over a point correspond to residue embeddings. In a radicial stage the relative residue degree is a power of the characteristic. |
| [Curves.FiberMultiplicity](Curves/FiberMultiplicity.lean) and [WeightedBranch](Curves/WeightedBranch.lean) | Lower bounds on geometric fiber and branch lengths accounting for inseparable residue degrees. |
| [Curves.PowerTower](Curves/PowerTower.lean) and [StalkProducts](Curves/StalkProducts.lean) | Compare quotient dimensions modulo spans of powers along a tower of finite covers. |
| [Curves.TwistDefect](Curves/TwistDefect.lean) | Identify the local quotient dimension with the completed delta of the normalized twist. |
| [Curves.ResiduePowers](Curves/ResiduePowers.lean) | Frobenius powers span separable extensions and lift residue classes through a subalgebra. |
| [Curves.ClosedPoints](Curves/ClosedPoints.lean) | `finite_residueField` proves that the residue field of a closed point is finite over the base. `closedPoint_dvr` gives the DVR structure of its stalk on a regular integral curve. |
| [Curves.GenusDrop](Curves/GenusDrop.lean) | Descends constants along a dominant map and computes Euler characteristic differences from genera. |
| [Curves.HeightTower](Curves/HeightTower.lean) | Factors purely inseparable covers into maps of height at most one. |
| [Curves.HeightOne](Curves/HeightOne/) | Local bases, diagonal products and finite duality shared with Surfaces. The original declaration names under `Surfaces.Red` remain available through both projects. |
| [Curves.FiniteAdjunction](Curves/FiniteAdjunction.lean) | Identifies the direct image of a locally free relative dualizing sheaf with the dual of the direct image of the structure sheaf. |
| [Curves.LocalTate](Curves/LocalTate.lean) and [TwistTate](Curves/TwistTate.lean) | Local Tate divisibility of twice the length of the normalization quotient on Frobenius twists, including extensions of infinite degree. |
| [Curves.Tate](Curves/Tate.lean) | Proves the Euler characteristic congruence and Tate divisibility for the genus drop to the maximal separable intermediate curve. |
| [Curves.Generic](Curves/Generic.lean) | `stalkMap` defines the linear map on stalks. `finite_free_stalk` proves finite freeness for vector bundles. `finite_nonfree_coker` proves that the cokernel is free away from finitely many points on a Noetherian integral scheme of dimension at most one. |
| [Curves.FiniteSupport](Curves/FiniteSupport.lean) | `eulerCharBelow_of_finite_support` expresses the Euler characteristic as a sum of stalk lengths weighted by residue degrees. `eulerCharBelow_sub_eq_cokernel_length` applies the formula to an injection of coherent sheaves on a regular curve. |
| [Curves.Modification](Curves/Modification.lean) | `Modification.euler_sub_eq_sum_delta` computes the Euler characteristic increase of a finite modification by summing stalk dimensions on the target, which may be singular. |
| [Curves.SingletonStalk](Curves/SingletonStalk.lean) | `Modification.germMap_bijective` identifies the direct image stalk with the source stalk at a singleton fiber of a closed map. |
| [Curves.LocalDelta](Curves/LocalDelta.lean) | `Modification.euler_sub_eq_sum_localDelta` sums local ring colengths over the source when the modification is injective on points. |
| [Curves.CompletedQuotient](Curves/CompletedQuotient.lean) | `Modification.completedColengthEquiv` identifies the finite-dimensional quotient of a finite local extension with the quotient after completion. |
| [Curves.BranchBase](Curves/BranchBase.lean) | The comparison of completed branch rings extends to an isomorphism over the completed base field when it agrees on the base stalk. |
| [Curves.BranchCompletion](Curves/BranchCompletion.lean) | `branchCompletionEquiv` identifies the completion of a localization of a Dedekind domain with the valuation ring of the completed fraction field. |
| [Curves.CompletedDelta](Curves/CompletedDelta.lean) | `Modification.euler_sub_eq_sum_completedDelta` computes the Euler characteristic increase from completed local rings. |
| [Curves.PowerDescent](Curves/PowerDescent.lean) | `HasPowers` expresses containment of q-th powers in the image of a ring map. It passes to field extension pushouts for q a power of the characteristic, and to normalization over a normal base. |
| [Curves.PowerCharts](Curves/PowerCharts.lean) | `HasPowers.baseChange_homeomorph` identifies the underlying spaces after a purely inseparable extension of bounded exponent. `HasPowers.of_baseChange` proves injectivity on points and power containment on stalks for a finite modification of the integral base change. |
| [Curves.ConstantExtension](Curves/ConstantExtension.lean) | `ConstantExtension.curve_of_reduced` shows that a reduced purely inseparable base change of a proper integral curve remains a curve. |
| [Curves.ReducedExtension](Curves/ReducedExtension.lean) | `ConstantExtension.reduction_curve` and `reduction_powers` handle the reduction of a possibly nonreduced base change. |
| [Curves.ReductionEuler](Curves/ReductionEuler.lean) | `ConstantExtension.euler_closed` gives Euler characteristic additivity for the ideal of an integral curve in a separated scheme covered by two affine opens, assuming finite-dimensional structure sheaf cohomology. |
| [Curves.ConstantEuler](Curves/ConstantEuler.lean) | `ConstantExtension.euler` proves invariance under field extension. `euler_reduction` calculates the correction from the nilradical. |
| [Curves.BundleRank](Curves/BundleRank.lean) | `rank_dual`, `finrank_stalk_eq_rank` and `rank_eq_finrank_sections` compare bundle ranks with duals, stalks and affine sections. |
| [Curves.GenericCokernel](Curves/GenericCokernel.lean) | `generic_bijective` proves that a sectionwise injection between bundles of equal generic rank is bijective on the generic stalk. `cokernel_stalk_zero` turns stalk surjectivity into vanishing. |
| [Curves.Trace](Curves/Trace.lean) | `Cover.trace` takes regular sections to regular sections on a normal base. `Cover.trace_app` identifies it with the field trace. |
| [Curves.Pairing](Curves/Pairing.lean) | `Cover.pairing_app` computes the trace of a product. `Cover.pairing_mono` proves injectivity for a separable cover. |
| [Curves.TraceFormula](Curves/TraceFormula.lean) | `Cover.bundle_rank` computes the degree. `Cover.pairing_finite_support` and `Cover.trace_length_over` give finite support and the weighted length formula for the trace cokernel. |
| [Curves.TraceDual](Curves/TraceDual.lean) | `Different.traceCokernelEquiv` identifies the trace cokernel with the inverse different modulo the integral lattice. |
| [Curves.Different](Curves/Different.lean) | `Different.quotient_length` gives the different exponent over the upper DVR. `Different.traceCokernel_length` includes the full residue degree over the lower DVR. |
| [Curves.TraceProduct](Curves/TraceProduct.lean) | `Different.traceCokernelPiEquiv` splits the trace cokernel over a product of DVRs. `Different.weighted_traceCokernelPi_length` computes the sum with ground-field weights. |
| [Curves.TraceBaseChange](Curves/TraceBaseChange.lean) | `Different.traceCokernelBaseChange` compares trace cokernels under scalar extension. `Different.traceCokernel_length_completion` proves length invariance under completion. |
| [Curves.SemilocalTrace](Curves/SemilocalTrace.lean) | `Different.semilocal_traceCokernel_length` sums the different exponents weighted by residue degrees over all primes of a finite Dedekind domain above the base DVR. |
| [Curves.LocalLattice](Curves/LocalLattice.lean) | `exists_localLatticeEquiv` compares localization of an integral closure with integral closure over the local ring. |
| [Curves.DualStalk](Curves/DualStalk.lean) | `exists_stalkDual` identifies the dual stalk with the dual of the stalk and computes evaluation on germs. |
| [Curves.CokernelStalk](Curves/CokernelStalk.lean) | `cokernelStalkEquiv` gives the quotient presentation of the stalk of a quasicoherent cokernel. |
| [Curves.StalkTrace](Curves/StalkTrace.lean) | `Cover.pairing_stalk` and `Cover.nonempty_traceCokernelEquiv` compare the sheaf and algebra trace forms and their cokernels. |
| [Curves.DifferentFormula](Curves/DifferentFormula.lean) | `Cover.euler_sub_eq_different` computes the Euler characteristic difference by summing different exponents over the primes above each closed point of the base. |
| [Curves.BranchLocalization](Curves/BranchLocalization.lean) | `localPrimesEquiv` matches primes under localization on the base. `exists_branchLocalization` identifies their local rings. |
| [Curves.CoverBranches](Curves/CoverBranches.lean) | `Cover.exists_branchEquiv` matches closed points with primes in the integral closure and computes residue degrees. `Cover.branch_eq_of_localization` proves uniqueness inside the function field. |
| [Curves.SourceDifferent](Curves/SourceDifferent.lean) | `Different.completed_exponent` compares the different before and after completion. `Cover.euler_sub_eq_source_different` sums the exponents over closed points of the source. |
| [Curves.DualLength](Curves/DualLength.lean) | `dual_injective_length` proves that dualizing an injection of finite free modules of equal rank preserves cokernel length over a Noetherian domain of dimension at most one. |
| [Curves.DualEuler](Curves/DualEuler.lean) | `euler_add_dual_of_mono` proves invariance of the sum of Euler characteristics of a bundle and its dual under equal-rank inclusions. |
| [Curves.Subbundle](Curves/Subbundle.lean) | `locallyFree_of_mono` proves that a quasicoherent subsheaf of a vector bundle on a regular curve is finite locally free. |
| [Curves.GraphBundle](Curves/GraphBundle.lean) | `common_bundle` extends the graph of an isomorphism on a nonempty open to obtain a common subsheaf of full rank. |
| [Curves.RiemannRoch](Curves/RiemannRoch.lean) | `euler_add_dual` proves the Riemann–Roch identity for a bundle and its dual on a regular curve. |
| [Curves.RiemannHurwitz](Curves/RiemannHurwitz.lean) | `Cover.riemannHurwitz` computes the weighted sum of different exponents for a finite separable cover. `Cover.euler_le_degree_mul` gives the Euler characteristic inequality. |
| [Curves.FieldNormalization](Curves/FieldNormalization.lean) | `Cover.normalization_equiv` identifies the function field of a normalization in a finite extension. `Cover.extend_generic` extends compatible generic lifts over integral morphisms. |
| [Curves.IntermediateCurve](Curves/IntermediateCurve.lean) | `Cover.exists_intermediateCurve` factors a finite dominant cover with normal source through a regular curve realizing a specified intermediate field. |
| [Curves.SeparableFactor](Curves/SeparableFactor.lean) | `Cover.exists_separableFactor` gives the maximal separable intermediate curve. The two maps have the separable and inseparable degrees of the original cover. |
| [Curves.RelativePowers](Curves/RelativePowers.lean) | Identifies purely inseparable subfields of index q using relative powers. |
| [Curves.PowerDegree](Curves/PowerDegree.lean) | Computes the degree over relative powers for geometrically reduced one-variable function fields. |
| [Curves.FactorField](Curves/FactorField.lean) | Computes the image of the intermediate function field under pullback. |
| [Curves.ReverseFrobenius](Curves/ReverseFrobenius.lean) | Factors iterated Frobenius through a purely inseparable cover. |
| [Curves.BirationalCover](Curves/BirationalCover.lean) | Identifies a finite birational map from a normal curve with the normalization. |
| [Curves.TwistModification](Curves/TwistModification.lean) | Proves the induced map to the Frobenius twist is a finite modification. |
| [Curves.IntermediateIso](Curves/IntermediateIso.lean) | Two regular intermediate curves realizing the same field embedding are uniquely isomorphic over both ends of the cover. The isomorphism respects the maps to the twist. |
| [Curves.ClosedIso](Curves/ClosedIso.lean) | An isomorphism over the ground field preserves sums weighted by residue degrees. |
| [Curves.CompletedIso](Curves/CompletedIso.lean) | Pullback on completed stalks respects composition and transports the image of the target stalk completion. |

## Stalks and extensions of constants

[StalkPushout](Curves/StalkPushout.lean) identifies stalks after a bounded purely
inseparable extension with tensor products. [TwistParameter](Curves/TwistParameter.lean)
gives a perfect product pairing on a parameter quotient of every closed stalk
when the original curve is regular. [PerfectImage](Curves/PerfectImage.lean)
transports this property to the completed image in a finite modification.
[SmoothTwist](Curves/SmoothTwist.lean) proves smoothness at regular points of
positive Frobenius twists and gives a criterion for smoothness of a normalization.

## Adding results

Put general facts about curves, their sheaves, finite maps and normalizations
in `Curves/` and export them from [Curves.lean](Curves.lean). Use mathlib and
TauCeti directly. Keep definitions and proofs specific to a paper in its own
project so that other papers can import `Curves` independently.

## Build

Run `lake build` from `lean/Curves`. The [manifest](lake-manifest.json)
pins mathlib and TauCeti. The [Lake configuration](lakefile.toml) shares
`lean/.lake/packages` with the parent project.
