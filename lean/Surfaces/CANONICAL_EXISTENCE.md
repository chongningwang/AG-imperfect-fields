# Canonical lines on regular surfaces

**Canonical existence is unconditional.** [`canonicalExists`](Surfaces/Eff/CanonicalExists.lean)
constructs an invertible sheaf with the required top-degree trace for each
`RegularSurface k Y`. Lean constructs a finite map to
$P=\mathbf P^2_k$ for each regular surface over any field $k$.
Lean also constructs a dualizing trace on $\mathcal O_P(-3)$.
The theorem [`canonical_iff_projectionDuals`](Surfaces/Eff/PlaneTrace.lean) gives

$$
\texttt{CanonicalExists}\ k \iff \texttt{ProjectionDuals}\ k.
$$

For a single regular surface $Y$ and a finite $k$-map $f:Y\to P$,
`projection_iff` applied to `plane_dualizing` gives the same equivalence for that map alone. For each of
the three coordinate opens $U_i$, put $A_i=\Gamma(P,U_i)$ and
$B_i=\Gamma(Y,f^{-1}U_i)$. The test is that
$\operatorname{Hom}_{A_i}(B_i,A_i)$ is invertible over $B_i$, with action
$(b\varphi)(x)=\varphi(xb)$. The test allows a locally free module of rank
one without requiring a global generator. The forward direction follows
from uniqueness of the representing sheaf. The reverse direction needs
only one projection per surface.

## Proof obligations and available results

* **CE2 is complete.** [`projections`](Surfaces/Eff/CanonicalProjection.lean)
  proves `Projections k` without an infinitude or perfection hypothesis.
* **CE3 is complete.** [`plane_dualizing`](Surfaces/Eff/PlaneTrace.lean)
  proves `DualizingAt k (plane k) 2 (omega k)` for every field $k$.
  The proof below uses a single trace for all coherent coefficients.
* **CE4 is covered by finite duality.** [`canonical_iff`](Surfaces/Eff/CanonicalFinite.lean)
  uses [`dual_fp`](Surfaces/Eff/FiniteCoherence.lean) and
  [`dualizing`](Surfaces/Eff/FiniteTrace.lean) to transfer finite presentation
  and the trace. The proof of `invertible_iff` checks the resulting sheaf
  on the inverse images of the affine charts. The frames of
  $\mathcal O(-3)$ identify the chart condition with `DualLine`.
* **CE5.** [Dominance](Surfaces/Eff/ProjectionProjective.lean) gives an injection
  $A_i\hookrightarrow B_i$. The [chart ring](Surfaces/Eff/ProjectionNormal.lean)
  is integrally closed by a polynomial ring retraction. Localizing at the generic
  point gives [rank one](Surfaces/Eff/ProjectionDualRank.lean) over $B_i$.
  The [depth proof](Surfaces/Eff/ProjectionDepth.lean) shows reflexivity over
  $B_i$. At height at least two, the contracted prime has height at least two.
  The dual has depth at least two there over $A_i$. Dividing by a nonzero
  element of the contracted prime and contracting associated primes transfers
  the bound to $B_i$. At height at most one, torsion freeness suffices for
  reflexivity. Over the regular local rings of dimension at most two a finite
  reflexive module is free. This gives projectivity and hence invertibility.
* **CE6 and CE7.** [`projectionDuals` and `canonicalExists`](Surfaces/Eff/CanonicalExists.lean)
  discharge the affine tests and construct the canonical line. The same file
  proves `ResolutionTheory k ↔ SurfaceResolution k` and
  `SurfaceGeometry k ↔ SurfaceResolution k`.
  [EffAudit](EffAudit.lean) checks existence without a geometric parameter.
  [Red 1.2](Surfaces/Eff/AntiNefReduction.lean) uses this result directly.

## How CE2 constructs the finite map

1. Start with Red's [`Coordinates.finite_map`](Surfaces/Red/Duality/Cover.lean)
   to projective space of unspecified dimension.
2. [`cut`](Surfaces/Eff/ProjectionSections.lean) chooses a positive-degree
   homogeneous form avoiding the images of the generic points of the
   remaining irreducible components. Any point still uncovered strictly
   specializes from one of these generic points. Its codimension increases
   by at least one relative to that generic point.
3. `three_forms` repeats this three times. A remaining point would have
   codimension at least three, contradicting the surface bound. Raising
   forms of degrees $l,m,n$ to the powers $mn,ln,lm$ preserves the opens
   and gives a common degree $lmn$.
4. `three_sections` pulls back the corresponding sections of
   $\mathcal O(lmn)$. Their nonvanishing loci are affine since the
   original map is finite. Red's `Ratios.to_space` therefore gives an
   affine map to the plane. Properness makes this map finite.

The plane uses `ULift (Fin 3)` for the three coordinates to match the
universe of Red's coordinate construction. The three forms and sections
are indexed directly by `Fin 3`.

## How CE3 proves the trace pairing

Choose an isomorphism $t:H^2(P,\mathcal O(-3))\to k$ using
[`plane_top`](Surfaces/Eff/CanonicalPlane.lean). For every coherent $M$
the required map is
$$
\operatorname{Hom}(M,\mathcal O(-3))\longrightarrow H^2(P,M)^*,
\qquad b\longmapsto t\circ H^2(b).
$$

1. [`plane_two`](Surfaces/Eff/PlaneVanishing.lean) applies the CE2 cutting
   lemma twice to cover the complement of any nonempty open. Thus two
   affines cover each proper closed subscheme. Its second cohomology
   vanishes for the line bundle restrictions used in `plane_restriction`.
2. For $M=\mathcal O(-3-j)$ with $j\ge0$, every nonzero map to
   $\mathcal O(-3)$ surjects on second cohomology by
   [`TopTrace.surjective`](Surfaces/Red/Duality/TopTrace.lean).
   Since $t$ is nonzero, the displayed map is injective.
   [`plane_ranks`](Surfaces/Eff/PlaneTrace.lean) identifies both dimensions
   with that of the degree $j$ homogeneous piece. Thus `plane_perfect`
   proves bijectivity for the same $t$ on all these twists.
3. The three standard affine opens give $H^3(P,N)=0$ for quasi-coherent
   $N$, so $H^2$ takes coherent quotients to surjections.
   [`TraceExtension.of_cofinal_powers`](Surfaces/Eff/TracePowers.lean)
   now extends bijectivity through presentations to every coherent $M$.
