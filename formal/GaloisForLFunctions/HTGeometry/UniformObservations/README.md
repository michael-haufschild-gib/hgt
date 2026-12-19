# Which laws does a record force?

The [geometry of joint realization](../ConstraintRelativity/JointResponse.md) studies all complete laws compatible with a record of partial observations. It retains the maps between them. The basic question is which facts become compulsory when several observations must come from **one and the same source**.

A bare set has too little information. A binary operation on every set that respects every map can only [select one of its inputs](../BareSourceNaturalCompositionNoGo.lean). With two incidence tables, an answer forced by every viable rule preserving positive entries means that the two entries have [one common middle witness](Passage.lean). Rebracketing retains the witnesses and yields associativity.

## A concrete object before multiplication

Let \(E\) be alternatives with a record of which distinct pairs can coexist. Call equal or mutually exclusive alternatives *touching*. For each distinct touching pair, a test sees all alternatives touching both. The test reports whether it sees exactly one member of a proposed set. Include the same question about the whole set.

For a compatible pair, seek a nonempty set of pairwise compatible alternatives, each blocking both originals, with the same test results. **The number of replacements is unspecified.**

If this is possible for every compatible pair, each replacement is unique and consists of two points. The object is
\[
 (E,J),\qquad J:\operatorname{Sym}^{2}(E)\longrightarrow\operatorname{Sym}^{2}(E),
 \qquad J^2=1.
\]
Here \(\operatorname{Sym}^{2}(E)\) consists of unordered pairs, allowing repetition. \(J\) fixes touching pairs and exchanges each compatible pair with its replacement. Its fixed pairs recover the entire pair record.

The geometry is a grid. Two points touch precisely when they share a row or column. \(J\) exchanges the diagonals of a rectangle. The two coordinate directions are recovered up to interchange. Choosing an order gives \(m((a,b),(c,d))=(a,d)\) and forces \(m(m(x,y),z)=m(x,z)=m(x,m(y,z))\).

[Replacement criterion](SharedTests.lean) · [Uniqueness and size](SharedReplacement.lean) · [Involution](ExchangeGeometry.lean) · [Order](BinaryTrials.lean)

## The algebra on complex amplitudes

For \(x:E\to\mathbb C\) put \(v_x(\{i,j\})=x_i x_j\). Two operations on the same exchanged square give geometry and algebra.

* \(v_x\circ J=v_x\) singles out exactly the rank-at-most-one arrays \(x_{ab}=u_a v_b\). Their nonzero lines form the Segre variety.
* Contracting with a probe gives
  \[
  (Q_x y)_i=\sum_j v_x(J\{i,j\})\overline{y_j}.
  \]
  In recovered coordinates this is \(XY^\dagger X\). Polarization gives the Hermitian Jordan triple product \(\{X,Y,Z\}=(XY^\dagger Z+ZY^\dagger X)/2\).

[Exchange and tensor geometry](ExchangeCone.lean) · [Pure lines](ReturnSegre.lean) · [Jordan identity](JordanReconstruction.lean)

The finite reconstruction theorem specifies when this formula is compulsory. A candidate response is analytic in the input, additive in the probe, and respects simultaneous phase rotations. Those requirements force a quadratic input and conjugate-linear probe after subtracting the background. Further require zero background, normalization on the full input and on touching pairs, dependence of each entry only on common neighbours, and covariance under changing signs on the sites seen by any test. There is no prescribed response on compatible pairs. An extension exists exactly under the replacement criterion, and is unique.

[Degree selection](PhaseDegree.lean) · [Bilinearity](AnalyticPolarization.lean) · [Exact assumptions](SharedResponse.lean) · [Existence and uniqueness](SharedReconstruction.lean)

The symmetric triple leaves the order undecided. In the [ordered classification](OrderRigidity.lean), the products are \(XY^\dagger Z\) and its reverse. Fixing a middle reference \(W\) in an ordered product gives [associative multiplication](MiddleInput.lean) \(XW^\dagger Z\) or its reverse.

## What survives a change of observations?

Call a set a region if it contains every replacement of its compatible pairs. A map of sites may merge several points. The following conditions select exactly the same maps in the finite model.

* Direct and inverse images of regions are regions.
* The map intertwines the two unordered exchanges.
* It acts separately on the two coordinates, up to a global interchange.
* Summing over fibres and pulling back both preserve the cone of simple tensors.
* For all inputs and probes, \(f_* Q^E_x(f^*y)=Q^F_{f_*x}y\), where \(f_*\) sums over fibres and \(f^*y=y\circ f\).

[All site maps](ExchangeMaps.lean) · [Exchange naturality](ExchangeCone.lean) · [Transfer](ExchangeTransfer.lean) · [Equivalence including the triple product](ExchangeEquivalence.lean)

## Scope

The exchange determines the pair record. Recovering arbitrary larger feasible sets from it requires [pairwise sufficiency](Matchings.lean). In the [three-branch problem](../ConstraintRelativity/ThreeBranchClassification.lean) the same pair images can admit many joint laws distinguished by an ideal and a residue. This is why the general object retains the whole space of laws.

[Factorization](Flags.lean) concerns chains of uniform observations. [Evolution](ReferenceEvolution.lean) with a fixed reference and the specified symmetries leaves rates free, even when the shape alone [forces eventual exact return](TimingDichotomy.lean). The finite reconstruction supplies neither a preferred filtration nor a universal time evolution.
