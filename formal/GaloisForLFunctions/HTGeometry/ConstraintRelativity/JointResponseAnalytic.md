# Extracting a law from measured kernels

[Overview](JointResponse.md) · [Reciprocal geometry](JointResponseFrames.md) · [Comparisons](JointResponseTransitions.md) · [Concrete kernels](JointResponseExamples.md)

A measuring apparatus returns an ordinary Gram matrix \(K(t)\) at each separation. Its entries need not be polynomials. It need not obey a symmetry under inversion of the scale. **Which part of this matrix is forced by the requirement that a single bounded source produce the entire list of readings?**

Use a finite labelled real coordinate space and a fixed scalar control \(t\). Assume that \(K\) is real analytic at zero, symmetric and positive semidefinite for all sufficiently small nonzero \(t\) of **both** signs, with determinant not identically zero near zero. The value at zero may be singular.

## A canonical representative

Write \(H\precsim K\) if for some finite \(c\) and all sufficiently small \(0<|t|\),
\[
 \forall x,\qquad x^\top H(t)x\le c^2 x^\top K(t)x.
\]
Write \(H\asymp K\) for comparison in both directions. Crucially \(x\) may turn with \(t\).

There is a **unique** polynomial family \(L\) of finite codimension, containing a power of \(X\) times every polynomial vector, with
\[
 \boxed{\quad K\asymp G_L,\qquad
 K(t)=Y_L(t)H(t)Y_L(t)^\top,\qquad
 \operatorname{ord}_0\det K=2\dim_{\mathbb R}(B/L).\quad}
\]
Here \(B=\mathbb R[X]^I\), \(Y_L\) is the normalized frame, \(G_L=Y_LY_L^\top\) its reciprocal metric. The middle matrix \(H\) is uniquely determined, analytic and positive definite near zero. For a family at any allowed precision, either of the first two tests suffices. Precision \(\dim B/L\) always works and may be larger than necessary.

Consequently the order on classes of measured kernels modulo bounded two-sided comparison is exactly inclusion of embedded families. If \(M\) belongs to a second kernel \(J\),
\[
 J\precsim K\iff M\subseteq L,\qquad
 t^{2m}J\precsim K\iff X^m M\subseteq L.
\]
These comparisons forget the nonsingular middle form. A numerical answer such as the residue of an energy pole can depend on that form. Even equality of the determinant functions alone is too weak, as the [triangle](JointResponseTriangles.md) shows.

[AnalyticNormalForm](../../HilbertMetric/Kernels/AnalyticNormalForm.lean) `LocalGram.normal_form`, `model_iff`, `Factor.unique`, [LocalReadings](../../HilbertMetric/Kernels/LocalReadings.lean) `Model.unique`, `order`, `delay` and [DirectedLag](../../HilbertMetric/Kernels/DirectedLag.lean) `lag_le_iff`. All kernel references are under `HilbertMetric.PolynomialFrame`.

## The two tests on the original data

For a polynomial tuple \(b\), membership has a direct experimental meaning,
\[
 b\in L\iff b(t)b(t)^\top\precsim K(t).
\]
Equivalently every scalar combination of the requested readings is bounded by a common multiple of the length of the same combination of the measured vectors. For invertible positive \(K\) the least squared constant at one scale is \(b^\top K^{-1}b\).

The family \(L\) is a unital algebra for pointwise multiplication exactly when
\[
 \boxed{\qquad \mathbf1\mathbf1^\top\precsim K,\qquad K\circ K\precsim K.\qquad}
\]
The circle denotes entrywise product. More generally if three kernels have families \(L_1,L_2,L_3\), then
\[
 K_1\circ K_2\precsim K_3
 \iff
 \forall u\in L_1,\ \forall v\in L_2,\quad uv\in L_3.
\]
The row at site \(i\) in the product experiment is the tensor of the two rows at that **same** site. Replacing either experiment by an equivalent one preserves the test by positivity of Schur products. In the normalized frames the resulting columns are exactly products of generating columns. This explains how tests of operations can be extracted from geometry.

[LocalReadings](../../HilbertMetric/Kernels/LocalReadings.lean) `Model.columns`, `Model.signal`, [LocalProducts](../../HilbertMetric/Kernels/LocalProducts.lean) `Dominated.pairwise`, `Model.products`, `Model.algebra`, [AnalyticNormalForm](../../HilbertMetric/Kernels/AnalyticNormalForm.lean) `recognition`. The [bounded interpolation theorem](../../HilbertMetric/Kernels/BoundedInterpolation.lean) concerns the normalized frame.

## One extra channel measures a missing direction

Add an independent scalar source with prescribed response \(b\), so that the new measured kernel is \(K_b=K+bb^\top\). Write \(v(K)=\operatorname{ord}_0\det K\). Then
\[
 \boxed{\quad
 \frac{v(K)-v(K_b)}2
   =\dim_{\mathbb R}\frac{L+\mathbb R[X]b}{L}
   =\min\{m:X^m b\in L\}
   =\min\{m:t^{2m}b^\top K^{-1}b\text{ stays bounded}\}.\quad}
\]
In particular **equality of these two orders** tests membership. The collection of these scalar experiments for all polynomial \(b\) recovers the entire embedded family. A static volume alone does not.

Here is the source of the identity. Addition of independent kernels realizes sums of families. The new channel is already bounded by another kernel precisely when its signal belongs to that kernel's family. The least larger family is therefore \(L+\mathbb R[X]b\). The annihilator of \([b]\) in \(B/L\) is \((X^m)\) for the indicated minimum. Thus the space added by the single source has basis
\([b],[Xb],\ldots,[X^{m-1}b]\), empty if \(m=0\). The determinant formula counts these missing states. The inverse energy test follows by optimizing over linear combinations of rows.

For the [triangle](JointResponseTriangles.md), take \(b=(0,X^2,2X^2+cX^3)\). If \(c=r\) the order stays at twelve. Otherwise \(Xb\) belongs to the law while \(b\) does not, so the order falls to ten. The extra channel distinguishes shapes with the same original volume.

[CyclicLength](../../HilbertMetric/Kernels/CyclicLength.lean) `lateness_dvd`, [SingleReading](../../HilbertMetric/Kernels/SingleReading.lean) `string_size`, `extend_loss`, [LocalSums](../../HilbertMetric/Kernels/LocalSums.lean) `Dominated.plus`, [LocalEnergy](../../HilbertMetric/Kernels/LocalEnergy.lean) `least_energy`, [LocalJoin](../../HilbertMetric/Kernels/LocalJoin.lean) `Model.join`, `Model.extend`, `Model.scaled_cost`, [AnalyticReadout](../../HilbertMetric/Kernels/AnalyticReadout.lean) `Model.volume_sum`, `Model.volume_drop`, `volume_test`.

## Compute the family

Let \(W=\operatorname{im} K(0)\), \(P\) the orthogonal projector onto \(W\) and \(Q=I-P\). If \(W\) is full, stop. Otherwise replace the measured form by
\[
 H(t)=\frac{(Q+tP)K(t)(Q+tP)}{t^2}.
\]
The numerator vanishes at zero. Its quadratic form in every fixed direction is nonnegative on both sides, so its first derivative vanishes too. Polarization gives entrywise divisibility. Thus \(H\) extends analytically across zero, and
\[
 K(t)=(P+tQ)H(t)(P+tQ),\qquad
 \operatorname{ord}_0\det H=\operatorname{ord}_0\det K-2\dim W^\perp .
\]
Iteration terminates. Multiply the factors in the order obtained. Their columns generate \(L\). The inverse rule at \(t\) and \(1/t\) and the value at one make this product the canonical frame of those columns. At the last step compactness of the unit sphere gives uniform comparisons of the middle matrix with the identity. Conversely the two-sided comparison fixes all bounded signals, hence the embedded family. Inversion of the frame away from zero fixes the middle matrix, including its value at zero by continuity.

[AnalyticMatrices](../../HilbertMetric/Kernels/AnalyticMatrices.lean) `linear_zero`, [AnalyticSquare](../../HilbertMetric/Kernels/AnalyticSquare.lean) `divide_twice`, [AnalyticReduction](../../HilbertMetric/Kernels/AnalyticReduction.lean) `lower`, [AnalyticDeterminantOrder](../../HilbertMetric/Kernels/AnalyticDeterminantOrder.lean) `lower_order`, [AnalyticFactor](../../HilbertMetric/Kernels/AnalyticFactor.lean) `factor`, `length_bound`, [AnalyticComparison](../../HilbertMetric/Kernels/AnalyticComparison.lean) `dominate`.

## Scope

The scalar \(K(t)=t\) on \(t>0\) has odd determinant order. A one-sided input requires a different convention. A kernel of permanently deficient rank requires treatment of its exact relations. No choice of a metric on the parameter space or of the preferred control coordinate follows from this theorem.

Classical [analytic diagonalization](https://eprints.maths.manchester.ac.uk/2415/1/mntx15.pdf#page=5) and [local Smith forms](https://www.sciencedirect.com/science/article/pii/S0024379511003624) already give extensive local structure for analytic matrix functions. Here the target is a normalized **embedded family in the given coordinates**, so it is possible to compare different sources, multiply readings at specified sites and restrict the site set without choosing separate eigenbases. This distinction specifies the comparison problem. It does not establish historical priority.
