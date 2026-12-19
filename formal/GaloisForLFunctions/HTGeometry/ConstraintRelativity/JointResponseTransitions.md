# The geometry between laws

[Overview](JointResponse.md) · [Frames](JointResponseFrames.md) · [Inverse problem](JointResponseDiagrams.md) · [What local observations miss](JointResponseInterval.md) · [Thermal measurements](../Thermofield/JointThermalResponses.md)

A point in this space is an entire system of permitted readings. One can measure a directed distance between two such points. More information is available than a number. The operation comparing two points has its own geometry and can be composed with other comparisons.

## Distance

Work with \(R=\mathbb R[X]\), \(B=R^I\) on a finite set \(I\). Give each object an embedded family \(X^{N_i} B\subseteq L_i\subseteq B\), stable under \(R\). Use [normalized frames](JointResponseFrames.md) \(Y_i\), \(G_i=Y_iY_i^\top\). The first index is the target. Set
\[
 \boxed{\quad d_{ij}=\min\{m\ge0:X^m L_j\subseteq L_i\}.\quad}
\]
The distance is at most \(N_i\). Zero means inclusion \(L_j\subseteq L_i\). Zero in both directions means equality. Two shifts can be applied successively, so \(d_{ik}\le d_{ij}+d_{jk}\). This compares actual families in the same coordinates. Independently rescaling them would alter the question.

At a nonzero scale any desired readings can be produced in either frame. The distance measures the worst extra power needed to pass from one to the other near collision. Write \(Q_i(t,x)=x^\top G_i(t)x\). For every integer \(m\ge0\) the following are equivalent.

1. \(d_{ij}\le m\).
2. \(t^{2m}Q_j(t,x)\le Q_i(t,x)\) for every \(x\) and \(|t|\le1\).
3. For some \(C<\infty\), \(t^{2m}Q_j(t,x)\le C^2Q_i(t,x)\) for every \(x\) on any one set of nonzero scales accumulating at zero.

The third test uses a single constant uniform in both scale and direction. Contractivity of the normalized polynomial quotient improves that constant to one.

[DirectedLag](../../HilbertMetric/Kernels/DirectedLag.lean) `lag_le_iff`, `lag_zero`, `lag_triangle`, [LagMetric](../../HilbertMetric/Kernels/LagMetric.lean) `lag_interval`, `lag_germ`. For the analogous two-sided question with powers of \(\partial^{-1}\), see the earlier [interleaving distance on pseudodifferential lattices](../DifferentialVariationalLatticeInterleaving.lean). There the coefficient ring and the completion are different.

## The change of frame

There is one polynomial matrix \(S_{ij}\) satisfying
\[
 Y_i S_{ij}=X^{d_{ij}}Y_j .
\]
Thus \(S_{ij}(t)\) converts an input to the source frame into an input to the target producing the same readings multiplied by the indicated power. This matrix equals the identity at \(1\) and satisfies \(S_{ij}(t) S_{ij}(1/t)^\top=I\) for \(t\ne0\). On the unit circle it is unitary, and inside the disk it is contractive. It is itself the normalized frame of its column family.

If the sites are nonempty and \(L_j\) contains \(\mathbf1\), then \(S_{ij}(0)\ne0\). A common extra factor \(X\) would violate minimality for positive distance. At distance zero it would force every reading of \(L_j\) to vanish at zero. Without a unit this last argument can fail.

Take \(\Delta_i=\dim_\mathbb R B/L_i\). For any real vector \(v\), test both metrics in the same polynomial direction \(x_i(t)^\top=v^\top\operatorname{adj}(Y_i(t))\). Then
\[
 \begin{aligned}
 Q_i(t,x_i(t))&=t^{2\Delta_i}\|v\|^2,\\
 t^{2d_{ij}}Q_j(t,x_i(t))&=t^{2\Delta_i}\|S_{ij}(t)^\top v\|^2 .
 \end{aligned}
\]
The full limiting quadratic form \(v\mapsto\|S_{ij}(0)^\top v\|^2\) can therefore be measured. In the unital case at least one coordinate choice of \(v\) gives a strictly positive limit of the scaled ratio. Thus the worst rate is attained by a single polynomial family of directions. Changing \(v\) recovers much more than its exponent.

[FrameTransitions](../../HilbertMetric/Kernels/FrameTransitions.lean) `transition_eq`, `transition_unique`, `transition_inner`, `transition_ne_zero`, [TransitionPole](../../HilbertMetric/Kernels/TransitionPole.lean) `leading_gram`, `measured_transition`, `pole` and [RelativeLengths](../../HilbertMetric/Kernels/RelativeLengths.lean) `flat_test`, `relative_limit`, `exact_pole`.

## Composition

Changing frames twice gives a precise equality, including at collision,
\[
 \boxed{\quad S_{ij} S_{jk}=X^{d_{ij}+d_{jk}-d_{ik}} S_{ik}.\quad}
\]
The exponent is the excess over the direct route. With units and nonempty sites the product at zero is nonzero exactly when the two distances add to the direct distance. Then the product is the direct map. The reverse transition is the reversed transpose,
\[
 S_{ji}(t)=t^{d_{ij}+d_{ji}}S_{ij}(1/t)^\top.
\]
The highest entry degree of \(S_{ij}\) equals the round trip \(d_{ij}+d_{ji}\). Thus each arrow can be read as an object in the same class as the original linear families. Multiplication records a composite and the extra common delay.

The [inverse problem](JointResponseDiagrams.md) starts from these matrices alone with a distance table. It characterizes exactly which diagrams come from laws and how the absolute positions can vary.

[FrameTransitions](../../HilbertMetric/Kernels/FrameTransitions.lean) `transition_mul`, `transition_path`, [DiagramRecognition](../../HilbertMetric/Kernels/DiagramRecognition.lean) `based_transition`, `Realizes.diagram` and [RoundTripDegree](../../HilbertMetric/Kernels/RoundTripDegree.lean) `Diagram.reverse`, `degree`, `transition_family`.

## A product in the thermal corpus

Take finitely many laws on the same nonempty site space. For an array \(a=(a_{ij})\) of complex scalars, put a matrix in each block,
\[
 \rho_t(a)_{ij}=a_{ij} S_{ij}(t).
\]
It is a faithful unital representation at **every** real scale of the product
\[
 (a*_t b)_{ik}=\sum_j t^{d_{ij}+d_{jk}-d_{ik}}a_{ij}b_{jk}.
\]
Faithfulness at zero uses nonvanishing of each block. In particular it does not require linear independence among the matrices in different blocks. At \(t=0\) only shortest paths contribute.

This is precisely `Thermofield.MirrorLimit.compose`, the product obtained by normalizing one operation measured in several finite Gibbs purifications with integer spectra in a common basis. Every directed distance table above is realized by taking its columns as energy lists. Conversely [the interpolation construction](JointResponseInterval.md) realizes every finite table of this kind as distances between commutative laws, *all with identical images on every selection of up to \(k\) sites*. The product between comparisons can be noncommutative even when the individual laws are commutative. The common structure is a product of operations with their shifts. No identification of the underlying physical dynamics is needed.

[TransitionBlocks](../../HilbertMetric/Kernels/TransitionBlocks.lean) `Blocks.faithful`, `unit`, `multiplication`, [DirectedLag](../../HilbertMetric/Kernels/DirectedLag.lean) `lags_thermal`, [HiddenDistances](../../HilbertMetric/Kernels/HiddenDistances.lean) `Contact.tables`, `hidden_product` and [the thermal construction](../Thermofield/JointThermalResponses.md).

## What is familiar

Minimal shifts and induced maps modulo a uniformizer are already central to [He and Zhang's linked Grassmannians](https://arxiv.org/pdf/1910.08163#page=6), Notation 2.1, Proposition 2.10 and Lemma 2.11. Their projective lattice setting allows integer shifts between chosen representatives and uses convex configurations for its quiver results. The zero-scale multiplication here is the [distance algebra](https://arxiv.org/abs/2402.14466) for the directed table, up to index convention. The full powers are related to [orders described by exponent matrices](https://link.springer.com/article/10.1007/s13366-021-00600-4).

The questions specific to this model concern normalized polynomial operators at every scale, the inverse problem for actual embedded **algebras**, measurement of their relative lengths, and how much of the whole structure can remain inside one fibre of local observations.
