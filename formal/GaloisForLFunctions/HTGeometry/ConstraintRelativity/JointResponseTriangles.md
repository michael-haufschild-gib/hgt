# A coupling you can see in a triangle

[Overview](JointResponse.md) · [The reciprocal metric](JointResponseFrames.md) · [The rational example with three subspaces](JointResponseSites.md)

## Three experiments

Work over \(\mathbb R\) with readings through degree three. Use \(X\) for a formal parameter and \(t\) for its numerical value. Fix a number \(r\). One source gives the triples
\[
 A_r=\{(x,\ x+d,\ x+(2+rX)d):\ x\in\mathbb R[X]/X^4,\quad d\in(X^2)\}.
\]

**Take two instruments out of the apparatus.** Any pair can produce exactly the readings whose difference is divisible by \(X^2\). This holds for all \(r\), whichever pair is kept. Reconstruct the [canonical metric](JointResponseFrames.md) of any separate pair and its two rows have squared distance \(2t^4\), independent of \(r\).

**Keep all three instruments.** Try to read
\[
 b_c=(0,\ X^2,\ 2X^2+cX^3).
\]
There is a bounded input producing \(b_c\) up to collision precisely when \(c=r\). The same test works by asking one bounded operator to multiply the three rows by those gains. Changing just one third-order coefficient can destroy the answer.

**Measure lengths instead.** Draw the three rows of the normalized frame at one unknown \(0<t<1\). Each pair now gives a length in the *same* triangle. These three lengths determine both \(t\) and \(r\). This is possible because forming the joint geometry and then looking at two of its rows retains a relation lost in rebuilding a separate two-site geometry.

## The inverse

Let \(a,b,c\) now denote the **squared** lengths of sides \(01,12,02\), in that order. Define
\[
 H=\frac{4ab-(a+b-c)^2}{12},\qquad
 \boxed{\quad t=H^{1/12},\qquad r=\frac{2(b-a)}{t(c-2t^6)}.\quad}
\]
Here \(H\) is four thirds of the squared area. With
\[
 k=t^4(1-t^2)\frac{12}{12+r^2}
\]
the exact identities are
\[
 H=t^{12},\qquad c-2t^6=2k,\qquad b-a=ktr .
\]
The denominator is strictly positive in the given interval. At fixed \(t\), changing \(r\) leaves the area fixed. Its sign chooses the longer adjacent side. Interchanging labels 0 and 2 changes the sign. At \(t=1\) the rows are orthonormal for every law. Near the ends, exact identification gives no guarantee of numerical stability.

[SeparateDistance](../../HilbertMetric/Kernels/SeparateDistance.lean) `Triangle.separate_distance`, `factor`, [TriangleLaw](../../HilbertMetric/Kernels/TriangleLaw.lean) `Triangle.member_iff`, [TriangleSignal](../../HilbertMetric/Kernels/TriangleSignal.lean) `test_signal`, `test_gain`, [TriangleMeasurement](../../HilbertMetric/Kernels/TriangleMeasurement.lean) `base_excess`, `imbalance`, `denominator_pos` and [TriangleScale](../../HilbertMetric/Kernels/TriangleScale.lean) `area_det`, `area`, `identify`.

## What moves?

Take vectors
\[
 v=(-1,0,1),\qquad w=\tfrac r6(1,-2,1).
\]
The polynomial lift of \(A_r\) is
\[
 L_r=R\mathbf1+RX^2(v+Xw)+X^4R^3,\qquad R=\mathbb R[X].
\]
The successive planes in its factorization are
\[
 \langle\mathbf1\rangle,\quad\langle\mathbf1\rangle,\quad
 \langle\mathbf1,v\rangle,\quad\langle\mathbf1,v+w\rangle .
\]
All four dimensions stay the same. The last plane changes direction. The six-dimensional law has the same order of vanishing for **every** principal Gram determinant at every \(r\), including the full determinant \(t^{12}\). Yet \(G_r(st)=G_r(s)G_r(t)\) holds exactly at \(r=0\). Dilation \(X\mapsto sX\) sends readings for \(r\) to readings for \(sr\). Multiplication by \(X\) makes the distinction between any two slopes invisible.

The same construction works in arbitrarily many labels with a nonzero leading profile \(v\) and a correction \(w\) such that \(\mathbf1,v,w\) are mutually orthogonal. Every pair with distinct leading values again loses the correction. For a **known** \(t\in(0,1)\) and known \(v\), form
\[
 u=G(t)v-t^6 v .
\]
Then \(u=t^4(1-t^2)\|v\|^2(v+tw)/(\|v\|^2+\|w\|^2)\). The entire vector is recovered by
\[
 w=t^{-1}\left(\frac{\|v\|^2u}{v^\top u}-v\right).
\]
This higher-dimensional conclusion does not presume that the unknown scale can be recovered by the same triangle formula.

[LeadingProfile](../../HilbertMetric/Kernels/LeadingProfile.lean) `Bend.early`, `peel_family`, [TurningPlane](../../HilbertMetric/Kernels/TurningPlane.lean) `last_plane`, [PlaneDimensions](../../HilbertMetric/Kernels/PlaneDimensions.lean) `six`, [TriangleVolumes](../../HilbertMetric/Kernels/TriangleVolumes.lean) `proper`, `volume_orders`, [TriangleSignal](../../HilbertMetric/Kernels/TriangleSignal.lean) `scale_change`, `scale_exact`, `lag_one`, [SeparatedPairs](../../HilbertMetric/Kernels/SeparatedPairs.lean) `pair_iff`, [SingleScaleProfile](../../HilbertMetric/Kernels/SingleScaleProfile.lean) `response_excess`, `recover_normal`.
