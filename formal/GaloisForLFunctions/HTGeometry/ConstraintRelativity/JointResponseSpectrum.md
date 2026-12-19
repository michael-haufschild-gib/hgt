# One change of scale selects an infinite response

[Overview](JointResponse.md) · [Three sites](JointResponseTree.md) · [The normalized frame](JointResponseFrames.md)

At every precision use **the same three sites and the same operation**. The result is a unique algebra at each height and an automatically consistent sequence of answers. That sequence is a positive spectral response already studied independently in the corpus.

## The finite experiment

For \(N\ge1\), the image on each pair consists of all pairs of polynomials over \(\mathbb R\) agreeing modulo \(X^N\). At height \(h\) the full colength is \(2N+h\), where \(0\le h\le N\). Start with any unital \(\mathbb R[X]\)-subalgebra \(L\) satisfying just these specifications.

Write \(Y_L(t)\) for its normalized frame. Fix \(0<a,b<1\). Here is a test using separated readings. For arbitrarily small nonzero \(t\), can one adjust the inputs by a uniformly bounded matrix \(S_t\) so that
\[
 Y_L(t) S_t=t^m A(t)Y_L(bt),\qquad
 A(t)=\begin{pmatrix}
  1&0&0\\
  t&1-t&0\\
  a+t-1&(1-a)(2-t)&a(1-t)
 \end{pmatrix}?
\]
The matrices \(S_t\) may vary freely. The control has degree one, independent of precision, height and the unknown law. It acts on the actual readings, fixes the common reading, and transforms the two successive differences by
\[
 \begin{pmatrix}1-t&0\\1-a&a(1-t)\end{pmatrix}.
\]
It is a linear intervention. It need not preserve pointwise products.

**At \(m=0\) exactly one law passes.** For any other \(L\) on the same level, the least \(m\) making the test pass is
\[
 \boxed{d(L,L_*)=\delta(L)-\delta(L+L_*).}
\]
This is also half the drop in determinant order on adding an independent source with law \(L_*\). The determinant order of either source alone stays fixed.

## Why the answer is a spectrum

The classification of [three projections](JointResponseBranches.md) forces
\[
 L=\{(x,x+X^Nu,x+X^Nu+X^Nv):v-su\in(X^h)\}
\]
for a residue \(s\) with \(s,1+s\) units modulo \(X^h\) at positive height. A bounded adjustment exists precisely when the linear intervention takes every polynomial reading into \(L\) after multiplication by \(X^m\). This follows from the monomial determinant of the frame. Its adjugate turns boundedness back into divisibility.

Testing just the generator with increments \(u=1,v=s\) gives the complete condition
\[
 X^h\mid X^m \left((1-X)\big(s(X)-a\,s(bX)\big)-(1-a)\right).
\]
Every other increment has an extra term divisible by \(X^h\). Dividing out the attenuation leaves the first \((h-m)_+\) coefficients. Multiplication by \(1-X\) takes first differences, so these coefficients must be
\[
 s_j=M_j=\frac{1-a}{1-ab^j}.
\]
Thus the least repair is exactly the number of coefficients after the longest common prefix with the chosen law, including the first discrepancy. These are the distances in the tree.

[SpectralResidue](SpectralResidue.lean) `read_moments` · [ScaleMixer](ScaleMixer.lean) `repair`, `bounded_action`, `calibration`, `distance` · [ScaleSelection](ScaleSelection.lean) `stratum`, `identifies`, `unique`, `measured`

Now take **any** successful tests at the maximal heights \(h=N\). Query the third site after placing \(0,X^N\) at the first two. Subtract \(X^N\) and divide by \(X^N\). Every permitted answer agrees with \(M\) through degree \(N-1\). Two answers at any resolutions agree on their overlap. Neither a consistency axiom nor an infinite spectral measure entered the test.

The normalization matters. As \(N\) grows all raw differences become divisible by larger powers of \(X\). It is the sequence of **normalized increments** that has the nonconstant limit. The moment sequence has the positive representation
\[
 M_j=\int x^j\,d\mu(x),\qquad
 \mu=(1-a)\sum_{k\ge0}a^k\delta_{b^k}.
\]
Every finite Hankel determinant is positive. Even locally approximating all finite lists of coefficients with a fixed number of spectral lines is impossible.

[ScaleSelection](ScaleSelection.lean) `test`, `simultaneous`, `coherent`, `all_readings`, `support` · [Geometric Källén–Lehmann response](../GeometricKallenLehmannResponse.lean)

## What becomes infinite

For the ordinary derivation over \(\mathbb C(z)\), both the formal mass-resolvent response and its Euclidean propagator are **hypertranscendental**,
\[
 R(z)=\sum_{j\ge0}M_j z^j,\qquad -zR(-z).
\]
No polynomial differential equation with rational-function coefficients describes either one. This is stronger than the absence of a finite linear state model. The distinction is sharp. There is a short equation using the **change of scale**,
\[
 R(z)-aR(bz)=\frac{1-a}{1-z}.
\]
The [formal hypertranscendence result in the corpus](../GeometricKallenLehmannHypertranscendence.lean) covers all \(0<a,b<1\), including multiplicatively dependent parameters. [SelectedSpectrum](SelectedSpectrum.lean) `forced` starts from just the bounded comparisons and reads the two germs. Every finite law has only finitely many free coefficients. Differential transcendence is a statement about the common infinite response.

The spectral distribution itself is familiar. Substitute \(q=b,\ \alpha=a/b,\ \beta=1\) in the [little \(q\)-Jacobi weights](https://dlmf.nist.gov/18.27#E14) and normalize the total mass. For \(a=b^\alpha\) with positive integral \(\alpha\), diagonal scaling relates its Hankel matrices to [quantum Hilbert matrices](https://arxiv.org/abs/math/0703546). The general theory of [linear difference equations and hypertranscendence](https://arxiv.org/abs/1910.01874) is another close precedent. The point here is that the same finite comparison measures both which spectral coefficients are forced and how far a competing law lies from exact agreement.

This is a model of a spectral representation. No assertion about a specific quantum field, its dynamics or the origin of the externally imposed control follows.

## How far away is finite memory?

Suppose now that the normalized response has to be produced by a linear system of dimension \(d\ge1\). Allow an arbitrary real matrix \(D\) and scalar readings \(f_j=u^\top D^jv\), including Jordan blocks. Even allow a different such fit for every finite window and desired accuracy. At precision \(N\) feed the jet of \(f\) into the experiment. As before, one may choose **any** algebra with the given pairs and maximal height that accepts this input.

The minimum possible delay is exactly
\[
 \boxed{\quad m_{\min}(N,d)=(N-2d)_+.\quad}
\]
One response attains this optimum at **every** precision. It is the moment sequence of the \(d\)-node Gauss rule for \(\mu\), a probability distribution with distinct nodes strictly between zero and one. Equality at any single \(N\ge2d\) forces that entire response, including coefficients beyond the measured window. This uniqueness concerns the output sequence. It leaves freedom to choose state coordinates.

The reason is that delay \(m\) requires \(N-m\) correct initial coefficients. At \(2d+1\) coefficients the leading Hankel block of size \(d+1\) would be simultaneously singular and positive definite. At \(2d\), [Gauss quadrature](https://dlmf.nist.gov/3.5.v) gives exactness. Applying the linear weights \(X\) and \(1-X\) to the squares of the cardinal polynomials puts every node in the open interval. Finally two sequences of dimensions \(d,e\) agreeing on \(d+e\) coefficients agree everywhere. Apply the recurrence of the first to the second. The discrepancy still solves the second recurrence and starts with enough zeros to force all of them.

[FiniteAgreement](FiniteAgreement.lean) `finite_agreement`, `hankel_ceiling` · [InteriorQuadrature](InteriorQuadrature.lean) `at_node`, `quadrature` · [SpectralCompression](SpectralCompression.lean) `trial_agrees`, `optimal`, `frontier`, `achievable`

Here two dimensions have to be distinguished. All the competing three-site laws at this height have \(3N\) states in the realization of the full frame. The variable \(d\) measures the memory of a generator for one normalized answer **across resolutions**. It can be much smaller. The lower bound links it to the cost of a change of scale.

## A positive stochastic version of the same experiment

There is a family of channels with strictly positive probabilities, even at both endpoints. Write \(g_c(t)=(1-a)(1+(c-1)t)\), with \(0<c\le2\). Use
\[
 B_c(t)=\frac14\begin{pmatrix}
 2&1&1\\
 1+t&2-t&1\\
 1+t-g_c(t)&1+(1-a)(1-t)+g_c(t)&1+a(1-t)
 \end{pmatrix}.
\]
Every entry is positive on \([0,1]\). Each row sums to one. The whole matrix \(B_c(0)\) is independent of \(c\). At \(c=1\) the test at zero delay is exactly the original test on the prescribed laws. A common output and an invertible constant factor on the differences do not affect it.

At general \(c\) it still selects just one law and its least repair still measures distance to that law. What changes is the selected answer,
\[
 (1-X)(s(X)-a s(bX))\equiv g_c(X)\pmod{X^h},
 \qquad f_0=1,\qquad f_j=cM_j\quad(j\ge1).
\]
The positive matrix acts on readings. Positivity of a **measure representing the normalized output** is a different condition. The latter holds exactly at \(c\le1\). In particular, a stochastic test can be perfectly coherent at every precision even when its output admits no positive spectral measure on the real line.

[StochasticControl](StochasticControl.lean) `stochastic`, `channel_identifies`, `channel_distance`, `equal_experiments` · [SpectralMeasure](SpectralMeasure.lean) `probability`, `representable`, `hamburger`
