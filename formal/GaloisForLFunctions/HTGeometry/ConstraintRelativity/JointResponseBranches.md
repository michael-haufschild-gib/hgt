# One law for Frobenius graphs and a real triangle

[Overview](JointResponse.md) · [General classification](JointResponseFibres.md) · [Measuring the triangle](JointResponseTriangles.md)

Consider the two integer records
\[
  (0,2,2),\qquad (0,2,-2).
\]
Polynomial readings on the three numbers \(0,2,-2\) produce the second record. They can produce every **pair** in the first one, but cannot produce all three entries of the first one at once. The arithmetic ghost ring on graphs \(1,2,4\) produces both. These are the **only two** unital integer subalgebras with those three pair images.

Change the scalars from integers to polynomials. Replace divisibility by 2 and 4 with agreement to chosen orders. The same classification now contains a family of triangles whose area stays fixed and whose shape measures one coefficient of the common law.

## Three contacts over an arbitrary commutative ring

Fix \(a,c\in R\). A contact \((a)\) on a pair means its image consists of **every** pair \((s,t)\) with \(a\mid t-s\). Prescribe the contacts \((a),(ac),(a)\) in order \(01,12,02\). The largest compatible algebra consists of
\[
 z(x,u,v)=(x,\ x+a u,\ x+a u+ac v).
\]
This notation does not require \(u,v\) to be unique.

**Classification.** Choose an ideal and one residue
\[
 (a)+\operatorname{Ann}(ac)\subseteq I,\qquad
 \bar r,\ 1+\bar c\bar r\in(R/I)^\times .
\]
The corresponding subalgebra consists of the records with
\[
 \boxed{\quad v-r u\in I.\quad}
\]
This test gives the same answer for every presentation of a record. Every law occurs exactly once, counting \(r\) modulo \(I\). The zero quotient is allowed. The order on the space of alternatives is
\[
 A(I,r)\subseteq A(J,s)\quad\Longleftrightarrow\quad I\subseteq J,\quad r-s\in J .
\]

The recovery has a direct interpretation. The possible changes of the last instrument alone are \((0,0,ac v)\), with \(v\in I\). Ask for readings 0 and \(a\) at the first two instruments. Any successful completion gives the residue \(r\). Multiplying two records, each vanishing at a different instrument, forces \((0,0,a^2 c)\) to occur. This is the source of the lower bound on \(I\).

[Definitions](ThreeContacts.lean) · [Closure and well-definedness](DifferenceLaw.lean) · [All pairs](ThreeProjections.lean) · [Independent changes](ThirdBranch.lean) · [Recovery](DifferenceRecovery.lean) · [Classification and inclusion](ThreeBranchClassification.lean)

### The fibre at a maximal contact

If \((a)\) is maximal and contains \(\operatorname{Ann}(ac)\), write \(k=R/(a)\). There is a bijection of sets
\[
 \{q\in k:1+\bar c q\ne0\}\ \simeq\ \{\text{joint laws with the prescribed pairs}\}.
\]
Zero encodes the largest law, which has no extra condition. A nonzero \(q\) imposes \(\bar v=q\bar u\). In particular, \(a\mid c\) gives the whole residue field. The nonzero points give mutually incomparable laws below the largest one. This parametrization makes no assertion of flatness across zero.

[Residues](ResidueParameter.lean) · [Equivalence](FibreOverAField.lean) · [Test for the largest law](LargestOrder.lean)

## When does one coordinate suffice?

Let \(D=(a)+\operatorname{Ann}(ac)=\{w:a^2 c\mid acw\}\). A generator is an attainable record \(z\) whose scalar polynomials \(f(z)\), evaluated coordinatewise, produce all the records. At precision \(d\), require equality modulo \(d\) at each site. The generator is shared by all outputs.

1. At precision \(ac\) one generator always suffices.
2. At precision \(a^2 c\) one suffices **exactly when** \(I=D\). In this case the single record \(z(0,1,r)\) suffices at *every* precision \(ac\,a^n\).
3. For exact polynomial generation one also needs a lift \(s\equiv r\bmod I\) with \(acs\mid ac\) and \(a(1+cs)\mid a\). Over a domain with \(ac\ne0\), this says \(s,1+cs\) must both be units in \(R\).

The first decisive precision comes from Newton interpolation. After fitting the first two entries with an affine polynomial, the last changes by multiples of \((z_2-z_0)(z_2-z_1)\). That product is always divisible by \(a^2c\). At this precision every polynomial in a fixed record is affine in it. With \(I=D\), lifting a scalar inverse produces quadratic representatives to every specified order. The polynomial may depend on the order.

At a maximal contact as above the alternatives are especially simple. The record \((0,a,a)\) is possible if and only if **every** single generator fails at precision \(a^2c\). One test describes the availability of an intervention, the other a limit on compression.

[Normalization](OneGenerator.lean) · [Lower ideal](SmallestCorrection.lean) · [Exact criterion](GeneratorsAndLifts.lean) · [Newton interpolation](ThreeValueInterpolation.lean) · [Necessity](AffineResidue.lean) · [Lifting](LiftOneValue.lean) · [Finite test](ContactGenerator.lean) · [Complementary tests](ContactOrTransfer.lean)

## Arithmetic

For the [ghost ring](../../AbsoluteGeometryOfSpecZ/TheGhostRingOfTheArithmeticSquare.lean), take the graphs \(1,p,p^2\) at any prime \(p\). Their [pair ideals](../../AbsoluteGeometryOfSpecZ/TheFrobeniusGraphsMeetInThePrimes.lean) give \(a=c=p\). Thus there are exactly \(p\) unital integer orders with the same pair images. They consist of

* the order of all \((x,x+pu,x+pu+p^2v)\),
* one order for each \(q\in\mathbb F_p^\times\) with \(v\equiv qu\bmod p\).

**Which order is the actual image?** The transfer \(V_p(1)\) gives \((0,p,p)\). Only the first order admits it. Equivalently, every candidate has a single generator modulo \(p^2\), and the actual image is the unique one with *no* single generator modulo \(p^3\). Every competitor has one generator that works at all finite powers of \(p\).

Over the integers, the only slope lift with \(s,1+ps\in\{\pm1\}\) occurs at \(p=2,\ s=-1\). There the second order is exactly the trace of \(\mathbb Z[T]\) on \(0,2,-2\). For \(p>2\) **none** of the candidates admits one global generator. This sharpens the [earlier index comparison](../../AbsoluteGeometryOfSpecZ/TheGraphsAreGluedAlongTheirContacts.lean) by describing every alternative and the operation selecting the observed one.

[Count and formula](PrimeLaw.lean) · [The planar alternative](IntegerPlane.lean) · [Actual ghost map](GhostChoice.lean) · [The sharp precision](GhostThreshold.lean)

## Geometry

Take \(R=\mathbb R[X]\), \(a=X^2,\ c=1,\ I=(X^2)\). Choose
\[
 r=1+\lambda X\pmod{X^2}.
\]
Then \(v\equiv(1+\lambda X)u\bmod X^2\) means precisely
\[
 z_1-z_0\in(X^2),\qquad
 z_2-z_0\equiv(2+\lambda X)(z_1-z_0)\pmod{X^4}.
\]
This is the full polynomial preimage of the [triangle law](JointResponseTriangles.md). A shape measurement at one unknown scale inside \((0,1)\) recovers \(\lambda\). Thus it reads the first derivative of the residue in the algebraic classification.

The record \((0,X^2,2X^2+\lambda X^3)\) generates the law through **every** finite power of \(X\). There is a global polynomial generator precisely for \(\lambda=0\). In fact the existence of a global generator is equivalent in this family to the multiplicative scale law \(G(st)=G(s)G(t)\) for its normalized metric. These two questions are asked in different languages and have the same answer.

This distinction depends on the ground ring. Approximation at all powers of \(X\) tests the contact at zero. Exact polynomial generation also tests what happens away from zero. The statement about polynomial generation should not be read as a failure to produce formal power series.

There is a second geometric test. Add one independent signal \(b_s=(0,X^2,2X^2+sX^3)\) to the normalized Gram matrix \(G\). Its determinant originally has order twelve. The new determinant of \(G+b_s b_s^\top\) has order **twelve if \(s=\lambda\), ten otherwise**. The test with \(s=0\) detects global polynomial generation from the volume of an augmented experiment.

A third test uses [the state of the device](JointResponseMemory.md#an-experiment-in-six-dimensions). The same signal preserves determinant order exactly when it loads zero net state in two specified impulses. Among all reversible finite-dimensional linear devices with fixed input and output labels, global generation is equivalent to having two smallest devices fitting the normalized frame at any four distinct settings in \((0,1)\).

[Identification](TriangleBranch.lean) · [Single generators and scale](TriangleGenerator.lean) · [Volume measurement](TriangleChannel.lean) · [State and continuation](TriangleCorrespondence.lean)

## Prior work and scope

The largest law is the [generalized spline ring](https://arxiv.org/abs/1306.0801) for the three edge ideals. The fibre asks for all subalgebras with **the same images** on every edge. Counting finite-index subrings of \(\mathbb Z^n\) by index is an established problem with [matrix descriptions](https://arxiv.org/abs/1609.06433). The theory of [schemes of monogenic generators](https://arxiv.org/abs/2108.07185) already studies generators and [local forms of monogenicity](https://arxiv.org/abs/2205.04620) for finite locally free algebras. The corpus’s [local Nakayama argument](../LocalNakayamaMonogenic.lean) tests generation modulo the maximal ideal times the algebra. Here the congruence is in **ambient coordinates**. In general \(A\cap dR^3\) is larger than \(dA\). The prescribed pair images allow explicit tests over arbitrary commutative bases and identify two concrete systems on the same parameter space of ideals and residues. No priority claim follows from that identification.
