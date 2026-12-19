# What can be reconstructed from comparisons alone?

[Overview](JointResponse.md) · [Frames](JointResponseFrames.md) · [Measuring a transition](JointResponseTransitions.md) · [Fixed local records](JointResponseInterval.md)

Suppose we have lost the individual apparatuses. We retained instructions for converting one to another at each separation and know how many common powers the conversion costs. **Which lists of instructions are physically consistent in the finite model? Which could have come from laws closed under pointwise multiplication?**

There is a complete answer. It reconstructs absolute positions up to one common matrix factor. On the original sites, the additional test for realizability by algebras is a test on just one direction. Even that restriction disappears if a fixed extra summand is allowed.

## Input and tests

Use \(R=\mathbb R[X]\), \(B=R^I\) with a nonempty finite set of real site coordinates \(I\). The indices \(i,j,k\) label objects, each to be an entire family in \(B\). Assume at least one object. Give a table \(d_{ij}\) of integers and square polynomial matrices \(S_{ij}\) on \(I\). The following tests use these data alone.

* \(0\le d_{ij}\le D,\ d_{ii}=0,\ d_{ik}\le d_{ij}+d_{jk}\).
* \(S_{ii}=I,\ S_{ij}(1)=I,\ S_{ij}(t) S_{ij}(1/t)^\top=I\) for real \(t\ne0\).
* \(S_{ij}S_{jk}=X^{d_{ij}+d_{jk}-d_{ik}} S_{ik}\).

These three conditions define a diagram. Say the arrows are **primitive** when \(S_{ij}(0)\ne0\) for every ordered pair. This matrix can be singular.

### Linear families

For a primitive diagram there is a **unique** tuple of linear families \(L_i\) with \(\sum_i L_i=B\), whose [minimal delays and transitions](JointResponseTransitions.md) are the specified \(d_{ij},S_{ij}\). They satisfy \(X^D B\subseteq L_i\subseteq B\). If \(D\) is the largest delay this is the least common precision for linear families, because a target of precision \(m\) absorbs every source after \(m\) powers. For a general linear family a zero-delay arrow can vanish at zero. The statement restricts to primitive arrows.

Write \(Y_i\) for these canonical frames. All solutions by normalized polynomial frames \(Z_i\), dropping the spanning condition, are precisely
\[
 \boxed{\quad Z_i=A Y_i\quad\text{for all }i,\qquad
     A(1)=I,\quad A(t)A(1/t)^\top=I .\quad}
\]
Here \(A\) is polynomial and common to the whole list. It is the canonical frame of \(\sum_i Z_i B\). In particular the ambiguity in the absolute metrics is one simultaneous congruence \(G_i\mapsto A G_i A^\top\). A change of basis at each point independently would lose this conclusion.

### Algebras

A diagram of primitive arrows occurs between unital **algebras** on exactly these sites if and only if
\[
 \boxed{\qquad S_{ij}\mathbf1=X^{d_{ij}}\mathbf1\quad\text{for all }i,j.\qquad}
\]
Precision \(2D\) suffices. The normalized spanning solution need only be linear. The theorem guarantees an algebra realization after a possible common factor. It does not assert that \(2D\) is always necessary. Every actual diagram of algebras passes all four tests and has primitive arrows.

[IncomingFamilies](../../HilbertMetric/Kernels/IncomingFamilies.lean) `Diagram`, [DiagramFactorization](../../HilbertMetric/Kernels/DiagramFactorization.lean) `Diagram.classification`, `Carries.factor`, [DiagramRecognition](../../HilbertMetric/Kernels/DiagramRecognition.lean) `Diagram.realizes`, `realizes_unique`, `law_criterion`, [AlgebraTransitions](../../HilbertMetric/Kernels/AlgebraTransitions.lean) `Diagram.some_algebras`.

## Reconstruction

There is no origin to choose in the list and no path dependence to resolve. Form one module per target,
\[
 F_i=\sum_j X^{D-d_{ij}}S_{ij}B,\qquad W_i=Y_{F_i}.
\]
The diagonal term supplies \(X^D B\). The composition rule makes \(S_{ij}F_j=X^{d_{ij}}F_i\) term by term.

Two polynomial bases satisfying the normalization and inverse rule with the same columns *as a module* coincide. Indeed, their transition in both directions is polynomial. One transition is the transpose of the other at the inverse parameter, forcing degree zero, and evaluation at one fixes the constant. This lifts the module identity to
\[
 S_{ij} W_j=X^{d_{ij}}W_i .
\]
Consequently the required absolute frames are
\[
 \boxed{\qquad Y_i=X^D W_i^{-1},\qquad L_i=Y_i B.\qquad}
\]
These are polynomial, since \(X^D B\subseteq F_i\). The defining identity \(Y_i S_{ij}=X^{d_{ij}}Y_j\) follows. Primitivity makes the shift minimal, as any smaller shift would force every entry of \(S_{ij}\) to vanish at zero.

For **any** solution \(Z_i\), the construction gives \(Z_i F_i=X^D\sum_j Z_jB\). For \(Z=Y\) the left side is \(X^D B\), proving spanning. In general, if \(A\) is the canonical frame of that sum, uniqueness of normalized bases gives \(Z_i W_i=X^D A\), hence \(Z_i=A Y_i\). This also explains the role of keeping the whole polynomial change of frame. The map at zero alone does not enter the reconstruction as an invertible change of basis.

[NormalizedFrame](../../HilbertMetric/Kernels/NormalizedFrame.lean) `Based.unique`, [ColumnFamilies](../../HilbertMetric/Kernels/ColumnFamilies.lean) `Based.eq_columns`, [ComplementaryFrames](../../HilbertMetric/Kernels/ComplementaryFrames.lean) `frame_complete`, `complement_involution`, `Based.precision`, [IncomingFamilies](../../HilbertMetric/Kernels/IncomingFamilies.lean) `Diagram.interlace`, [DiagramSolution](../../HilbertMetric/Kernels/DiagramSolution.lean) `carries`, `Carries.sum`, `spans` and [RoundTripDegree](../../HilbertMetric/Kernels/RoundTripDegree.lean) `Based.minimal`.

## Why one direction suffices

A real vector \(v\) is available as a constant reading at every object of the spanning solution precisely when \(S_{ij}v=X^{d_{ij}}v\) throughout. In the forward direction each normalized frame fixes such a vector. Conversely the equations imply that the images \(Y_i v\) are a single polynomial vector \(w\). Pair \(w(1/t)\) with the columns of \(Y_i(t)\). The answers are constant by the inverse rule. The columns span \(B\), so each coordinate of \(w(1/t)\) is itself polynomial in \(t\). Thus \(w\) is constant, equal to \(v\) at one.

Apply this to \(\mathbf1\). The common unit in all the \(L_i\) allows the same modification at every object,
\[
 U_i=R\mathbf1+X^D L_i.
\]
The two correction terms in a product multiply to order \(2D\), already unrestricted. Each \(U_i\) is an algebra. In the [plane construction](JointResponseFrames.md#building-the-geometry), the first \(D\) planes are the common constant line. Removing these planes returns \(L_i\). Therefore all frames have acquired precisely the same left factor and every transition is unchanged.

[CommonDirections](../../HilbertMetric/Kernels/CommonDirections.lean) `common_image`, [DiagramDirections](../../HilbertMetric/Kernels/DiagramDirections.lean) `Diagram.directions`, `unit`, [CommonContact](../../HilbertMetric/Kernels/CommonContact.lean) `Contact.peel_pad`, `pad_frame` and [AlgebraTransitions](../../HilbertMetric/Kernels/AlgebraTransitions.lean) `padded_carries`.

## The freedom inside a local record

For any \(k\ge1\), add \(k\) sites. Fix the orthogonal residual \(P\) of the [interpolation construction](JointResponseInterval.md) once, independently of the diagram and of \(D\). Drop the test on \(\mathbf1\). Every primitive diagram can be realized between laws with the same partial record at precision \(2D\), in the following precise sense. All images on sets of at most \(k\) sites consist of all tuples agreeing modulo \(X^D\). The full transition is
\[
 \widetilde S_{ij}=P^\top S_{ij}P+ X^{d_{ij}}(I-P^\top P).
\]
The first summand is exactly the original diagram in orthogonal coordinates. The remaining \(k\) directions only carry the scalar delay. Thus **even the entire diagram of maps** can be prescribed on the hidden summand. Compression by \(P\) recovers each matrix, the absolute metric after a scalar correction, and the distance table. The site count is sharp for the full interval under the [stated contact hypotheses](JointResponseInterval.md#why-this-many-sites). No sharp count is claimed for a single diagram.

[ResidualComplement](../../HilbertMetric/Kernels/ResidualComplement.lean) `Contact.complementary_transfer`, [HiddenDiagrams](../../HilbertMetric/Kernels/HiddenDiagrams.lean) `full_transition`, `every_diagram`.

The algebraic origin of common-factor ambiguity is familiar from [ordered groups of pure paraunitary matrices](https://arxiv.org/abs/1806.06971). Multiplication by the same factor cancels in every relative comparison. The extra content here is the explicit reconstruction at the stated precision, the criterion for embedded algebra laws with a given unit, and the representation with fixed local data. Priority for this combination is open.
