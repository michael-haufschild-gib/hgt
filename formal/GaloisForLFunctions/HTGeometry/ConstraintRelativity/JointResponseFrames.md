# From common readings to a metric

[Overview](JointResponse.md) · [A triangle](JointResponseTriangles.md) · [Distances between laws](JointResponseTransitions.md) · [Finite questions](JointResponseConfiguration.md)

A law specifies which readings can belong to one source. Geometry specifies the cost of making readings with that source. In a finite real model with one common parameter, **each law has a canonical geometry, and one can recognize exactly which geometries occur**.

## The two descriptions

Fix finitely many labelled sites \(I\) and precision \(N\). Put \(R=\mathbb R[X]\), \(B=R^I\). A family is an \(R\)-submodule
\[
 X^N B\subseteq L\subseteq B.
\]
Equivalently it is the inverse image of a real subspace of \((R/X^N)^I\) stable under simultaneous multiplication by \(X\). We call it a **law** if it contains \(\mathbf1\) and is closed under pointwise multiplication. This means that its reduction is a subalgebra containing every common scalar jet. Fix the scale coordinate and the Euclidean inner product for which the site labels are orthonormal.

On the geometric side take real polynomial matrices \(G\) indexed by \(I\). Each entry has degree at most \(2N\). Impose
\[
 G=G^\top,\qquad G(t)\succeq0,\qquad G(t)G(1/t)=I
 \qquad(t\in\mathbb R\setminus\{0\}).
\]
Call such a matrix **reciprocal**. At \(1\) it is the identity. At \(0\) it can be singular. A vector \(x\) of coefficients gives a squared length \(x^\top G(t)x\), so all matrix inequalities here are comparisons of quadratic forms. The parameter \(t\) measures separation. In specific models it can come from a physical control.

**Classification.** There is exactly one reciprocal \(G_L\) per family and exactly one family per reciprocal \(G\). Two further conditions pick out the laws,
\[
 \boxed{\quad G\mathbf1=\mathbf1,\qquad
          G(t)\circ G(t)\preceq G(t)\quad (|t|\le1).\quad}
\]
Here \(\circ\) means entrywise multiplication. This test refers to the geometry alone. In particular it does not quantify over candidate multiplication tables or lifts.

[BranchPolynomials](../../HilbertMetric/Kernels/BranchPolynomials.lean) `Depth.mem`, [MetricClassification](../../HilbertMetric/Kernels/MetricClassification.lean) `metric_classification`, [LawMetric](../../HilbertMetric/Kernels/LawMetric.lean) `law_classification`. Lean namespace `HilbertMetric.PolynomialFrame` throughout.

## Building the geometry

Start at \(L_0=L\). At step \(j\) keep the plane of zeroth coefficients \(W_j=L_j(0)\), let \(P_j\) be orthogonal projection onto \(W_j\), and set
\[
 E_j(X)=P_j+X(I-P_j),\qquad
 L_{j+1}=\{v\in B:E_jv\in L_j\}.
\]
The components normal to \(W_j\) vanish at zero. Dividing precisely those components by \(X\) removes a layer. After \(N\) steps there are no constraints left. Then
\[
 Y_L=E_0 E_1\cdots E_{N-1},\qquad L=Y_LB,\qquad G_L=Y_LY_L^\top .
\]
The rows of \(Y_L(t)\) are the sites drawn as vectors. Their Gram matrix is \(G_L(t)\). Their dot products with one common input vector give a set of joint readings. The rows form a basis at every nonzero \(t\). Their limiting mutual positions encode the restrictions as \(t\to0\).

Two facts are important. First, \(P_j W_{j+1}=W_j\). Hence the dimensions increase weakly, while the planes themselves can turn. Second, the factors are unitary at complex arguments of modulus one and equal the identity at \(1\). This normalization selects the basis using the given calibration. A general polynomial basis with the same image need not have the same Gram matrix.

In reverse, start with \(W_0=\operatorname{im}G(0)\). For nonzero \(t\) remove the first step by forming \(E_0(1/t)G(t)E_0(1/t)\). This extends to a reciprocal polynomial matrix of degree at most \(2N-2\) for \(N>0\). The key is two-sided positivity. If a symmetric positive matrix polynomial vanishes at zero, its linear coefficient vanishes too. Apply this after compression at zero and again to the reversed polynomial at infinity. This recovers the whole sequence of planes without choosing eigenvectors.

[RemovingALayer](../../HilbertMetric/Kernels/RemovingALayer.lean) `covers`, `Depth.peel_depth`, [CollisionFrame](../../HilbertMetric/Kernels/CollisionFrame.lean) `represents`, `frame_det`, [CircleFrame](../../HilbertMetric/Kernels/CircleFrame.lean) `frame_inner`, `frame_one`, [PositiveDivision](../../HilbertMetric/Kernels/PositiveDivision.lean) `double_zero`, [ReciprocalReduction](../../HilbertMetric/Kernels/ReciprocalReduction.lean) `reduce_reciprocal`, [MetricClassification](../../HilbertMetric/Kernels/MetricClassification.lean) `realize_metric`.

## Two experiments with the same answer

For a polynomial signal \(b\), test if there is a bounded vector \(u(t)\) with \(Y_L(t)u(t)=b(t)\) as the sites approach collision. Equivalently,
\[
 b\in L\quad\Longleftrightarrow\quad
 \exists c\ \ \forall |t|\le1,\quad b(t)b(t)^\top\preceq c^2G_L(t).
\]
One can even allow unrelated bounded solutions on a set of nonzero scales accumulating at zero. The denominator in the inverse frame is a power of \(t\). Boundedness along this set forces each numerator to have the corresponding zero. One polynomial vector then solves the equation identically.

In the second experiment, each row \(i\) must be multiplied by \(b_i(t)\) by **one** bounded operator applied to every row. Write \(D_b\) for the diagonal matrix with entries \(b_i\). The possible gains are exactly those \(b\) satisfying
\[
 bL\subseteq L
 \quad\Longleftrightarrow\quad
 \exists c\ \ \forall |t|\le1,\quad D_b(t)G_L(t)D_b(t)^\top\preceq c^2G_L(t).
\]
For a law these are precisely the possible readings. The product puts every reading into the gain algebra. The unit recovers the reading from its action. This is the moving-vector form of the [common action on static subspaces](JointResponseConfiguration.md).

[BoundedInterpolation](../../HilbertMetric/Kernels/BoundedInterpolation.lean) `fits_iff`, [BoundedGains](../../HilbertMetric/Kernels/BoundedGains.lean) `stabilizer`, `realization`, [MetricReadings](../../HilbertMetric/Kernels/MetricReadings.lean) `member`, `operator_test`, [LawMetric](../../HilbertMetric/Kernels/LawMetric.lean) `signal_gain`.

## Operations

For two families at possibly different precisions, inclusion becomes the ordinary pointwise Loewner order throughout \(|t|\le1\),
\[
 L\subseteq H\quad\Longleftrightarrow\quad G_L(t)\preceq G_H(t).
\]
In particular any finite comparison constant on scales accumulating at zero improves to one on the interval for these normalized metrics. This improvement has a reason. The right factor in the polynomial division \(Y_L=Y_H S\) is unitary on the unit circle and hence contractive inside it.

For a real linear map \(R\), let \(c\ge0\) be any bound for its ordinary Euclidean operator norm. Then
\[
 RL\subseteq U \quad\Longleftrightarrow\quad
 R G_L R^\top\preceq c^2 G_U.
\]
For a bilinear map \(m\) use its matrix \(M\) on the **Hilbert tensor product**, with \(c\) bounding that matrix norm. Apply the operation over the common polynomial parameter. Then
\[
 m(L,H)\subseteq U\quad\Longleftrightarrow\quad
 M(G_L\otimes G_H)M^\top\preceq c^2G_U .
\]
Both inequalities require every \(|t|\le1\). If closure holds, exactly the constants permitted by the matrix at \(1\) work. For a polynomial operation the test instead asks for *some* finite constant. Two cases explain the reach of this statement.

* Pointwise multiplication selects equal indices. The tensor product compresses to the Hadamard product, with norm bound \(1\). This gives the algebra test above.
* Matrix multiplication on \(q\times q\) entries contracts an intermediate index. Its tensor norm bound is \(\sqrt q\). For the diagonal metric with entries \(t^{2d_{ij}}\), the product condition becomes \(d_{ik}\le d_{ij}+d_{jk}\). Fixing the identity adds \(d_{ii}=0\). These are precisely the arrays from [simultaneous Gibbs mirrors](../Thermofield/JointThermalResponses.md). The maps between *different* laws give a second realization of the [actual multiplication at each scale](JointResponseTransitions.md).

[MetricComparison](../../HilbertMetric/Kernels/MetricComparison.lean) `divide_of_bound`, `comparison_iff`, [OrderOfFrames](../../HilbertMetric/Kernels/OrderOfFrames.lean) `order`, `of_basis`, [LinearMetric](../../HilbertMetric/Kernels/LinearMetric.lean) `exact_linear`, [BilinearMetric](../../HilbertMetric/Kernels/BilinearMetric.lean) `exact_bilinear`, `polynomial_bilinear`, [ProductMetric](../../HilbertMetric/Kernels/ProductMetric.lean) `algebra_metric` and [ThermalMetric](../../HilbertMetric/Kernels/ThermalMetric.lean) `Thermal.spectra`.

## Forgetting sites

On linear families, intersection and sum correspond to meet and join *among reciprocal metrics*. On algebras an ordinary sum may fail to be closed under products.

Write \(L|_S\) for the image on a subset of the sites. There are two ways to measure it. The principal block \(G_L[S,S]\) measures the selected rows in the **original** configuration. Rebuilding the canonical geometry from their allowed readings gives the **least reciprocal majorant** of that block. In symbols, for every reciprocal \(K\) on \(S\),
\[
 G_{L|_S}\preceq K\quad\Longleftrightarrow\quad G_L[S,S]\preceq K .
\]
This operation can erase exactly the shape one wants to see. [A triangle](JointResponseTriangles.md) gives an explicit case.

What survives even at the level of orders? Let \(\Delta(S)=\dim_{\mathbb R}R^S/(L|_S)\). Then
\[
 \det G_L[S,S]=t^{2\Delta(S)}p_S(t),\qquad p_S(t)>0\ \text{for every real }t.
\]
For all sites \(p_I=1\). In the [dual configuration](JointResponseConfiguration.md) of a law, write \(P_i^*\) here for the subspace of questions from site \(i\) inside the dual of the law, each of dimension \(N\). Then
\[
 \Delta(S)=N|S|-\dim\sum_{i\in S}P_i^*,\qquad
 \Delta(S\cup\{j\})-\Delta(S)=\dim\left(P_j^*\cap\sum_{i\in S}P_i^*\right)\quad(j\notin S).
\]
Thus the exponent of a volume ratio measures how many questions at a new site have already been asked. The actual polynomial factor carries more information.

[MetricRestriction](../../HilbertMetric/Kernels/MetricRestriction.lean) `least_majorant`, `metric_meet`, `metric_join`, [GramOrder](../../HilbertMetric/Kernels/GramOrder.lean) `volume`, [SubfamilyVolumes](../../HilbertMetric/Kernels/SubfamilyVolumes.lean) `span_rank`, `extra_loss`, `volumes`.

## What a change of scale detects

The dimension of the reduced family is \(\sum_{j<N}\dim W_j\). Four equivalent conditions detect something that these dimensions miss.

1. Every homogeneous term of every \(b\in L\) belongs separately to \(L\).
2. The planes are nested. Equivalently adjacent projections commute.
3. \(G_L(st)=G_L(s)G_L(t)\) for all real \(s,t\).
4. For **one** positive \(s\ne1\), there are uniformly bounded matrices \(S_t\) with \(Y_L(t)S_t=Y_L(st)\) on a set accumulating at zero.

In the split case every contraction of positive scale decreases all lengths. Otherwise, for **each** such \(s\) and **each** \(c\), every sufficiently small nonzero \(t\) admits \(x=x(t)\) with
\[
 x^\top G_L(st)x>c^2 x^\top G_L(t)x .
\]
The varying direction matters. Comparing a fixed list of combinations can miss the effect.

[PlaneDimensions](../../HilbertMetric/Kernels/PlaneDimensions.lean) `all_layers`, [SuccessivePlanes](../../HilbertMetric/Kernels/SuccessivePlanes.lean) `split_iff_commuting`, [DilationTest](../../HilbertMetric/Kernels/DilationTest.lean) `stable_iff_split`, [ScaleRecognition](../../HilbertMetric/Kernels/ScaleRecognition.lean) `scale_law_iff`, `two_scales`, [ScaleDistortion](../../HilbertMetric/Kernels/ScaleDistortion.lean) `scale_dichotomy`.

## Finite observations

Any \(N\) distinct scales in \((0,1)\) determine a reciprocal metric of precision \(N\). Each measurement also determines the inverse scale. At \(\pm1\) the value is known. These give more than \(2N\) evaluations.

For a law, at any single \(|t|<1\) the vectors of full length are exactly the constant signals in \(L\). Idempotent interpolation lifts the possible initial values to such signals. This determines \(G(0)\), the orthogonal projector onto their space. Moreover the common unit fixes the row sums, so the squared distances between the rows recover the entire Gram matrix. Consequently **any nonempty set of at least \(N-1\) distinct scales in \((0,1)\) suffices using distances alone**. These are sufficient counts for exact observations. Conditioning and optimality are separate questions.

[MetricSamples](../../HilbertMetric/Kernels/MetricSamples.lean) `samples`, `with_zero`, [LawConstants](../../HilbertMetric/Kernels/LawConstants.lean) `law_constants`, [ConstantSamples](../../HilbertMetric/Kernels/ConstantSamples.lean) `full_length`, `value_at_zero`, [DistanceRecovery](../../HilbertMetric/Kernels/DistanceRecovery.lean) `gram_of_distances`, `distances_determine`.

## What is familiar

The factors \(P+X(I-P)\) are elementary paraunitary factors. The [Grassmannian model of polynomial loops](https://arxiv.org/pdf/0909.5582#page=5) and [Dietzel's lattice order](https://arxiv.org/abs/1806.06971) already connect these objects, projections and submodules. Real Gram factorization of positive polynomial matrices has its own [determinant criterion](https://arxiv.org/abs/2301.13776). The kernel inequality for a multiplier is classical in [reproducing kernel spaces](https://www.math.wustl.edu/wp/mccarthy/wp-content/uploads/2022/07/subhomogeneity_v2.pdf#page=2). Bounded multiplication on the Hilbert tensor product is studied in [reproducing kernel Hilbert algebras](https://arxiv.org/abs/2401.01295). Orders of minors are central to [valued-field entropy](https://arxiv.org/abs/2101.00767) and [tropicalization of lattices](https://arxiv.org/abs/2512.12127).

The specific statement to compare with prior work is the combined real classification, including its inverse on symmetric positive reciprocal polynomials, closure under specified operations, the least majorant under restriction, and reconstruction from the geometry of the same labelled sites. Mathematical validity here rests on the named Lean declarations. Priority is open.
