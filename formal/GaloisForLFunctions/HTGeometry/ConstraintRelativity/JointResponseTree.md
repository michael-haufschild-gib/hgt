# How much geometry can hide behind the same observations?

[Overview](JointResponse.md) · [What can branch](JointResponseRefinements.md) · [States](JointResponseStates.md) · [Measuring the tree by products](../Thermofield/TreeMeasurements.md)

Fix a common control \(X\) and finitely many labelled sites. A law is an \(R=\mathbb R[X]\)-subalgebra
\[
 X^N B\subseteq L\subseteq B=R^I
\]
for some \(N\). Many statements hold for submodules. Set \(\delta(L)=\dim_\mathbb R B/L\). Write \(L_{-i}\) for its projected image after deleting \(i\). This image retains all correlations between the remaining sites.

**One omitted site forces a tree. Three sites can already carry every finite integral ultrametric on a level.** The tree is on alternative laws. The sites themselves can have the same pair contacts throughout.

## The path to a less restrictive law

Fix the image outside one site \(i\). A coarsening \(H\supseteq L\) with that same image only adds changes at \(i\). If
\[
 c_i(L)=\min\{m:X^m e_i\in L\}=\delta(L)-\delta(L_{-i}),
\]
then the entire interval above \(L\) consists of
\[
 L+X^mR e_i,\qquad 0\le m\le c_i(L).
\]
Each is an algebra if \(L\) is one. The isolated changes allowed by \(H\) form the ideal \((X^{c_i(H)})\). Subtracting a reading of \(L\) with the same outside coordinates leaves just such a change. The unique ancestor with \(c_i=m\) follows. The root for this single projection allows an arbitrary reading at \(i\).

For any two points with that projection, \(L+H\) is the least common coarsening. In particular this **linear sum is already an algebra**. The comparison delay, with target first, satisfies
\[
 \boxed{\quad d(L,H)=\min\{m:X^mH\subseteq L\}
   =\delta(L)-\delta(L+H)=c_i(L)-c_i(L+H).\quad}
\]
Indeed the only new string in the quotient is the isolated change at \(i\). One step in this tree costs one power and one dimension. The sum of the two directed costs counts the edges on the path.

[OneMissingSite](../../HilbertMetric/Kernels/OneMissingSite.lean) `relative`, `level_size` · [ReadingTails](../../HilbertMetric/Kernels/ReadingTails.lean) `ancestor_class` · [DeletionChain](../../HilbertMetric/Kernels/DeletionChain.lean) `coarsening`, `at_level` · [DeletionDistance](../../HilbertMetric/Kernels/DeletionDistance.lean) `distance`, `round_trip`

## All proper images fixed

Now fix the images after **every** deletion, using at least one site. The largest compatible law \(C\) consists of all tuples passing the given tests. If the observations came from \(L\), then \(C\) has exactly those images. The ancestors are the same chain stopped at \(C\). The height measured from that root is
\[
 h(L)=\delta(L)-\delta(C)=d(L,C)=
 \dim\bigcap_{i\in I}P_i(L),\qquad P_i(L)=(L+Re_i)/L.
\]
The common state subspace is precisely \(C/L\). It consists of discrepancies that can be repaired at **any one** designated site. The whole subspace is a single shift string inside each site space.

The common ancestor has height \(h(L+H)\), and \(d(L,H)=h(L)-h(L+H)\). At equal height this is a symmetric distance satisfying
\[
 d(L,U)\le\max\{d(L,H),d(H,U)\}.
\]
The reason is that the two common ancestors above \(H\) are comparable. The same inequality holds with just **one** common deletion and equal total colength, even for linear families. Repeating a label permits distance zero between its copies.

[AllDeletions](../../HilbertMetric/Kernels/AllDeletions.lean) `same_iff`, `in_compatible`, `all_proper` · [DeletionTree](../../HilbertMetric/Kernels/DeletionTree.lean) `sum_algebra`, `every_level` · [HiddenHeight](../../HilbertMetric/Kernels/HiddenHeight.lean) `height_loss`, `common_height`, `maximal_hidden` · [DeletionUltrametric](../../HilbertMetric/Kernels/DeletionUltrametric.lean) `ultrametric`, `shared_ancestor`

## Measurements on the original sources

For real analytic Gram kernels \(G,H\) nonnegative on both sides of zero with determinant nonzero as a germ, let \(\delta(G)=\tfrac12\operatorname{ord}_0\det G\). Assume one common deletion, meaning the two corresponding principal subkernels dominate each other by constants as quadratic forms near zero. By [principal restriction](JointResponseStates.md#direct-measurement-by-volume) this is exactly equality of the projected polynomial families. Equality of numerical volume orders is a weaker condition.

Adding independent sources gives \(G+H\). For any nonnegative integer \(m\),
\[
 \boxed{\quad t^{2m}H(t)\precsim G(t)
      \quad\Longleftrightarrow\quad m\ge\delta(G)-\delta(G+H).\quad}
\]
Thus just two determinant orders measure the cost of every direction at once. At fixed full volume the strong triangle inequality is a constraint on the three **mixed** volumes.

For algebra laws on \(l\ge2\) sites with all proper images fixed, let \(r(L)\) be the [best dimension visible to a single scalar output](JointResponseStates.md) with arbitrary multiplications. Then
\[
 \begin{aligned}
 r(L)-r(L+H)&=(l-1)d(L,H),\\
 (\delta-r)(C)-(\delta-r)(L)&=(l-2)h(L).
 \end{aligned}
\]
For \(l\ge3\) this bounds the height of the entire tree from root data alone. A law saturating the bound admits a scalar output distinguishing all states.

[VolumeDistance](../../HilbertMetric/Kernels/VolumeDistance.lean) `Model.defect_sum`, `Model.volume_delay` · [MeasuredDelay](../../HilbertMetric/Kernels/MeasuredDelay.lean) `observed_delay` · [HeightAndVisibility](../../HilbertMetric/Kernels/HeightAndVisibility.lean) `along_edge`, `scalar_complete` · [ComparisonReadouts](../../HilbertMetric/Kernels/ComparisonReadouts.lean) `measured_rank_drop`, `measured_triangle`

## Every tree on a level occurs on three sites

Prescribe the contacts \(N,N+k,N\) on \(01,12,02\). This specifies the full image on each pair, allowing any pair of polynomials agreeing to that order. The [general gluing classification](JointResponseBranches.md) gives the complete answer in one control. The laws are
\[
 \begin{split}
 L^h_s=\{(x,\ x+X^N u,\ x+X^N u+X^{N+k}v):
                 \ v-su\in(X^h)\},\qquad 0\le h\le N.
 \end{split}
\]
For \(h>0\), \(s\) and \(1+X^ks\) must be units modulo \(X^h\). At \(h=0\) there is one root. At positive height, only the residue \(s\bmod X^h\) matters. The numerical data are
\[
 \begin{aligned}
 h(L^h_s)&=h, &\delta(L^h_s)&=2N+k+h,\\
 r(L^h_s)&=N+k+2h,& (\delta-r)(L^h_s)&=N-h,\\
 (c_0,c_1,c_2)&=(N+h,N+k+h,N+k+h).
 \end{aligned}
\]
Both the height and the slope matter for comparison,
\[
 d(L^h_s,L^b_t)\le m
 \quad\Longleftrightarrow\quad
 h\le m+b\ \text{ and }\ X^h\mid X^m(t-s).
\]
For equal heights, subtract the length of the longest common initial coefficient string from the height. Two laws can have the same pair data, the same full dimension and the same visibility while differing anywhere along this string.

[PolynomialContacts](PolynomialContacts.lean) `forms`, `good_of_units` · [PairColengths](PairColengths.lean) `fixed`, `principal` · [ThreeBranchVisibility](ThreeBranchVisibility.lean) `colength`, `optimum`, `exact_observation` · [ContactTree](ContactTree.lean) `delay`, `tree_height`

Take \(k=0,h=N\ge1\). For any finite integer ultrametric \(d\le N\), assign to label \(i\) the polynomial \(s_i\) whose coefficient at \(j<N\) is a positive integer code for the ball \(\{a:d(i,a)<N-j\}\). Use distinct codes for distinct sets. The two coefficients at \(j\) agree exactly when \(d(i,a)<N-j\) for the two centres \(i,a\). The resulting laws satisfy
\[
 d(L_i,L_a)=d(i,a)=3N-\delta(L_i+L_a).
\]
**Nothing about the chosen distance table enters the proper observations or the individual volume orders.** Every pair has loss \(N\). Every singleton has loss zero. The full loss and best observation rank are both \(3N\). Even the smallest nontrivial case is informative. For \(N=2\), take slopes \(1,1+X,2\). The first two laws have distance one. Each has distance two to the third. The three mixed losses are \(5,4,4\). Replacing the slopes by \(1,1+X,1+2X\) makes them \(5,5,5\).

[UltrametricJets](UltrametricJets.lean) `Balls.realizes` · [UltrametricExperiments](UltrametricExperiments.lean) `observations`, `all_projections`, `exact_distance`, `measured_distance`

## Relation to existing geometry

A tree described by first disagreement and the ultrametric on its ends are familiar in [tree geometry](https://www.math.vanderbilt.edu/~hughescb/tung.pdf#page=21). [Goursat gluing of multibranch singularities](https://arxiv.org/pdf/2604.03930#page=23) already considers prescribed projections to two groups of branches. Here one side of the split can be a single copy of \(R\), so the allowed coarsenings above a law reduce to a chain of ideals. Prescribing **all** deletions puts conditions on which branches actually exist. The particular conclusions to compare are the identification of that tree with the cost of analytic experiments, its simultaneous visibility law and its realization under fixed proper records.
