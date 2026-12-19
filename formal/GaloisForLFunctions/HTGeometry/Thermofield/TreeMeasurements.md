# Reading geometry from the product at zero

[Joint realization](../ConstraintRelativity/JointResponse.md) · [Tree of possible laws](../ConstraintRelativity/JointResponseTree.md) · [Physical setup](JointThermalResponses.md)

Can an observer recover a tree without measuring a single length or decay rate? In a specified experiment the answer is yes, up to one common scale. **The distinction is whether a choice made for one copy must be used on the next.**

Take any finite integer ultrametric \(d(i,j)\le N,\ N\ge2\). Distinct labels at distance zero are allowed. Supply one spectrum for each label \(a\) with energy \(r_{ai}=d(i,a)\). All share a fixed basis. This prescription for the spectra is part of the theorem. The distances can be obtained by [adding two independent sources](../ConstraintRelativity/JointResponseTree.md#measurements-on-the-original-sources). The construction below also gives an algebraic version requiring no distances as input.

## What the observer retains

Use the Gibbs purification and [opposite-copy experiment](JointThermalResponses.md#the-normalized-limit). A basis index on \(n\) copies is a word \(u\) of length \(n\). A single choice \(a\) for the whole word gives
\[
 E_a(u)=\sum_j d(u_j,a),\qquad
 D_n(u,v)=\max\big(\{0\}\cup\{E_a(u)-E_a(v):a\}\big).
\]
Normalize each entry by its leading order as in the thermal experiment. Then discard those orders. One can retain either the channels in which each entry survives, or only **which products of entries survive**. The latter consists of bits
\[
 \mathsf B_n(u,v,w)=
 [\,E_{uv}*_0 E_{vw}\ne0\,]=[\,D_n(u,v)+D_n(v,w)=D_n(u,w)\,],
\]
where \(E_{uv}\) now denotes a matrix unit. The word coordinates remain labelled. No theorem about an unmarked abstract algebra is being used. Normalization is assumed available. This is an exact limit, with no finite-temperature precision assertion.

**Sharp recovery.** For two such tables on the same labels, the following tests agree.

1. All distances are proportional with one positive multiplier.
2. The labelled limits agree at every copy count.
3. The multiplication tables agree at **the single copy count** \(2N-2\).
4. The bits agree through \(2N-2\) for just the triples
   \[
    u=k^{m+p},\qquad v=i^m j^p,\qquad w=j^{m+p}.
   \]

Adding the same letters to both words leaves all winners unchanged. Hence the comparison tests at shorter lengths are already available at the threshold. The first and fourth statements alone give the reconstruction. Items 2 and 3 identify what information the two instruments retain. Three labels suffice for sharpness, even with three underlying sites sharing all pair records, full volume and maximum visibility.

[TreeTomography](TreeTomography.lean) `output_iff`, `recovery` · [TerminalProducts](TerminalProducts.lean) `product_test`, `product_of_output` · [TreeProducts](TreeProducts.lean) `sparse_recovery`, `products_recover`, `sharp_product` · [OnePower](OnePower.lean) `one_power` · [DeletionSpectra](../ConstraintRelativity/DeletionSpectra.lean) `compare_levels`, `Contacts.sharp_levels`

## Why the last word matters

The triangle inequality gives \(D_n(u,j^n)=E_j(u)\). Consequently
\[
 \mathsf B_n(u,v,j^n)=1
 \quad\Longleftrightarrow\quad E_j(u)-E_j(v)=D_n(u,v).
\]
A multiplication tests whether the channel \(j\) was extremal. This works for **all directed distances** with their columns used as spectra.

For the three special words, the scores of rows \(i,j\) are
\[
 (m+p)d(k,i)-p\,d(i,j),\qquad
 (m+p)d(k,j)-m\,d(i,j).
\]
The ultrametric inequality puts the direct score zero and all other scores below or equal to their maximum. With \(m=p=1\) the bit compares \(d(k,i)\) and \(d(k,j)\). When the former is shorter, \(d(i,j)=d(k,j)\) and the bit tests
\[
 (m+p)d(k,i)\le 2p\,d(k,j).
\]
Interchange the two blocks and test the other terminal letter to detect equality. Taking \(m+p=2q\) gives the cuts by \(p/q\) through denominator \(N-1\). For ratios of bounded integers these suffice, including the case of denominator \(N\). A ratio with smaller denominator can be tested against itself. Among the fractions \(a/N\), consecutive values are separated by a cut at \(a/(N-1)\), with ties recorded. Ratios sharing an endpoint then fix all ratios, including for disjoint pairs, by symmetry and the equality of rows at distance zero.

[BallSpectra](BallSpectra.lean) `Ultra.maximum`, `Ultra.ratio` · [ShortComparisons](ShortComparisons.lean) `Cuts.ratio`, `Tests.cuts` · [DistanceRatios](DistanceRatios.lean) `Tests.global_ratio`, `Tests.reconstruct` · [LeadingLabels](LeadingLabels.lean) `finite_labels` · [TerminalProducts](TerminalProducts.lean) `via_terminal`

## The example that forces every copy

Use labels \(0,1,2\). The close pair has distance one. Both distances to \(2\) equal \(L\). Compare \(L=N-1\) with \(L=N\). With \(x,y,z\) the signed differences of the three letter counts between \(u,v\), the four gains are
\[
 0,\quad y+Lz,\quad x+Lz,\quad -Lz,\qquad x+y+z=0.
\]
When \(z<0\) and \(n<2L\), only the last row wins. At \(z=0\) the table is independent of \(L\). When \(z>0\) the larger of the two middle rows wins, including both at equality. Thus every channel agrees before \(2N-2\), even before forgetting the channel names.

At \(2N-2\) copies compare \(0^{2N-2}\) to \(2\,1^{2N-3}\). The far row ties with row 1 for \(L=N-1\) and wins alone for \(L=N\). Testing the terminal word \(1^{2N-2}\) distinguishes them.

[ThreeLeafScores](ThreeLeafScores.lean) `fork_gains` · [SharpTreeThreshold](SharpTreeThreshold.lean) `fork_hidden`, `sharp` · [TreeProducts](TreeProducts.lean) `sharp_product` · [OnePower](OnePower.lean) `sharp_words`

## Changing one rule destroys all positive distance information

Permit a fresh energy column at each copy. The new order is \(\sum_j d(u_j,v_j)\), attained by the word \(v\) of column choices. Now a term survives multiplication precisely when for each position \(j\)
\[
 d(u_j,v_j)=0 \quad\text{or}\quad d(v_j,w_j)=0.
\]
The complete normalized channel limits also depend only on which distances vanish. For distinct points of an ordinary ultrametric, **all** such experiments agree at **every** power. One shared choice forces comparisons of sums, while independent choices allow a separate winner in every position.

[IndependentCopies](IndependentCopies.lean) `independent_present`, `separate_between`, `free_blind`, `free_products` · [TerminalProducts](TerminalProducts.lean) `one_iff`

## The same test without assigning spectra

Start with the actual polynomial laws \(L_i\), allowing linear families. Say that a polynomial control \(p\) takes \(a\) to \(i\) if \(pL_a\subseteq L_i\). These controls form the ideal \(I_{ia}\). For a word \(u\), permit products of the controls that load its letters from a **common** law \(a\), forming \(I_{ua}=\prod_j I_{u_j a}\).

A control taking word \(v\) to \(u\) has to preserve these possibilities for **every** supplier,
\[
 J_{uv}=\{p\in R:p I_{va}\subseteq I_{ua}\ \forall a\}.
\]
Do there exist \(p\in J_{uv}\), \(q\in J_{vw}\) with \(pq\notin XJ_{uw}\)? This yes/no experiment refers only to the laws, the shared control, multiplication and reduction. It does not ask for degrees, orders or spectra.

The answer is exactly the bit \(\mathsf B_n(u,v,w)\). Indeed the control ideals are
\[
 I_{ia}=(X^{d(i,a)}),\qquad I_{ua}=(X^{E_a(u)}),
 \qquad J_{uv}=(X^{D_n(u,v)}).
\]
Thus **the distance ratios can be recovered from the composition of controls alone**. One can formulate the whole experiment before deciding to measure distances. Thermofield operators provide an independent realization of this multiplication.

[ControlProducts](../../HilbertMetric/Kernels/ControlProducts.lean) `carries`, `available`, `principal` · [VisibleComposites](../../HilbertMetric/Kernels/VisibleComposites.lean) `survives`, `product_reading` · [ControlSignature](../../HilbertMetric/Kernels/ControlSignature.lean) `recover`

## What is familiar and what to test for novelty

[Reconstruction of rooted trees from ancestral comparisons](https://epubs.siam.org/doi/10.1137/0210030) concerns the branching order. Here two copies already give the comparison of distances sharing an endpoint. Recovering their **relative lengths** at bounded cost is a further question. Maximizers of linear forms belong to the geometry of [normal fans](https://www.numdam.org/item/10.5802/alco.185.pdf#page=4). The matrix of ideals is closely related to [orders and polytropes](https://arxiv.org/abs/2107.00503). Multiplication supported on shortest paths is already studied as a [distance algebra](https://arxiv.org/abs/2402.14466).

The specific result to compare is the sharp reconstruction from a single ungraded multiplication table in named coordinates after requiring one common supplier, with arbitrary tree size and a three-label obstruction. It is conditional on the class of ultrametrics, the upper bound, the copy rule and the available markings. It does not assert a thermodynamic law or a qubit or gate count.
