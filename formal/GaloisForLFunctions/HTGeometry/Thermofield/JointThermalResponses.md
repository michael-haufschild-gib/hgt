# Which features of a thermal measurement survive cooling?

[Overview](../ConstraintRelativity/JointResponse.md) · [General simultaneous constraints](../ConstraintRelativity/JointResponseFibres.md#several-simultaneous-constraints)

**One operator is measured in several thermal states.** Sharing the operator forces an algebra with a distance on its indices. The geometry changes if the same state must be used on many copies. Even knowing all leading limits on all copies can miss how a common measurement behaves on particular input spaces.

This chapter concerns finite matrices, spectra diagonal in a fixed common basis, and exact linear tests. No dynamical assumption about thermalization, growth of quantum circuits or a spacetime dual enters the calculation.

## The normalized limit

The earlier [opposite-copy calculation](OperatorMirrors.lean) `left_eq_right_iff` shows that, on a finite Gibbs purification, the operator on the second copy representing a given operation on the first is unique. It is a weighted transpose. For a family of nonnegative integer energies \(r_{ai}\) let \(\beta=-2\log t\), \(0<t\le1\). Read the original operator \(A\) and the **transposes** of all these representatives. This convention keeps the order of products. The channels at entry \(ij\) give
\[
 A_{ij},\qquad t^{r_{aj}-r_{ai}} A_{ij}\quad(a\text{ a spectrum}).
\]
Thus define
\[
 d_{ij}=\max\big(\{0\}\cup\{r_{ai}-r_{aj}:a\}\big),\quad
 X_{ij}=t^{-d_{ij}}A_{ij}.
\]
The maximum magnitude at this entry across the channels is exactly \(|X_{ij}|\). The nonnegative integer array \(d\) has zero diagonal and satisfies the triangle inequality. Distinct indices may have distance zero. Conversely every such array occurs, by taking its columns as spectra.

The condition that **all** channels have limits is precisely convergence of \(X\). Write \(r_{0i}=0\) for the direct channel, using a fresh label \(0\). Channel \(a\) sees the limiting \(X_{ij}\) when
\[
 w_{aij}=d_{ij}+r_{aj}-r_{ai}=0,
\]
and sees zero otherwise. There is at least one such witness for every entry. Consequently, a list of limiting matrices comes from one family exactly when its entries vanish where invisible and agree wherever simultaneously visible. It determines the limiting \(X\) uniquely. Many original families can have that limit.

In normalized coordinates the product at parameter \(t\) is
\[
 (X*_tY)_{ik}=\sum_j t^{d_{ij}+d_{jk}-d_{ik}} X_{ij}Y_{jk}.
\]
At zero the surviving terms are exactly the paths \(i\to j\to k\) with no excess distance. Equivalently, **one channel sees both steps**. This is the [distance algebra product](https://arxiv.org/abs/2402.14466) with a particular physical presentation. The filtration by vanishing orders is related to [orders defined by exponent matrices](https://link.springer.com/article/10.1007/s13366-021-00600-4).

There is a rigidity result here. Inside this limit algebra every linear multiplicatively closed subspace projecting fully onto each individual channel is the entire algebra. Among arbitrary linear multiplicatively closed spaces of tuples, **the images on pairs of channels determine this algebra uniquely**. The proof lifts diagonal matrix units and uses multiplication to isolate entries. This gives a contrast to the [three polynomial sites](../ConstraintRelativity/JointResponseSites.md) where pairwise information leaves genuine parameters.

For a single entry varying analytically as \(t^m\) with \(m<d_{ij}\), the smallest real linear quotient detecting the failure of boundedness and carrying multiplication by \(t\) has dimension \(m+1\). The maximum magnitude is \(t^{-(d_{ij}-m)}\). Thus detector dimension plus pole order is always \(d_{ij}+1\) for these monomials.

See [MirrorLimit](MirrorLimit.lean) `Directed.columns`, `Presents.bound`, `limit_iff`, `fibre`, `compatible_iff`, `between` and `chart_mul`, [MirrorRigidity](MirrorRigidity.lean) `joint_of_each`, `by_pairs`, and [MirrorPrecision](MirrorPrecision.lean) `entry_memory`, `peak` and `precision`.

## A metric test for the physical presentation

Keep a coordinate for each matrix entry. On this real vector space define
\[
 G_d(t)=\operatorname{diag}_{ij} t^{2d_{ij}}.
\]
Write \(m\) for the ordinary matrix product viewed as a linear map on the Hilbert tensor product. In matrix units it sends \(E_{ij}\otimes E_{kl}\) to \([j=k]E_{il}\). Put \(n\) equal to the number of basis states. Its transpose copies each coefficient \(n\) times, so \(mm^\top=n I\).

For a nonnegative integer array \(d\) the following are equivalent.

1. Some collection of integer spectra in one common basis presents \(d\).
2. \(d\) vanishes on the diagonal and satisfies the directed triangle inequality.
3. \(G_d\) fixes the vector representing the identity, and for every \(|t|\le1\),
   \[
      m(G_d(t)\otimes G_d(t))m^\top\preceq n\,G_d(t).
   \]

The coefficient \(n\) here is the squared norm of the map on the Hilbert tensor product. It is already forced at \(t=1\) for a nonempty basis. The statement concerns a real metric on the entry labels. The mirror identity above also holds for complex observables.

This is an instance of the [same comparison for all fixed operations](../ConstraintRelativity/JointResponseFrames.md#operations). The support of the structure coefficients of the product determines which sums of orders matter. The surviving terms of the limit product are precisely those at equality. See [WeightedMetric](../../HilbertMetric/Kernels/WeightedMetric.lean) `weighted_bilinear` and [ThermalMetric](../../HilbertMetric/Kernels/ThermalMetric.lean) `Thermal.on_pair`, `size_product`, `directed` and `spectra`.

## The same product between whole laws

There is a second source for the exact product \(*_t\). Give each index \(i\) an entire family of joint readings \(L_i\). Use the least shift carrying \(L_j\) into \(L_i\) for \(d_{ij}\). Write \(S_{ij}(t)\) for the corresponding [normalized change of frames](../ConstraintRelativity/JointResponseTransitions.md). Then
\[
 X\longmapsto [X_{ij} S_{ij}(t)]_{ij}
\]
is a faithful unital representation for all \(t\), including zero, whenever the underlying sites are nonempty and the families contain the common unit. Conversely every distance table in this section occurs this way, even among commutative algebras whose images on every \(k\) sites agree for any fixed \(k\). See [HiddenDistances](../../HilbertMetric/Kernels/HiddenDistances.lean) `Contact.hidden_product`.

The absolute apparatuses matter if the retained data include the matrices carrying out these comparisons. A [reconstruction theorem](../ConstraintRelativity/JointResponseDiagrams.md) characterizes which matrices occur and what must be added to recover the individual laws.

## One spectrum across many copies

For basis words \(u,v\) of length \(n\), the new order is
\[
 d^{(n)}(u,v)=\max_a\sum_{\nu=1}^n(r_{a,u_\nu}-r_{a,v_\nu}),
\]
including the zero row. The position of the maximum is essential. The spectrum is chosen once for the whole word. In general independently maximizing each term increases the result.

Fix a reference level \(o\). The collection of all orders at all finite powers determines exactly
\[
 \operatorname{conv}\{(r_{ai}-r_{ao})_i:a\text{ including }0\}.
\]
The orders give the support function on differences of word counts. Every strict separation of two such bodies is witnessed by a finite pair of words. Labelled limits also tell which rows attain each supporting face.

There is **no universal copy cutoff even with three levels and two spectra**. For each \(k\ge0\) use the two spectra
\[
  4(0,4,4k+3),\qquad 2(0,4,4k+3)+(0,0,\delta)
\]
and compare \(\delta=0\) with \(3\). All orders and all labelled normalized limits agree through \(k\) copies. Compare a word with one high and \(k\) ground entries to a word of \(k+1\) middle entries. Its order changes from zero to one.

There is also an inverse result with a physical restriction. For one spectrum \(e\), the Hermitian limits of the direct operator which admit a convergent opposite channel are exactly the Hermitian matrices supported on equal-energy blocks. At \(n\) copies their trace pairings with repeated Hermitian states are precisely as informative as the corpus's charge observations. Take trace-one Hermitian \(A,B\). If the absolute occupied energy gaps for \(A\), divided by their common content, are bounded by \(Q\), then at
\[
 N=\max(2,2Q-1)
\]
all such trace measurements agree exactly when \(B\) is a single circle rotation of \(A\) by the charge \(e\). This imports the older [recovery theorem for a shared charge reference](../Quantum/RecoveringAStateUpToItsChargeReference.lean). This statement concerns finding the state at fixed spectrum. The delayed example varies the spectra.

See [CollectiveSpectra](CollectiveSpectra.lean) `collective_eq_iff`, `visible_face`, [TensorDelay](TensorDelay.lean) `delay` and [ThermalProbes](ThermalProbes.lean) `probe_iff`, `thermal_observation` and `thermal_fibre`.

## All copies can still lose a simultaneous constraint

Take a ground level with energy zero. On the \(m\) excited levels, include as backgrounds every row of \(0\)'s and \(L\)'s. Add labelled rows of energies \(r_{si}=L-p_{si}\), with \(0<p_{si}<L\). The entries \(p_{si}\) may be chosen arbitrarily in this range.

Every such choice gives the same vanishing orders, the same normalized product, and the same labelled limit map at **every tensor power**. A strictly interior row can maximize a linear functional on the box only when it is constant on the box. This explains why even its labelled visibility fails to register its position.

Now use Hermitian observations supported on the ground-to-excited entries and their transposes, with real analytic column \(b_i(t)\). The full family is bounded precisely when \(b_i\) vanishes to order at least \(L\) for every \(i\). Boundedness for row \(s\) alone requires order at least \(L-p_{si}\).

Test \(b_i=t^{L-1}\) at all excited entries. The peak magnitude at every such entry across all spectra is \(1/t\). A detector is one real linear quotient of the analytic columns. It kills the fully bounded inputs, retains \(b\) and carries multiplication by \(t\). Let \(n_0\) bound its total dimension and \(n_s\) the dimension of the image of the inputs bounded for row \(s\). Then
\[
 \boxed{\quad\text{one detector meets all these bounds}\quad\Longleftrightarrow\quad
       n_0\ge L\quad\text{and}\quad\exists i\ \forall s,\ p_{si}\le n_s .\quad}
\]
A separate detector for each row could instead choose a different \(i\) each time. The quantifier order is measurable. Mark just one column position \(i\) by using \(t^L\) everywhere else. Now \(i\) is forced. Varying the bounds recovers the **entire** table \(p\).

For example use \(L=5\), two excited levels and two labelled rows. Compare
\[
 p=\begin{pmatrix}1&4\\3&1\end{pmatrix},
 \qquad q=\begin{pmatrix}1&4\\1&3\end{pmatrix}.
\]
Include the four corner backgrounds in each system. Removing either row constraint gives the same answers for all remaining bounds. The joint bounds \((5,1,1)\) work only for \(q\). The actual energy rows are \(5-p_{si}\) and \(5-q_{si}\). Full measurements at nonzero temperature would distinguish the rows. What agrees here is the complete leading data at zero and the peak of the specified signal.

[ColumnProfiles](ColumnProfiles.lean) `detect` and `monomials` derive the criterion for general vanishing orders. [CornerLimits](CornerLimits.lean) `Box.all_copies` and [ThermalProfiles](ThermalProfiles.lean) `Column.bounded_iff`, `Box.full`, `promised`, `criteria`, `target_iff`, `recovery` and `separation` connect it to the same Gibbs family. [HiddenBudgets](HiddenBudgets.lean) `Box.three_levels` gives the displayed comparison.

## Exactly how much can omissions hide?

With \(d\ge1\) labelled rows there are two different thresholds for the number of excited levels.

| Information retained when one row is removed | Least number allowing different joint answers |
|---|---|
| Feasibility at every remaining choice of bounds | \(d\) |
| The multiset of all remaining column vectors, including multiplicities | \(2^{d-1}\) |

For the first lower bound, a failing family that passes every single deletion needs a different witness for each deletion. The table with entries two on the diagonal and one elsewhere attains it against the all-ones table. For the second, every failure pattern must appear on one of the two sides. Equality forces exactly one occurrence per pattern across both tables, with two values per row. Splitting binary columns into even and odd parity gives equality. The exponential count is related to the minimum volume bound for [combinatorial trades](https://arxiv.org/abs/1810.02296).

**Which backgrounds must be calibrated?** Suppose \(d\ge3\). For every single deletion, all remaining labelled energy rows are matched by a common permutation of the excited levels. The permutation may depend on the deletion.

* With no extra rows, equal orders and labelled limits through \(mL^2+1\) copies force **one permutation for all rows**, if the entries of the first table are bounded by \(L\).
* The conclusion holds even with one extra row included in the limits but omitted from every multiset comparison, given equality at all powers.
* **Two** such backgrounds suffice to break the conclusion at every arity. Take the \(2^{d-1}\) binary columns, with the last bit determined by parity. The two fixed backgrounds take value three on complementary parity classes and zero elsewhere. The moving energy row lies one third or two thirds of the way along the segment joining them. The other rows are fixed. Proper multisets and all labelled leading data agree. One detector meets total bound three and every row bound one on just one side.

In the last construction the background rows determine the entire bounded input space, so the same detector criterion applies without adding any other corners. Keeping the two rows in the deletion comparisons would change the experiment.

See [ProperBudgets](../ConstraintRelativity/ProperBudgets.lean) `linear_bound`, `linear_sharp`, `Marginals.size`, `rigidity` and `two_values`, [LabelledData](LabelledData.lean) `Same`, [SpectralAlignment](SpectralAlignment.lean) `calibrated`, `one_background`, [HiddenBudgets](HiddenBudgets.lean) `Segment.sharp`, `full`, `incompatible`, `Box.sharp_size`, `linear_size` and `linear_attained`.

The measured dimension is the rank of a linear quotient on a specified family of inputs. Converting it into a number of physical qubits, gates, samples or a time of recurrence would require another argument.
