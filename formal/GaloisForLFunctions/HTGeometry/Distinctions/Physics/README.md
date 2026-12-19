# What recurrence reveals about interactions and circuit cost

The [recurrence problem](../../../../../docs/drafts/pipeline/1-in-progress/cross-disciplinary/universal-laws-and-structures/recurrence-relation-lattice-universal-law.md) asks which structure is recoverable and at what order. The [interaction problem](../../../../../docs/drafts/pipeline/1-in-progress/cross-disciplinary/universal-laws-and-structures/interaction-topology-universal-quantum-recurrence-law.md) asks which collisions disappear after changing the Hamiltonian.

Start with a table recording the yes answers of each item. A population of items gives counts for joint answers. Two populations may agree on every one of the separate counts while disagreeing on a joint count. The size of this first disagreement controls which interactions can be seen.

For the physical application take a finite labelled spectrum \(E\), with normalized populations \(w\) and survival probability
\[
 P_w(t)=\left|\sum_x w_x e^{itE_x}\right|^2.
\]
A completed scalar record at order \(m\) is the symmetric long-time mean of \(P_w^m\). A resolved record keeps the individual equal-energy pairs of length-\(m\) histories. A snapshot measures \(P_w(t)\) at a chosen date. The three retain different information.

## How many copies?

Take a signed difference \(z\) of two populations of equal size. On **any** binary answer table, a minimal differing conjunction of \(d\) readings, with count difference \(a\), requires [at least \(2^{d-1}|a|\) copies on each side](FirstDifference.lean). Splitting on one reading leaves opposite differences of the same size on the remaining readings. On the full cube, [alternating parity](CubeTests.lean) attains equality.

For binary sites write \(x\subseteq V\) for the sites answering yes and \(E(x)=\sum_{s\in K,\ s\subseteq x}c_s\). A term on \(s\) is the joint yes indicator. The empty term shifts all energies.

* **Arbitrary real coefficients.** [Membership in \(K\)](ModelMembership.lean) is decidable at order \(m\) exactly when every missing term can distinguish two histories of that size agreeing on all supplied counts. If \(K\) is closed under subsets, test each [minimal missing face in every background](HereditaryLocality.lean). Thus deciding \(k\)-locality on \(n>k\) sites costs exactly \(2^k\) copies, even with degeneracies.
* **Independent coefficients over \(\mathbb Q\).** Such tables [exist arbitrarily near every coefficient table](InteractionFamilies.lean). For hereditary families the full resolved record at order \(m\) identifies exactly the nonempty faces of sizes \(d\) satisfying \(2^{d-1}\le m\). The lower bound covers every possible probe, extending the [individual contrast calculation](../../LocalMobiusReplicaHeightLaw.lean). For all terms through size \(k<n\), the [first strict excess above the permutation floor](ReplicaThreshold.lean) is at \(2^k\). Before then the resolved data agree with the full model despite [different temporal ranks](TemporalRank.lean).
* **Sparse families.** For a missing nonempty \(s\), let \(r\) be the least size of a nonempty \(u\subseteq s\) with no old face \(t\) between \(u\) and \(s\). The [first order exposing \(s\)](SparseExposure.lean) is between \(r\) and \(2^{r-1}\), inclusive, unaffected by any face outside \(s\). For \(|s|=r\), taking only its immediate subfaces gives the lower endpoint. Taking all proper subfaces gives the upper endpoint. [Both examples](SparseSharpness.lean) work with the same independent coefficients.
* **Changing the model.** In a nested independent comparison [one positive completed scalar](ScalarResponse.lean) falls precisely when some resolved collision is lost. At the first excess of a complete \(k\)-local table, a new hereditary family breaks a collision exactly when one of its faces [separates the occupied rows](BreakingCollisions.lean). This uses the geometry of [minimal distinguishing sets](AnswerClasses.lean). Every such change can be made [arbitrarily small in operator norm](WeakChanges.lean) while fixing the original independent coefficients.

## Scalar measurements

For a balanced integer relation \(z\) one has \(\sum z_x=\sum z_xE_x=0\). The resolved hierarchy recovers [every such relation](../../ResolvedRecurrenceRelationCompletenessLaw.lean).

* Through order \(N\), all positive labelled populations retain [the number of signings producing relations](ScalarInverse.lean) for each \(z\) with \(\sum|z_x|\le2N\). At all orders the ambiguity is exactly **one common coordinatewise sign choice** mapping one relation lattice onto the other. [One population](SinglePreparation.lean) suffices. Its ratios can be integers for bounded orders. The existence arguments concern exact values.
* For any positive \(m\), [one integer-ratio population and its \(m\)-th completed moment](GridScalar.lean) determine the spectrum up to shift and nonzero scale whenever all energies are \(c+r u_x\) for integers \(0\le u_x\le m\). The competitor may be any real table. The order is sharp, since \((0,m,1)\) and \((0,m+1,1)\) agree through all smaller orders for every preparation. Even without a grid this one moment identifies all pair coincidences and [three-label ratios](Scalar/TripleRelations.lean) admitting a relation of that height.
* Across arbitrary real spectra the scalar hierarchy decides a family precisely if it contains the constant and is [closed under unions](ScalarDecision.lean). Then the [first moment](FirstMoment.lean) suffices. A \(k\)-local table can have an indistinguishable competitor requiring \(\min(2k,n)\)-site terms, the sharp upper bound.
* Among independent interaction models, including sparse ones, [one scalar at a fixed order](FixedOrder.lean) or the [uniform subcube populations](SubcubeStates.lean) recover exactly the resolved distinctions at that order. The [worst order](FiniteResolution.lean) for all nonconstant supports is \(2^{n-1}\) on \(n\ge1\) sites. For dependent coefficients there is [no uniform order even on two additive sites](TwoSites.lean). The [first scalar difference](ScalarDepth.lean) occurs at half the smallest variation where the signing counts differ.

### If labels are averaged away

The [permutation-averaged resolved hierarchy](Relabelling.lean) determines the balanced relation lattice up to one common permutation of the labels. A nested strict change remains visible at its original order. But on any \(n\ge2\) sites, start with a one-site energy and exchange just the full configuration and the configuration missing that site. The new table requires an \(n\)-site term. All permutation averages and the uniform survival amplitude at every time stay identical.

## Finite time

[Two dates](Snapshots.lean), \(1,\sqrt2\), determine every balanced relation of an arbitrary spectrum. A half-and-half pair measures \((1+\cos(t(E_i-E_j)))/2\). At either date one reference row and [one adaptively chosen row](Sampling/TwoClocks.lean) determine relative phases up to simultaneous conjugation. If a pair list is fixed in advance, every unordered pair is needed for universal lattice recovery, even with all dates.

At one short date with active gaps \(|t(E_x-E_y)|\le\pi/2\), a [clipped inverse-cosine statistic](Robust.lean) estimates \((tc_s)^2\) with error at most \(\pi^2 4^{|s|}\varepsilon/2\) for pair probability errors at most \(\varepsilon\). Every table admits positive calibration time and precision. Against a flat spectrum, a \(d\)-face contrast of magnitude \(2^d r\) has exact minimax maximal loss \(\sin^2(tr)\) for \(r\ge0,\ |t|r\le\pi/2\) and all sampled gaps at most \(\pi\).

### Adding one term

Suppose a pure \(d\)-site term of strength \(r\) is added while every other coefficient is fixed. Write \(\theta=tr/2\), \(\delta=\operatorname{dist}(\theta,\pi\mathbb Z)\). For \(d>0\) the [exact worst-case response](InteractionPulse.lean) is
\[
 \min_{E:\,c_s=0}\ \max_w |P_w^{E+r1_s}(t)-P_w^E(t)|
   =|\sin\theta|\,\sin\!\left(\frac{\delta}{2^d-1}\right).
\]
This holds with unbounded background energies. A balanced pair is optimal. The attaining background needs only proper subsets of \(s\). The [signed sum of midpoint angles](Sampling/SingleChange.lean) over the other corners is \(\theta\) modulo \(\pi\), forcing one angle at least \(\delta/(2^d-1)\) from a multiple of \(\pi\). Distributing this residual equally attains the bound. A nonzero added term is invisible precisely at its integral periods.

For a fixed list of pair preparations retain only pairs with exactly one endpoint containing \(s\). Assign each corner \(i\subseteq s\) charge \((-1)^{|s|-|i|}\) and every other configuration charge zero. The [exact condition](PairCost.lean) for detection at any nonperiodic date is zero total charge on every set crossed by no retained edge. If the condition fails, one background hides the change on this list at **every** date. The optimal list contains exactly \(2^d-1\) pairs. Measure the full corner against every proper corner. For three sites, \(r=1,\ t=\pi\), one of these seven probability changes has magnitude at least \(\sin(\pi/14)\).

### Exact data and finite precision

On at least two labels, [an incommensurate pair of dates is necessary and sufficient](DateRecovery.lean) for recovery of all balanced integer relations from arbitrary populations. For numerical energy differences up to a common sign, the exact requirement is three dates with pairwise irrational ratios. The schedule \(1,\sqrt2,1+\sqrt2\) suffices, using two adaptive rows per date. The signs of all nonconstant coefficients then agree up to one global reversal. If a schedule lacks such a triple, it lies on at most two rational lines. The [counterexamples](Sampling/GapRecovery.lean) agree on every population.

No fixed finite schedule offers uniform positive precision for unbounded couplings. With \(d\) dates, some integer multiplier \(1\le n\le(Q+1)^d\) applied to any given starting strength makes the [change in every survival probability](LargeAliases.lean) at most \(\pi/(Q+1)\), simultaneously for all backgrounds, faces and populations. The error bound squares on a flat background.

There is a [fixed example](CompletionGap.lean) for every \(k\). On \(k+1\) sites the old completed moment equals the permutation floor exactly below order \(2^k\). An arbitrarily strong full interaction can make every new completed moment attain its floor while changing all finitely sampled survival probabilities by arbitrarily little. Both the old spectrum and one positive population with integer ratios are fixed before the schedule and precision are chosen.

## How long can small circuits follow this orbit?

The [finite circuit record problem](../../../../../docs/drafts/pipeline/3-formalized/sparse-separation-forces-superlinear-complexity-on-finite-records.md) asks for gate lower bounds before a doubly exponential horizon. The following examples use commensurate spectra. They have exact resonances. The replacement for sparse frequency separation is a list of configurations that distinguish every pair of sample dates.

The test compares the full unitary \(U(t)=\exp(-itH)\) in operator norm, allowing one global phase, at error \(1/10\). Each [gate](../../HaferkampExactCircuitComplexity.lean) is an arbitrary \(\mathrm{SU}(4)\) matrix on any ordered pair of the original wires. The Hamiltonians are diagonal sums of indicators that both sites of an edge are occupied. Every edge contributes at most one gate to [exact synthesis up to phase](Packing/CircuitBound.lean).

* **An explicit orbit at many scales.** Rank the \(M=\binom n2\) pairs from zero and weight pair \(j\) by \(2^{-j}\). The operator norm is at most 2. On every interval of length \(\pi 2^q\), \(q\le M\), the [fraction admitting](TwoBodyCircuits.lean) at most \(\lfloor q/(2A)\rfloor\) gates is at most \(2^{-\lfloor q/2\rfloor}\), where \(A=1+162\lceil\log_2(n+1)\rceil\) and \(n\ge2\). A difference of \(k\pi\) between samples, \(0<k<2^M\), [flips the phase](Packing/Dyadic.lean) on the lone pair indexed by the exponent of 2 in \(k\).
* **Quadratic gate cost over a period.** For every \(n\ge128\), [a bounded periodic model exists](TwoBodyCircuits.lean) with norm at most one. On every interval of one displayed period, the fraction admitting at most \(\lfloor n^2/262144\rfloor\) gates is at most \(2^{-\lfloor n^2/256\rfloor}\). At most \(n^2\) gates suffice at every date. Take \(d=\lfloor\sqrt{n/32}\rfloor,\ N=16d^2,\ M=N^2\). The period is \(2\pi M p\), where \(d^{M/2}<p\le2d^{M/2}\) is a [prime found in the construction](Packing/Parameters.lean). The coefficients are chosen by finite counting on a complete bipartite graph with \(N\) sites on each side. The period grows as \(\exp(\Theta(n^2\log n))\).

For the quadratic bound, sample one clock step \(2\pi M\) apart. At every nonzero shift modulo \(p\), [one row and a subset of columns](Packing/StarReadings.lean) have a total phase in the middle half of a turn. If no subset reaches this arc, positive and negative representatives [each sum to less than a quarter turn](Packing/SmallRows.lean) in magnitude. This forces too many tiny residues. A [counting argument](Packing/TableCount.lean) rules out all such shifts simultaneously for some table.

The [calibrated graph](ComparableCircuits.lean) adds one edge within the left set and uses \(D=2(M+1)\). All couplings lie in \([1/D,2/D)\). The same quadratic lower bound and exceptional fraction hold over the **first projective period** \(2\pi Dp\). The [resolved order-two tests](PairSupport.lean) identify exactly its active pairs. Multiplication by \(Dp\) yields integer energies in \([0,Dp]\), so [one scalar of order \(Dp\)](ClockScalar.lean) determines every circuit approximation test at every tolerance, gate count and date up to a common dilation and possible reversal of time. All these claims concern labelled registers.

In these examples the empty configuration keeps phase one. After removing the common phase, a [quarter-net](../../Quantum/CircuitWindows/SharpOccupation/CircuitNet.lean) point capturing two dates would force every corresponding phase to have chord at most \(7/5<\sqrt2\). The separating configuration forbids this. Translating each intersection back by an integer multiple of the stride gives [disjoint sets within a single stride](Packing/Translation.lean). The resulting volume bound holds at every real origin. It controls the exceptional fraction, and individual dates may be easy.

## Physical scope

The snapshot and scalar inversion theorems concern finite labelled spectra. Pair populations require control in the labelled energy basis. The interaction statements use diagonal Hamiltonians on binary configurations. They do not infer unknown tensor factors from a spectrum. The corpus treats [generic noncommuting local generators](../../HypergraphProjectiveSpectralFactorization.lean) separately.

The circuit bounds concern specially chosen periodic, commuting Hamiltonians. They establish finite-record gate costs in this class. Linear growth, an exponential plateau in gate count and typical noncommuting dynamics remain outside the result. The Brown–Susskind second law of complexity, thermalization and entropy production remain unresolved here. External priority has not been assessed.
