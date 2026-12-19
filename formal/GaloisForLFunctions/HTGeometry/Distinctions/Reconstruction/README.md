# Recovering observers and predicting compatible couplings

The [positive overlap programme](../../../../../docs/drafts/pipeline/1-in-progress/universal-law-field/failure-kernel-transversal-mechanics/positive-overlap-defect-calculus-program.md) asks which restricted profiles identify an observer (§3C) and how to detect incompatible maximal couplings (§3A, §6.4). Both questions have exact answers on finite sources.

## Which source profiles recover an observer?

Let \(f\) assign an answer to each point. For profiles \(u,v\) the [original measurement](../../ConstitutivePositiveOverlapDefect.lean) on an answer class \(S\) is

\[
D_S(u,v)=\min\{u(S),v(S)\}-\sum_{x\in S}\min\{u(x),v(x)\}.
\]

Given the allowed profiles, form one table \(D_S\) for each candidate region. **Every observer is recoverable exactly when each region containing two or more points has a table different from every other region.** The [decoder](FibreSignatures.lean) keeps the nonsingleton regions whose tables occur. All remaining points are singletons. Output names, repetitions and zero tables can be discarded. If the criterion fails, two observers collapsing just one region each agree even with [labelled outputs](ObservedData.lean).

For a graph on \(n\ge3\) points, offer only the unit indicators of its edges. Compare every pair of profiles. The total is the sum of defects over answers.

| Data kept | Exact condition | Fewest edge profiles |
| --- | --- | --- |
| [Tables or exact totals](TriangleCriterion.lean) | Every point belongs to a triangle | \(n\) if \(3\mid n\), otherwise \(n+1\) |
| [One positivity bit per total](Positivity.lean) | Every two points have a common neighbour | \(\lceil3(n-1)/2\rceil\) |

For example, two disjoint triangles suffice for six points with exact totals. Testing two incident edges reads agreement of their free endpoints. Hence we know which edges collapse. Adding back the known source overlap gives the observed multiset intersection size. Double it when either edge collapses. The result is the sum of the four endpoint agreement bits. [Invert the three edge sums](EdgeProfiles.lean) on each triangle to recover even the agreements between the two triangles. With bits alone the minimum is eight profiles.

Independent errors strictly smaller than half a unit preserve uniqueness. At half a unit the constant half record fits both the identity and any single-pair collapse. [The minima](OptimalSizes.lean) count available profiles with all pair queries allowed. The graph criteria also hold on two points, where neither design succeeds. A source of size at most one has only one partition.

Counting [individual yes/no queries](BitQueries.lean) gives a second sharp minimum. Every identifying list fixed in advance must contain an incident comparison for each unordered pair of free endpoints. One per pair suffices on every graph passing the bit criterion. This takes exactly \(\binom n2\) comparisons, for example 15 from the 28 available on an eight-edge design.

## Which observers admit a shared optimal coupling?

For two probability distributions, each observer wants a coupling that maximizes the chance of equal answers. The [nested-chain construction](../../ConstitutiveHierarchicalMaximalCouplingChain.lean) extends to an arbitrary family as follows.

- **All marginals.** A joint optimum exists for every pair of equal-mass profiles iff no two answer classes cut the source into four occupied cells. A [crossing](Crossing.lean) forces conflicting choices on two opposite source points and the other two target points. Otherwise choose the side of every cut missing one fixed point. The resulting regions are nested or disjoint. [Testing all regions above each size threshold](Consensus.lean) gives a single nested chain containing every required cut.
- **Fixed marginals.** A block gaining mass forbids departures. A block losing mass forbids arrivals. A tie forbids both. These implications define a preorder. [A joint optimum exists](FixedProfiles.lean) iff totals agree and every upward-closed set has at least as much target mass as source mass. The proof applies [weighted Hall](../../../RHTower/RouteEWeightedHallProjectionDuality.lean) on the positive supports.
- **How many observers must be checked?** At fixed marginals [every finite simplicial complex](Nerves.lean) occurs as the family of feasible subcollections, even for binary observers. A failure can require arbitrarily many observers while every proper subfamily succeeds.

The measured totals on a graph covered by triangles determine both coupling decisions. The [bridge](ObservedData.lean) identifies total defect with the gain in maximal agreement over direct pointwise agreement. The proofs allow unused output labels. They impose no prior number of occupied classes. No claim of external priority is made.

## Does defect commute with completion?

[§3B of the programme](../../../../../docs/drafts/pipeline/1-in-progress/universal-law-field/failure-kernel-transversal-mechanics/positive-overlap-defect-calculus-program.md) asks whether tightness suffices. It fails even on a compact interval. [Clip](Clipping.lean) each \(x\in[0,1]\) to \(\min(x,1/(n+1))\). Every positive point eventually agrees with one. Zero never does. Any continuous Hausdorff output respecting all stages must nevertheless be constant. The two endpoint point masses have zero defect at every stage, a uniformly tight family, and unit defect at the ordinary terminal answer.

The [exact criterion](Towers.lean) applies to directed coarsenings and arbitrary nonnegative summable atomic inputs. Let \(E\) identify two inputs when some stage identifies them. It is already an equivalence relation. A terminal observer must respect \(E\), as every pointwise Hausdorff limit does.

1. Compare all stage defects on terminal labels by [summing over finer labels](Atomic.lean). For fixed inputs the projected measures are automatically uniformly tight.
2. The [variation limit](MovingFibres.lean) is the defect at \(X/E\), projected to terminal labels. This also holds for varying inputs converging coordinatewise and [tight on finite source sets](Tightness.lean), equivalently converging in ℓ¹.
3. For one limiting pair \(u,v\), continuity holds exactly when each terminal fibre contains only one weak sign of \(u(C)-v(C)\) among its \(E\)-classes \(C\). For **every pair**, continuity holds exactly when all terminal identifications occur at a stage. Testing point masses suffices.
4. For compact Hausdorff sources and the [canonical continuous Hausdorff quotient](../../ConstitutiveClosedAdmissionHull.lean), this is equivalent to \(E\) being closed in \(X^2\). The [bridge](Hausdorff.lean) also identifies the atomic measurement with the original finite defect.

### What changes with diffuse mass?

For an arbitrary probability measure \(\mu\) and a point mass \(\delta_a\), the [measure-lattice defect](MarkedMeasure.lean) is concentrated at the observed mark. Its mass is the measure of the rest of that fibre. Continuity holds exactly when some increasing sequence of stages covers almost all of the newly acquired terminal fibre.

[One continuous polynomial tower](Diffuse.lean) on \([0,1]\) tests whether \(\mu\) is concentrated on countably many points. For finite \(S\), observe \((p_S(x),x p_S(x))\) with \(p_S\) the product of \(x-a\) over \(a\in S\cup\{0\}\). Each input eventually reads zero. Even the union of the equality relations is closed. Against \(\delta_0\), the stage defects tend to total point mass away from zero. Lebesgue measure gives zero at every stage and one at the limit.

### What does the limit measure count?

Take fixed finite laws \(\mu,\nu\) on a nonempty standard Borel source, measurable observers with increasing equality relations and a measurable common coarsening \(g\). The stage answers need only have measurable equality. Fix any finite reference law \(\rho\) dominating both inputs, for instance their sum. A yes/no question \(B\) **survives** if each stage can read it almost surely under \(\rho\). The decoding rule and the exceptional null set may vary with the stage.

[Maximum matching equals minimum testing error](BorelDuality.lean)
\[
 \max_{\gamma}\,|\gamma|
 =\sup_i |(f_i)_*\mu\wedge(f_i)_*\nu|
 =\min_{B\text{ survives}} \mu(B)+\nu(B^c).
\]
The maximum ranges over subcouplings supported almost surely on pairs identified along some increasing sequence of stages. Both extrema are attained. For a countable chain, [one full coupling](BorelChain.lean) maximizes every stage agreement when the input masses agree.

For any maximum \(\gamma\), the [projected defects](BorelVariation.lean) converge in total variation to \(g_*\gamma_1-g_*(\mu\wedge\nu)\). The [missing terminal measure](BorelBoundary.lean) is exactly the observed overlap of the two unmatched remainders. Each stage separates them. A [single surviving question](BorelUnary.lean) does so.

Thus the terminal formula holds for **all finite inputs dominated by a fixed reference** iff every surviving question can be read at the terminal observer. With a countably cofinal tower and measurable terminal equality, the condition for **all finite input pairs** again reduces to testing point masses. [Proof and scope](../../../../../docs/drafts/pipeline/3-formalized/distinction-reconstruction-borel.md).

## When do two laws admit one decoder?

For prior \(t\in[0,1]\), measure the gain in overlap \(G_f(t)=|\Omega_f((1-t)\mu,t\nu)|\). The original laws may overlap. On a nonempty standard Borel source the following tests agree for finite laws and a measurable observer.

- [One Markov kernel](BorelRecovery.lean) maps each observed law back to its own input.
- \(G_f(t)=0\) at every rational prior. Sampling conditionally under \(\mu+\nu\) then gives an explicit decoder.
- For a standard Borel answer space, [one always-finite equality](BorelChirality.lean) holds,
  \[
    D(f_*\mu\,\|\,f_*(\mu+\nu))=D(\mu\,\|\,\mu+\nu).
  \]
  For \(D(\mu\|\nu)\) itself, an infinite observed cost is the only additional case of equality.

[Prior sets](BorelDense.lean) certify recovery uniformly over input laws iff they meet each open subinterval. A missing interval \((a,b)\) is detected by a [single three-point experiment](ThreePoint.lean). Its binary observer merges two atoms of posterior levels \(a,b\) and the gain is positive precisely inside the interval. Between any two priors the change in gain is bounded by their distance times the pooled mass.

### Known finite input laws

Write \(m_x=\mu_x+\nu_x\), \(p_x=\mu_x/m_x\) for positive-mass points. If there are \(k\) distinct levels, exactly [\(\max(k-1,0)\) prior probes](BorelFixed.lean) are needed to certify recovery uniformly over partitions. A design works iff it hits every open gap between consecutive levels. [One merged pair](PriorFibres.lean) on opposite sides of a probe gives positive gain.

For \(k\ge2\), let
\[
  r=\min_{p_x<p_y}\frac{p_y-p_x}{1/m_x+1/m_y}.
\]
At each nonmaximum level \(p\) query \(\max_{p_x=p}(p+r/m_x)\). [These probes](PriorMargin.lean) force gain at least \(r\) on every observer lacking a decoder. Independent additive errors smaller than \(r/2\) preserve distinguishability from zero gain. At the endpoint the [minimizing pair](PriorPair.lean) can mimic zero gain even with every prior tested. For [\((0,1/2,1/2)\) versus \((1/2,0,1/2)\)](PriorCalibration.lean), priors \(1/3,2/3\) attain the sharp boundary \(1/12\).

### Reversal under completion

The same surviving yes/no questions that decide continuity determine whether every pair recoverable at all stages remains recoverable at the terminal observer. In a countably cofinal tower realizing each terminal equality, an involution exchanging the terminal laws while hiding nonzero [source chirality](../../ConstitutiveObserverFibreChirality.lean) forces positive gain at some stage and rational prior.

The [polynomial tower example](BorelExample.lean) shows the obstruction on a general directed net. Take \(P\) half Lebesgue probability and half point mass at zero, and \(Q\) one quarter Lebesgue probability and three quarters the same point mass. Every stage preserves both laws by a common decoder. At the constant terminal answer identity exchanges them. The two source relative entropies are finite and their difference is \(\log(256/243)/4>0\).

[Proof of the prior criterion](../../../../../docs/drafts/pipeline/3-formalized/distinction-reconstruction-recovery.md) · [Minimum counts](../../../../../docs/drafts/pipeline/3-formalized/distinction-reconstruction-fixed-priors.md) · [Sharp noise bound](../../../../../docs/drafts/pipeline/3-formalized/distinction-reconstruction-margin.md). The encoder here is deterministic. Recovery concerns the two laws. The [randomized encoder question](../../../../../docs/drafts/pipeline/1-in-progress/distinction-reconstruction-channel.md) remains open in this treatment.
