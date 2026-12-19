# Recovering a law from the state subspaces

[Overview](JointResponse.md) · [The reversible device](JointResponseMemory.md) · [The dual space of questions](JointResponseConfiguration.md) · [Changing sources](JointResponseTransitions.md)

There is a useful symmetry between two questions. Which polynomials can be read together? Which polynomials in a **single operator** can be applied together on a list of its invariant subspaces? For a law these questions have exactly the same answer. The subspaces can be recovered from the state of a reversible device.

## Where each site enters

Write \(R=\mathbb R[X], B=R^I,\ X^N B\subseteq L\subseteq B\). Assume \(I\) finite and \(L\) an \(R\)-submodule. The [state](JointResponseMemory.md) is \(Q=B/L\). We have the nilpotent advance \(T[v]=[Xv]\) and constant input \(E\). For \(i\in I\) let \(e_i\) be the isolated input at \(i\). Define
\[
 v_i=Ee_i,\qquad P_i=\mathbb R[T]v_i\subseteq Q.
\]
A state \(x\) lies in \(P_i\) when one can load it using just site \(i\). All these subspaces together span \(Q\). An arbitrary history \(b\in B\) produces
\[
 [b]=\sum_i b_i(T)v_i.
\]
The kernel of this sum on histories is precisely \(L\). A marked state therefore remembers the entire linear family, with no multiplication required.

Suppose we are given only \(Q,T,(P_i)\) and the labels, with no choice of \(v_i\). Look for one operator \(F\) on \(Q\) satisfying
\[
 F|_{P_i}=b_i(T)|_{P_i}\quad\text{for every }i.
\]
Such an operator must send \([x]\) to \([bx]\). Hence it exists exactly for those \(b\) with \(bL\subseteq L\), and is then unique. **The resulting set of tuples is precisely \(L\) if and only if \(L\) contains the unit and is closed under multiplication.** The unit puts every multiplier in \(L\). Closure puts every element of \(L\) among the multipliers.

This is also a recognition test for the algebra condition on the metric. An isomorphism intertwining the advance and preserving the labelled subspaces transports the test, so no calibration of individual generators is needed in the algebra case. Forgetting the subspaces as well can lose even the signed coefficient in the [moving triangle](JointResponseMemory.md#an-experiment-in-six-dimensions).

[SiteInputs](../../HilbertMetric/Kernels/SiteInputs.lean) `act_history`, `in_plane`, `marked_sum` · [SimultaneousPolynomials](../../HilbertMetric/Kernels/SimultaneousPolynomials.lean) `simultaneous_iff`, `can_act`, `metric_action`

## The same comparisons

For \(L_i,L_j\) on the same sites, an arbitrary linear operation \(P\) on polynomial signals commuting with the shift carries \(L_j\) into \(L_i\) if and only if some linear \(F:Q_j\to Q_i\) satisfies
\[
 FT_j=T_iF,\qquad FE_j a=[P(a)]_i\quad(a\in\mathbb R^I).
\]
The two equations force \(F[x]_j=[P(x)]_i\) for every history. For \(P=X^m\) they ask only for the input after \(m\) advances. They are solvable precisely when **any** of these tests succeeds.
\[
 \begin{aligned}
 & d_{ij}\le m,\\
 & Y_i S = X^m Y_j \text{ for a polynomial matrix } S,\\
 & t^{2m}G_j(t)\preceq G_i(t)\qquad (|t|\le1).
 \end{aligned}
\]
At the minimum write the map as \(F_{ij}\). Two of these maps compose according to
\[
 F_{ij} F_{jk}=T_i^{\,d_{ij}+d_{jk}-d_{ik}} F_{ik}.
\]
The exponent agrees with that of the [polynomial transitions](JointResponseTransitions.md) and [thermal multiplication](../Thermofield/JointThermalResponses.md). The state representation can kill a nonzero shift. Do not infer that any product of state maps records its exponent faithfully.

[InputAction](../../HilbertMetric/Kernels/InputAction.lean) `OnInputs.histories`, `action_criterion` · [DelayedIntertwiner](../../HilbertMetric/Kernels/DelayedIntertwiner.lean) `delay_test`, `route_comp`, `delay_metric`, `delay_frame`

## Two complementary configurations

A direct measurement of allowed responses at finite precision uses the [dual of the law](JointResponseConfiguration.md), with each site supplying its questions. This configuration uses the **quotient by the law**, with each site supplying its possible discrepancies. These spaces need not have the same dimension.

In the second description a restriction to \(S\subseteq I\) sends \([x]\) to \([x|_S]\). Its kernel is \(\sum_{i\notin S}P_i\). In particular a discrepancy invisible upon **every** one-site deletion lies in \(\bigcap_i P_i\). This directly locates the discrepancies \(C/L\) of the [fibre description](JointResponseFibres.md#three-spaces-at-one-resolution) in the state geometry.

Write \(\delta=\dim Q\), and let \(\delta_{-i}\) be the dimension after forgetting site \(i\). Then
\[
 c_i=\dim P_i=\delta-\delta_{-i}=\min\{j:X^j e_i\in L\}.
\]
These integers determine the conductor, the largest ambient ideal contained in an algebra law,
\[
 \mathfrak c=\{b:bB\subseteq L\}=\prod_i X^{c_i}R .
\]
An operator performing the simultaneous action of \(b\in L\) is zero precisely for \(b\in\mathfrak c\). The effective multiplication operators thus have dimension \(\dim L/\mathfrak c\).

This dimension has a second interpretation. Sending each \(b_i\) to \(b_i(T)v_i\) gives a surjection \(B\to\bigoplus_i P_i\). Its kernel is \(\mathfrak c\). The image of \(L\) is exactly the kernel of summation \(\bigoplus_i P_i\to Q\). In particular
\[
 \boxed{\quad\dim L/\mathfrak c=\dim\ker\!\left(\bigoplus_i P_i\to Q\right)
                                =\sum_i c_i-\delta.\quad}
\]
Every possible discrepancy comes from a collection of inputs. The relations among their separate effects are what is left of the algebra acting on the discrepancies.

[ForgettingInputs](../../HilbertMetric/Kernels/ForgettingInputs.lean) `forget_kernel`, `drop_site` · [StateRelations](../../HilbertMetric/Kernels/StateRelations.lean) `separate_onto`, `relations`, `state_balance` · [EffectiveActions](../../HilbertMetric/Kernels/EffectiveActions.lean) `local_powers`, `ineffective`, `operation_size`

## How much of the state can one scalar output see?

Allow every multiplication \(F_b[x]=[bx]\) with \(b\in L\), yet keep one scalar measurement \(z\) on \(Q\) fixed. The different measurements \(z\circ F_b\) form a subspace of \(Q^*\). Count its dimension. This asks how many independent features of an unknown state can be distinguished by varying just the allowed operation.

The **largest possible count** has an exact answer,
\[
 \boxed{\quad \max_z\dim\{z\circ F_b:b\in L\}
     =\sum_i c_i-\delta=(|I|-1)\delta-\sum_i\delta_{-i}.\quad}
\]
In particular it never exceeds \(\delta\).

To see attainment, for each \(c_i>0\) take the last nonzero vector \(T^{c_i-1}v_i\). Choose \(z\) nonzero on all these vectors, possible over the reals by avoiding finitely many hyperplanes. On each string the first nonzero coefficient of a polynomial can be isolated at its end by enough shifts. If \(z\circ F_b=0\), all inputs on each string therefore give \(b_i\equiv0\bmod X^{c_i}\). This is exactly the conductor. So \(F_b\mapsto z\circ F_b\) is injective on the effective algebra. The formula follows by its dimension.

There is a genuine duality when \(\sum_i c_i=2\delta\). Exactly in this case one scalar output distinguishes **all** the states by multiplication. For an output meeting the last vectors, the map from effective actions to the dual state is then bijective.

[LastVector](../../HilbertMetric/Kernels/LastVector.lean) `detect_string`, `choose_sensor` · [SensorRank](../../HilbertMetric/Kernels/SensorRank.lean) `probe_injective`, `best_sensor`, `conductor_bound` · [SensorDuality](../../HilbertMetric/Kernels/SensorDuality.lean) `out_iff`, `all_states`, `full_duality`

### Direct measurement by volume

Start with a [real analytic Gram matrix](JointResponseAnalytic.md), nonnegative on both sides of zero, with determinant nonzero as a germ. Suppose its bounded polynomial signals form a unital algebra. For every set \(S\), the bounded signals of the principal submatrix \(G_S\) are precisely the projections of the bounded signals of \(G\). In one direction, restrict an admissible channel. In the other, the restricted columns of a normalized frame generate exactly the projected family and dominate the restricted kernel up to a constant.

Consequently \(\delta_S=\tfrac12\operatorname{ord}_0\det G_S\). **Only the full determinant order and the orders of the one-site deletions are needed to predict the optimum**, without observing a state or a multiplication. The same calculation applies within any subset of the sites. In particular the test for full duality uses these numbers alone.

[PrincipalExperiments](../../HilbertMetric/Kernels/PrincipalExperiments.lean) `Dominated.retain`, `regular_part` · [AnalyticSubfamilies](../../HilbertMetric/Kernels/AnalyticSubfamilies.lean) `Model.part`, `Model.defect_part` · [SensorFromVolumes](../../HilbertMetric/Kernels/SensorFromVolumes.lean) `Model.maximum_visibility`, `Model.one_sensor`

### At a fixed partial record

For \(m\ge3\) sites, fixing all one-site deletion volumes fixes \(D=\sum_i\delta_{-i}\). Write \(r\) for the optimal number of independent scalar readings. Then
\[
 D=(m-2)\delta+(\delta-r).
\]
Each unit increase of missing dimension at the same partial volumes **increases** optimal visibility by \(m-1\) and **decreases** the dimension left unseen by \(m-2\). If full duality occurs, no algebra law with these deletion volumes can have larger missing dimension. This holds even when only the numerical volumes agree.

[DeletionBalance](../../HilbertMetric/Kernels/DeletionBalance.lean) `deletion_eq`, `change_of_rank` · [OneSensorLimit](../../HilbertMetric/Kernels/OneSensorLimit.lean) `observation_balance`, `optimal_iff`, `largest_loss`

## What is familiar

The conductor inequality and its equality case have a close classical counterpart. For reduced curve singularities over the fields in the cited work, the [conductor criterion](https://www.cambridge.org/core/journals/canadian-mathematical-bulletin/article/how-to-determine-a-curve-singularity/81536AAF5B09120179B3C68C04CDF373) identifies equality \(c=2\delta\) with the Gorenstein condition. The [normalization calculation](https://www.cambridge.org/core/services/aop-cambridge-core/content/view/65CD261998F6F4C3A71626FA564D16B5/S2050509424000768a.pdf/hyperelliptic-gorenstein-curves-and-logarithmic-differentials.pdf#page=19) illustrates this for multiple branches. Here the ring is an explicit polynomial subalgebra with one common parameter. The formal conclusion concerns the rank of observations and an actual duality of finite spaces. It makes no claim about identifying a general scheme as Gorenstein.

Placing the kernel of a sum next to a configuration of subspaces is also familiar in [reflection functors for quivers](https://www.math.tau.ac.il/~bernstei/Publication_list/publication_texts/BGG-CoxeterF-Usp.pdf#page=4). What matters here is which multiplications realize that kernel, and which measurements of a source predict its dimension.
