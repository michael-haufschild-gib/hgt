# Recovering an algebra from one experiment

[Overview](JointResponse.md) · [Detector reconstruction](JointResponseDetector.md)

**A test of one forbidden coefficient can determine the entire algebra which generated the observations, even when the apparatus has lost its labels.** The proof uses all the operators that act on the smallest detector. Their dimensions alone can miss a difference at every resolution.

## One extra product is necessary

Here is the smallest question that led to the result. Can the same collection of first measurements be understood as readings of one thickened point, or as readings of two separate points?

Fix any field \(k\) and any \(s\ge1\). Compare
\[
 E_0=k[z]/(z^{s+1}),\quad u_0=z,\qquad
 E_1=k\times k[z]/(z^s),\quad u_1=(1,z).
\]
Observe the unit and \(u\) in each. In both cases \(1,u,\dots,u^s\) span the entire space. They give the same linear data, including the ranks of the spans of all powers. The next multiplication gives \(u_0^{s+1}=0\) and \(u_1^{s+1}=u_1^s\ne0\). The second algebra contains a nontrivial idempotent. The first has none.

The experiment below has a level \(d\) recording products through degree \(d\). The two minimum detector dimensions agree at **every** level. The number of free parameters for refinements agrees at **every** level. But their sets of operators are conjugate under a change of state coordinates **if and only if** \(d\le s\).

This is [SharpHorizon](SharpHorizon.lean) `Pencil.sharp`, `same_ranks`, `same_volume` and `not_iso`. The identifying linear map through degree \(s\) sends a polynomial of degree at most \(s\) to its value at one and its residue modulo \(z^s\). [PencilPowers](PencilPowers.lean) `indistinguishable` proves why an identification of this finite list of powers suffices.

## The experiment

Let \(U\) be a vector subspace containing \(1\) in a finite-dimensional nonzero unital commutative \(k\)-algebra \(E\). Its power \(U^j\) is the span of all products of \(j\) observations, \(U^0=k1\). Write \(h_j=\dim U^j\). For points, take \(E=k^X\) and let \(U\) contain the constant and coordinate functions. Then \(h_j\) measures independent polynomial evaluations through degree \(j\).

Embed \(E\) into a finite-dimensional commutative algebra \(D\) with a linear functional \(\ell\) such that \(\ell(E)=0\) and \((a,b)\mapsto\ell(ab)\) is nondegenerate. Set \(W=\ker\ell\), \(w=\dim W\), and choose \(p\) with \(\ell(p)=1\). There is always a choice
\[
 D=E\ltimes E^*,\qquad (x,f)(y,g)=(xy,xg+yf),\qquad \ell(x,f)=f(1).
\]
Here \((xg)(a)=g(xa)\). This is the classical [trivial extension by the dual](https://www.math.uni-bonn.de/~schroer/fd-atlas-files/FD_Atlas.pdf#page=132). It has \(w=2\dim E-1\).

In \(B=D[t]/(t^{2d+2})\), take the law \(A\) whose coefficients may vary independently within these spaces.

| Orders | Allowed space |
|---|---|
| \(2j,2j+1\) for \(0\le j<d\) | \(U^j\) |
| \(2d,2d+1\) | \(W\) |

The common control is \(x=t\). Its residue is zero for the character \(\epsilon\) reading the scalar constant term. The marked discrepancies are \(b=t^{2d}p\) and \(\delta=t^{2d+1}p\). First detect \(b\) against the coarser \(Y=A+k\delta\), then \(\delta\) against \(A\).

**Why two rows?** Suppose the last allowed coefficients form \(W\). The cost of detecting \(\delta\) is full precisely when the pairing defined by \(\ell\) is nondegenerate, regardless of the lower rows. Every nonzero ideal hits the last row. A vector in the radical instead supplies a nonzero ideal inside the law. With a nondegenerate pairing, the only multipliers preserving \(W\) are scalars. If every \(t^{2d}w_0\), \(w_0\in W\), lifts with any correction on the last row, then multiplying by a change starting at \(ta\) forces \(aW\subseteq W\). Hence \(a\) is scalar. Independent observations can begin at degree two. The duplication realizes this boundary.

## Costs, parameters and products

Write \(m=\ker\epsilon\). The dimension of the space of free parameters for refinements above \(Y\) is \(\tau_d\). All these alternative laws cost the same. With \(V_d=2\sum_{0\le j<d}h_j\),
\[
 \begin{aligned}
 \mu_Y(b)&= V_d+w, & \mu_A(\delta)&= V_d+2w,\\
 \tau_d&= w+h_1-h_d, & \dim_k(m^2/tm)&=h_d-h_1.
 \end{aligned}
\]
The volume \(V_d\) includes \(h_0=1\). These formulas hold also at \(d=1\), with the product correction zero. The relationship between different \(d\)'s compares experiments constructed from the same \(E,U,D,\ell\). Adjacent \(d\)'s need not be reductions of a single law. The coarser and finer tests at **fixed** \(d\) are actual reductions.

The correction remembers much more than its dimension. Reading the even coefficients gives a linear isomorphism
\[
 m^2/tm\ \simeq\ \bigoplus_{j=2}^{d}U^j/U^{j-1}.
\]
Shifting a residue-zero input supplies the previous power at every even order. Products give all of the next power. For any \(r\ge2\), the image of \(m^r+tm\) consists exactly of the terms of degrees at least \(r\). Thus multiplication in the law identifies the filtration even when the original degree labels have been removed. For \(a\in U^i,b'\in U^j\), multiply their representatives \(t^{2i}a,t^{2j}b'\). At degree \(i+j\le d\) their product drops to a deeper level exactly when \(ab'\in U^{i+j-1}\). Products beyond \(d\) vanish.

This recovers the multiplication of the graded pieces in degrees at least two. Retaining the full algebra recovers the **filtered** products as well.

## Forgetting the parameter

Compare two smallest detectors by asking if a linear isomorphism of state spaces conjugates the **sets** of available multiplication operators. No correspondence between individual labels is supplied. Even the marked readout is forgotten.

1. At full cost the operators give a faithful copy of the law. Conversely an isomorphism of laws induces a conjugacy of all smallest representations by duality. Thus the question is intrinsic to the abstract law.
2. The length \(N\) is the least integer such that every nilpotent raised to that power vanishes. The subspace of changes of order at least \(j\) consists of the \(a\) with \(b^{N-j}a=0\) for every nilpotent \(b\). One can now extract leading coefficient spaces by taking successive quotients **without knowing \(t\)**.
3. An isomorphism acts on the first order by some \(c\in k^\times\). Divide its action on order \(j\) by \(c^j\). This normalizes multiplication by the first order. It makes the maps at different orders agree on all common coefficients.
4. At order \(2d\) one obtains a linear equivalence of the two terminal hyperplanes. It identifies every earlier coefficient space and every product visible in the experiment. Conversely, applying such an equivalence coefficient by coefficient identifies the laws.

In full detail the finite classification requires a unital linear equivalence \(F:D\to D'\) with \(\ell' F=\ell\), carrying \(U^j\) onto \((U')^j\) for \(j<d\) and respecting the products \(U^i U^j\) for \(i,j<d,\ i+j\le d\). The last condition does not test arbitrary products of elements of \(D\).

Now suppose \(U^s=E\) and \((U')^s=E'\), \(1\le s<d\). Multiplying order two by order \(2s\) reads off multiplication by **every generator on the whole algebra** at order \(2s+2\). This determines all products. The argument works also for nonsplit filtered laws whenever the specified leading spaces occur. It is related to the classical use of multiplication matrices in [border basis theory](https://www.uni-passau.de/fileadmin/dokumente/fakultaeten/fim/lehrstuhl/kreuzer/AlgebraicOil/Publications/073_Kreuzer_Robbiano_Deformations_of_Border_Bases.pdf#page=7). Here the input is the operator algebra of a detector, with the parameter and the original generators forgotten.

For the trivial extensions the result is
\[
 \boxed{\ \text{minimum detector operators are conjugate}\quad\Longleftrightarrow\quad
    \exists\ \varphi:E\simeq_k E'\ \text{as algebras with }\varphi(U)=U'.\ }
\]
Only the **subspace** of observations survives. No preferred basis of it is implied. The individual laws above one discarded line are abstractly isomorphic. Their different embedded positions require the marked data of the experiment.

## Which parts belong to the instrument?

The smallest possible coefficient algebra for this construction has dimension \(2\dim E\). In fact \(E\) pairs to zero against itself, so its image lies inside its orthogonal complement. The trivial extension attains the bound. For *any* two nondegenerate coefficient algebras as above, once the powers of the observations span before \(d\), conjugacy of the operator sets is exactly equality of the ambient coefficient dimensions together with an isomorphism of the pairs \((E,U)\). This separates the size of the completion from the algebra actually observed.

For finite points let \(p:I\to X\) be a surjection recording which point each input label observes. Use \(E=k^X\), \(D=k^I\times k^I\) and embed a function as \((f\circ p,f\circ p)\). The functional \(\ell\) sums the differences of the two copies. Mark a unit spike in the first copy on the last row. If \(U\) separates points, its products through degree \(|X|-1\) span all functions. For \(d\ge \max(2,|X|,|X'|)\), the operator sets on minimum detectors remember \(|I|\) and \(U\) up to permutation of the distinct points. They can lose the multiplicity with which each point is observed.

There is a smaller set of measurements that restores this missing information. Retain one operator \(T=\rho(t)\) and the actual input subspaces \(P_i\) supplied by the first copy, one for each label. The [second level](JointResponseFiltration.md) is exactly
\[
 \boxed{\qquad F_2(T,P)=\{f\circ p:f\in U\}\qquad(d\ge2).\qquad}
\]
Here each \(P_i\) is the image under \(q\) of the ideal supported on the first copy at label \(i\). Reading the second level only asks if one linear map can act as \(c_iT^2\) on these subspaces. Two labels agree in all vectors of \(F_2\) precisely when they observe the same point, provided \(U\) separates points.

Over any field, give two points the full function space and four labels. Compare multiplicities \(3+1\) and \(2+2\). For all \(d\ge2\) the complete unlabelled sets of operators on a minimum detector are conjugate. Yet **one shift with the four supplied subspaces** distinguishes the two, even allowing an arbitrary permutation of the four subspaces. The recording of which input produced a state is essential.

## Lean statements

In `HTGeometry.ConstraintRelativity.Detector.Jets` unless indicated otherwise.

| Result | Statements |
|---|---|
| Coefficients and ideals | [JetCoefficients](JetCoefficients.lean) `ideal_last`, `coordinates`, `space_size` |
| Forced delay and full cost | [JetFlag](JetFlag.lean) `stabilizer`, `first_scalar`, `closed`, [JetPairing](JetPairing.lean) `full_pairing`, `cost_forces_scalar` |
| Two minima | [JetMemory](JetMemory.lean) `reaches`, `costs`, `shift_rank` |
| Exact graded pieces | [JetProducts](JetProducts.lean) `shifted`, `term_square`, [JetGrading](JetGrading.lean) `graded_apply`, `correction`, `choices` |
| Products and tails | [JetDepth](JetDepth.lean) `depth_iff`, `end_depth`, `drop_iff`, `term_mul`, `term_cut` |
| Intrinsic orders and normalized maps | [JetOrder](JetOrder.lean) `intrinsic`, `length_eq`, [JetTransport](JetTransport.lean) `Matches.raise`, `first_scale` |
| Reading the original space | [JetReconstruction](JetReconstruction.lean) `reconstruct_rows`, `reflects` |
| Exact classification at finite resolution | [JetLifting](JetLifting.lean) `lift`, [JetClassification](JetClassification.lean) `classification` |
| Forgetting operator labels | [DetectorConjugacy](DetectorConjugacy.lean) `Detector.detector_class`, `Detector.same_iff` |
| Realization for every source | [DoubleAlgebra](DoubleAlgebra.lean) `Double.pairing`, [DetectorRealization](DetectorRealization.lean) `Double.measurement`, `Double.detection` |
| Sharpness of the last product | [PencilPowers](PencilPowers.lean) `Pencil.indistinguishable`, [SharpHorizon](SharpHorizon.lean) `Pencil.sharp` |
| Ambient dimension and arbitrary completions | [CoefficientEmbeddings](CoefficientEmbeddings.lean) `half`, `same_size_model`, `completion` |
| Labelled inputs | [PointObservations](PointObservations.lean) `Points.interpolate`, `repeated`, [PointCalibration](PointCalibration.lean) `marked_iff`, `indistinguishable` |
| Reading actual input subspaces | [DetectorLevels](DetectorLevels.lean) `simultaneous`, `port_level`, `recover_sites`, [PointSiteRecovery](PointSiteRecovery.lean) `Points.read_space`, `marked_sites`, `distinguishes` |
