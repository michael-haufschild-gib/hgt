# The geometry of joint realization

**What has to stay the same while several observations are made?**

A relation holds for instruments 1 and 2. Another holds for 2 and 3. One may even know the full space of possible records for *every* proper collection of instruments. It can still be impossible to tell which readings come from a single source, what one can do to them together or whether a symmetry will survive the next measurement.

My candidate for the object is **the space of joint laws over a given record of partial observations, with the actual maps between those laws**. A point of the space is a whole system of attainable responses. Its position depends on which controls, labels and continuations are shared. Its geometry can be measured by the cost of replacing one source with another while preserving all the readings.

## A number stored in three subspaces

Three instruments report polynomials through degree three. Fix one scalar \(r\). Accept precisely the triples
\[
 \boxed{\quad (x,\ x+d,\ x+(2+rX)d),\qquad X^2\mid d,\qquad \bmod X^4.\quad}
\]
Every pair accepts **all** readings agreeing through degree one. The abstract algebra is the same for every \(r\). For \(r=1\) and \(2\) even the leading spaces at each order and all the tests using just a single power of the shared shift agree.

Where is \(r\)? Place the questions the instruments can ask inside the six-dimensional dual of their joint law. This gives three subspaces \(P_0,P_1,P_2\) and a shift \(T\). Ask for **one** linear map restricting to
\[
 0,\qquad T^2,\qquad 2T^2+cT^3
\]
on the respective subspaces. It exists precisely when \(c=r\). Even if the labels are lost, one recovers \(r\) up to sign. This is an invariant of the way the three spaces sit together with the shift.

There is a geometric measurement of the same number over the reals. Draw the three rows of the canonical polynomial frame at an unknown separation \(0<t<1\). Varying \(r\) changes the triangle's shape while preserving its area. Let \(a,b,c\) now be the three squared side lengths in order \(01,12,02\). Then
\[
 t^{12}=\frac{4ab-(a+b-c)^2}{12},
 \qquad r=\frac{2(b-a)}{t(c-2t^6)}.
\]
Rebuilding each pair from its own record gives squared distance \(2t^4\) every time. Measuring two rows **in the common triangle** gives different information. This distinction between restriction and reconstruction runs through the corpus.

[The algebraic experiment](JointResponseSites.md) · [The geometric measurement](JointResponseTriangles.md)

## Why treat the space of laws as the object?

The hidden freedom need not be a few unknown numbers. It can contain an entire geometry of other systems.

Fix \(k\ge1\) and \(n\ge1\). Give \(k+n\) instruments the same record on **every** selection of at most \(k\) instruments. At precision \(2N\), all tuples agreeing modulo \(X^N\) are permitted on these selections. Inside this one record there is an interval of unital algebra laws corresponding to **every linear family on \(n\) instruments at precision \(N\)**. It preserves inclusion, relative dimensions, directed distances and changes of frame on a fixed subspace. The construction fits a polynomial to \(k\) anchor readings and puts the entire hidden law in the residuals.

In particular, every finite integer table of directed distances with zero diagonal and triangle inequalities occurs between laws sharing such a record, at sufficient precision. The converse for matrix comparisons is stronger. Given consistent changes of frame one reconstructs a unique collection of linear families spanning the whole space. Every other realization differs by one common left factor. A test on the all-ones vector decides whether algebras on those exact sites could have produced the changes. With \(k\) extra sites, every such primitive system of changes can be carried by the hidden subspace while the \(k\)-site record stays fixed.

[The interval and the sharp site count](JointResponseInterval.md) · [Inverse problem for entire diagrams](JointResponseDiagrams.md)

## A working definition

Choose a source, legal questions and the identifications that must hold between experiments. For finite sites with answer spaces \(D_i\), write \(B=\prod_i D_i\). Put the attainable joint answers in \(A\subseteq B\). With operations on answers, require closure under the specified operations. The projection \(A\to D_i\) remembers which reading is being taken.

For a collection of tests \(p_\alpha\) and observed images \(R_\alpha\), form
\[
 \mathcal F(R)=\{A\subseteq B:\ p_\alpha(A)=R_\alpha\ \text{for every }\alpha,
                         \ A\text{ respects the operations}\}.
\]
Keep the permitted maps and the specified markings. Vary the tests by forgetting sites, changing precision, adjoining a control or taking copies. A map of experiments can induce a map of these spaces. A lift is a joint law above a given law. Symmetries act on the lifts. The definition of the tests decides which choices may be made again and which must continue to work.

Three levels should be kept distinct.

* One answer is a tuple in \(B\).
* One law \(A\) says which tuples are jointly possible.
* The space \(\mathcal F(R)\) says which laws a given observation can still mean. It carries comparisons between the alternatives and maps to other resolutions.

This is a proposed organizing question. The next results give it mathematical content in specified settings.

## What one law forces

### 1. A geometry of alternatives

Suppose at least three sites carry commutative algebras. The images on all proper subsets are known and realizable. Form their compatibility algebra \(C\) of tuples passing every proper test. Let \(L_i\) consist of changes in \(C\) supported only at site \(i\), and \(J=\sum_i L_i\).

**All the possible joint laws can be constructed before choosing any of them.** Compute
\[
 W=\Omega^1_{C/R}/J\Omega^1_{C/R},\qquad V_i=d(L_i)\subseteq W .
\]
Choose a \(C/J\)-submodule \(K\subseteq W\) with \(K+V_i=W\) for every \(i\). The law is \(A=d^{-1}(K)\). Every law occurs exactly once. A reading \(b\) that passed every proper check is possible exactly when \(db\in K\).

So one can study alternatives as incidence geometry. Ordinary derivatives in the original source coordinates can miss these distinctions. The differential is taken in the algebra defined by compatibility itself. There is also a version with several bilinear operations using tests indexed by histories.

[Classification of the fibre](JointResponseFibres.md) · [Minimal realizations by subspaces](JointResponseConfiguration.md) · [Filtrations from one operator](JointResponseFiltration.md)

**The same calculation also governs arithmetic gluing.** Over a commutative ring, fix three pair images by prescribing contacts \((a),(ac),(a)\). Write the record as \((x,x+au,x+au+acv)\). Every possible joint law adds exactly one condition \(v-ru\in I\) for an ideal \(I\) and a residue \(r\) satisfying explicit tests. In the triangle \(a=X^2,c=1,I=(X^2)\) and the residue is \(1+r_{\rm triangle}X\).

For the Frobenius graphs \(1,p,p^2\) of the arithmetic square, \(a=c=p\). There are exactly \(p\) integer orders with the same pairs. The transfer \(V_p(1)=(0,p,p)\) picks out the actual ghost image. A different experiment picks out precisely the same order. Every candidate is generated by one coordinate modulo \(p^2\), and only the actual image needs more than one modulo \(p^3\).

[One classification for the arithmetic graphs and the triangle](JointResponseBranches.md)

### 2. A geometry of costs

Suppose instead that experiments supply a real analytic Gram matrix \(K(t)\), positive semidefinite on both sides of zero with determinant nonzero as a germ. Give a polynomial list \(b(t)\) to one source. The least squared cost away from collision is \(b^\top K^{-1}b\). The lists of bounded cost form a polynomial family \(L\). Up to uniform comparison in all directions near zero, this determines \(K\) exactly.

In fact there is a **canonical representative** \(G_L=Y_LY_L^\top\) satisfying \(G_L(t)G_L(1/t)=I\). Each step building \(Y_L\) leaves an allowable plane fixed and multiplies its orthogonal complement by the control \(t\). Successive planes can turn. Their dimensions alone cannot see this movement.

Two tests on the original data decide whether \(L\) contains the unit and admits pointwise multiplication,
\[
 \mathbf1\mathbf1^\top\precsim K,\qquad K\circ K\precsim K.
\]
Here \(\circ\) is entrywise product and \(\precsim\) is comparison of quadratic forms by one constant near zero. Multiplication of readings means tensoring questions at the same site.

Adding one independent signal with prescribed readings \(b\) gives a way to measure a missing direction. With \(v(K)=\operatorname{ord}_0\det K\),
\[
 \frac{v(K)-v(K+bb^\top)}2
   =\dim_{\mathbb R}\big((L+\mathbb R[X]b)/L\big)
   =\min\{m:X^m b\in L\}.
\]
This is also the smallest \(m\) making the squared cost of \(t^m b\) bounded. One volume change measures an algebraic dimension and a physical scaling exponent in this model.

[Extracting the law from analytic kernels](JointResponseAnalytic.md) · [Classification by reciprocal metrics](JointResponseFrames.md)

### 3. Composition between experiments

Keep the same labelled sites and control. What does it cost to pass from a source with readings \(L_j\) to one with readings \(L_i\)? Use the smallest common shift and the polynomial matrix at that shift,
\[
 d_{ij}=\min\{m\ge0:X^mL_j\subseteq L_i\},\qquad
 Y_i S_{ij}=X^{d_{ij}}Y_j .
\]
Exactly the same \(d_{ij}\) is measured by the least power with \(t^{2d_{ij}}K_j\precsim K_i\). Composition obeys
\[
 \boxed{\qquad S_{ij}S_{jk}
   =X^{d_{ij}+d_{jk}-d_{ik}}S_{ik}.\qquad}
\]
For unital laws on nonempty sites the direct map is nonzero at zero. The composed map survives at zero precisely if the path is shortest.

The **same exponent** governs multiplication of operators seen through a family of cold Gibbs purifications with integer spectra in one basis. There is a faithful block matrix realization of the whole weighted product at every scale, including zero. The sources need not be identified to make this comparison. The common structure is the multiplication rule.

[Relative geometry](JointResponseTransitions.md) · [Thermal measurements and many copies](../Thermofield/JointThermalResponses.md)

### 4. Recognition by dynamics

One experiment gives two complementary spaces. The law \(L\) consists of the readings the source can supply. The quotient \(Q=B/L\) consists of the discrepancies between requested and available readings. With its canonical inner product, \(Q\) is the state space of a **reversible** linear device. Its update sends
\[
 (x,a)\longmapsto (Tx+Ea,Cx+Da),\qquad T[v]=[Xv],\quad Ea=[a].
\]
Feed back the next state multiplied by \(t\). The measured output is \(Y_L(t)^\top a\), the very frame used to define the geometry.

We can now forget the original polynomials. The directed distance \(d_{ij}\) is the **least** \(m\) for which a linear map \(F:Q_j\to Q_i\) satisfies
\[
 FT_j=T_iF,\qquad FE_j=T_i^mE_i .
\]
Whenever possible, this map is unique. The shortest such maps compose with exactly the same excess as the changes of frame, now as an extra power of \(T_i\).

Return to the moving triangle. Every tilt gives the same six-dimensional unforced advance up to linear conjugacy. Once the inputs stay labelled, the equality
\[
 T^2 E(0,1,2)+u T^3 E(0,0,1)=0
\]
holds precisely at \(u=r\). The same \(u\) selects the signal preserving volume order in the channel experiment. And the following tests all give the same answer in this family.

* Can one polynomial coordinate generate the whole law?
* Does the normalized metric satisfy \(G(st)=G(s)G(t)\)?
* Do three distinct interior settings force exactly five state coordinates?
* Are there two inequivalent smallest conservative devices fitting four such settings?

All four answers are yes at zero tilt. At nonzero tilt the three measurements force six state coordinates and four force a unique smallest device. Here a measurement records the full normalized frame. A competitor can be any conservative linear device with those input and output labels. If the source is already known to be one of the triangles, the single length experiment at the start suffices.

[Sharp recognition and all minimal devices](JointResponseMemory.md) · [Delayed maps](JointResponseStates.md#the-same-comparisons) · [The four tests](TriangleCorrespondence.lean)

### 5. How much a single scalar can detect

For an algebra law even the actual input vectors are dispensable. Keep \(T\) and just the labelled subspaces \(P_i\) of states that can be loaded from each site. A tuple \(b\) is possible exactly when one operator can act as \(b_i(T)\) on all those subspaces at once. The same tuples describe relations among inputs and allowable simultaneous actions. Different tuples may induce the same operator.

Suppose a single output \(z\) measures the state. We can vary the action \(F_b[x]=[bx]\) before each reading. What is the largest number of independent features of an unknown state we can read this way? It is determined by **volume measurements alone**. For the original analytic kernel set \(\delta_S=\tfrac12\operatorname{ord}_0\det K_S\) on each subset. Write \(\delta\) for the full value and \(\delta_{-i}\) for the value omitting site \(i\). For \(m\ge2\) sites,
\[
 \boxed{\qquad \max_z\dim\{z\circ F_b:b\in L\}
            =(m-1)\delta-\sum_i\delta_{-i}.\qquad}
\]
At fixed deletion volumes, each additional state dimension **reduces** the number that must stay invisible by \(m-2\). One scalar can distinguish every state precisely when the right side is \(\delta\). This is a version of the classical conductor equality with a direct experimental meaning.

[State subspaces, volume and optimal visibility](JointResponseStates.md)

### 6. The space that branches

There is a rigid change when even one observation leaves out just one site. Keeping all remaining readings fixed forces the coarsenings of each law into one chain. With every proper observation fixed, the compatible algebra \(C\) is the root. Two laws have a unique nearest common ancestor \(L+H\). In this case
\[
 d(L,H)=\delta(L)-\delta(L+H),\qquad
 \delta(L)-\delta(C)=\dim\bigcap_i P_i .
\]
One dimension of common state per step. This predicts **a distance between two different sources from how much the determinant order drops when they are combined**.

At one height the distance is an ultrametric. Conversely, three sites with fixed pair images carry every finite integral ultrametric. A test for the existence and continuation of all branches uses a square of an ideal in \(C\). In particular it can be run before choosing the joint law.

Here composition itself contains quantitative information. Take a finite set of alternatives on a level, with integer distances bounded by \(N\ge2\). Require all letters of a word to come from one alternative. Which changes between words survive composition at zero? The answer for words of length \(2N-2\) determines every distance ratio. This length is sharp already for three alternatives. Let the letters choose suppliers separately and even all lengths together lose the positive distances.

[Tree and converse](JointResponseTree.md) · [Existence and continuation](JointResponseRefinements.md) · [Exact threshold in the thermal and polynomial experiments](../Thermofield/TreeMeasurements.md)

## Two independent checks

**A physical cost.** Put six sites in a Gaussian feature space with kernel \(\exp(x\cdot y)\). Bend one site by \(t^2\lambda\). Take \(\lambda=(1,7)\) or \((5,5)\). The two bends have equal length, identical proper jet images and identical leading spaces. For one fixed target, the inverse Gram energy \(E\) tends to \(2\) in the second system. In the first, \(t^2 E\to36/481\). The same equation in the joint jets decides whether the pole is present. One scalar tests it on inputs known to pass all proper checks. On arbitrary inputs a detector that continues to respect multiplication requires eight scalar coordinates.

**An obstruction to symmetry.** Three instruments over \(\mathbf F_3\) admit two symmetric laws with the same proper records. Each law has nine lifts to the next precision in the specified class. Allow independent recalibration and all eighteen lifts are equivalent. Require the permutation symmetry to persist and the counts are **three versus zero**. Even the minimum detector dimensions agree. A list of isomorphism classes would have discarded the obstruction.

[Measured cost, jets, a cusp and group actions](JointResponseExamples.md) · [The symmetry calculation](JointResponseContact.md)

## Where memory enters

To test one forbidden response, retain a quotient on which every allowed continuation can still act. The least dimension is a continuation rank. It changes when more operations have to act **on the same quotient**. In a chronological observation algebra one coordinate suffices for multiplication and one for the flows, separately. Preserving both a multiplication and one retraction in a common device can require arbitrarily many coordinates.

The direction can also be reversed. For a square-zero ambiguity, under the full minimum condition, one smallest detector recovers the alternative laws themselves. Their parameters are vectors in the detector satisfying an explicit linear condition. In another family, the operators on a smallest detector determine the algebra of the underlying experiment, including products invisible to all the dimension counts. This gives a concrete relation between the space of alternatives and the cost of testing one of them.

[Reading the laws from a detector](JointResponseDetector.md) · [Recovering an algebra without labels](JointResponseInterpolation.md)

## What I would call the field

**Geometry of joint realization** is a working description. Its distinctive question is how the space of possible laws changes when one insists on the same witness across more experiments. The proposed method is to study the whole fibre, construct comparisons between its points and measure their effect by interventions. A useful result should predict a feature of one experiment from the structure of another.

Several ingredients already belong to established mathematics. The [corpus atlas](JointResponseAtlas.md) separates direct identifications from analogies and records which older proposals encounter counterexamples. The formal results establish a coherent finite theory and some bridges outside it. They do not establish historical priority, a universal theory of laws or a new dynamical law in physics.
