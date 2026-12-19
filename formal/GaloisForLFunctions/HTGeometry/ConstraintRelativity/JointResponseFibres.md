# Classifying all laws with the same partial observations

[Overview](JointResponse.md) · [Reading laws from one detector](JointResponseDetector.md) · [Examples](JointResponseExamples.md)

**A point is a whole law.** The record of a point consists of the possible answers on each proper selection of instruments. Its fibre is the set of all laws giving that record. In this chapter at least one instrument is omitted at a time. Selecting two instruments out of twenty gives less information.

## Three spaces at one resolution

Fix unital commutative algebras over a ring \(R\), one at each labelled site. Think of functions of a control parameter, possibly truncated to a finite jet. Write \(B\) for their product. Suppose the recorded images on all proper sets come from at least one subalgebra. Form
\[
 A\ \subseteq\ C\ \subseteq\ B,\qquad
 C=\{b\in B:\ b_{-i}\text{ belongs to the recorded image for every }i\}.
\]

| Space | What it permits |
|---|---|
| \(B\) | An independent answer at every site |
| \(C\) | A common answer on each proper test, with witnesses allowed to differ between tests |
| \(A\) | One common source on all sites |
| \(C/A\) | Discrepancies invisible even to every proper test |
| \(B/C\) | Failures already visible on a proper test |

These are additive quotients. A subalgebra containing the unit is rarely an ideal. The two quotients have different operational meanings. Testing inputs already promised to lie in \(C\) can demand far less memory than testing unrestricted inputs from \(B\).

## Families of scalar experiments determine the full geometry

Work over any field. The space \(C\) of compatible data has fixed elements, linear operations \(T\) and bilinear products \(m\). A joint law \(A\) is a linear subspace containing those elements and closed under those operations. Products may be noncommutative and nonassociative. Let \(L_i\subseteq C\) be the changes invisible to restriction \(i\). They are invariant under the linear operations and multiplication on both sides by arbitrary elements. Having the prescribed image on restriction \(i\) means \(A+L_i=C\).

A test is a family \(h_w\in C^*\) indexed by words in the operations, including left and right multiplication by specified elements. The first letter acts first. Define the space \(E\) of all tests by the following linear equations for every word \(w\).
\[
 \begin{split}
 h_w(\text{required element})&=0,\\
 h_{Tw}(x)&=h_w(Tx),\\
 h_w(m(x,y))&=h_{L^m_xw}(y)+h_{R^m_yw}(x),\\
 h_{L^m_zw}=h_{R^m_zw}&=0 \qquad(z\in L_i).
 \end{split}
\]
Here \(L_x^m(y)=m(x,y)\) and \(R_y^m(x)=m(x,y)\). The alphabet and equations are fixed **before** choosing a joint law. A continuation \(u\) takes \(h_w\) to \(h_{wu}\).

**Classification.** With at least three restrictions and \(m(L_i,L_j)=0\) for distinct sites and every product, the possible laws correspond in reverse order to subspaces \(H\subseteq E\) satisfying

1. \(H\) is invariant under every continuation.
2. Each map \(H\to L_i^*,\ h\mapsto h_\emptyset|_{L_i}\) is injective.
3. The initial values form a double-annihilator closed subspace of \(C^*\). This is automatic for finite-dimensional \(H\).

The inverse maps are
\[
 H_A=\{h\in E:h_w(A)=0\ \forall w\},\qquad
 A_H=\bigcap_{h\in H}\ker h_\emptyset .
\]
Each omitted site by itself can supply every discrepancy. Correspondingly, each carries a faithful copy of the same experiment space. Initial evaluation identifies \(H_A\) with \((C/A)^*\). It is the requirement of one common action on all these copies that makes this a geometric constraint.

**What forces the derivative?** A change on one site can be corrected into the law at either of two other sites. Multiply two such corrections using different sites. All cross terms vanish. The product of the original changes must therefore belong to the law. The error of a product is now exactly first order in the discrepancy. Even for overlapping restrictions, whenever \(A+L_i=C\) for at least one \(i\), reconstruction returns the *least* law containing \(A\) and every \(m(L_j,L_k)\). See `least`, `exact_iff`, `Separate.squares` and `classification` in [JointLaw](JointLaw.lean).

**One space, two operations.** Adjoining arbitrary new data leaves the largest invariant subspace of \(H_A\) whose initial values vanish on the data. For \(b\in C\), the minimum number of scalar coordinates of a linear detector is
\[
 \boxed{\quad
 \mu_A(b)=\min\{\dim F:F\subseteq H_A\ \text{invariant},
                   \ \exists h\in F,\ h_\emptyset(b)\ne0\}.
 \quad}
\]
Only finite-dimensional \(F\) are counted. An empty minimum is infinite. The detector kills \(A\), retains \(b\), and supports all linear operations and both multiplications by elements of \(A\). This is an exact quotient of the data, with no positivity, noise or gate-locality requirement. See `adjoin`, `testsDual`, `memory` and `observe_word` in [JointLaw](JointLaw.lean) and [JointMemory](JointMemory.lean).

The distinction between the two kinds of multipliers matters. \(E\) uses arbitrary elements of \(C\) in its formal letters. An actual detector has access to multipliers in \(A\). The correction argument proves that the two descriptions give the same minimum.

## Commutative products give a cotangent space

Let \(L_i\subset C\) be the ideal of changes supported only at site \(i\), \(J=\sum_i L_i\), and write
\[
 W=\Omega^1_{C/R}/J\Omega^1_{C/R},\qquad
 d:C\to W,\qquad V_i=d(L_i).
\]
The universal derivative is taken **inside the compatibility algebra**. A change that is high order in the original coordinates can have a nonzero first derivative there. Each \(V_i\) is a submodule over \(C/J\). Its position relative to the other submodules is part of the data.

**With at least three sites, the complete fibre over all the recorded images is**
\[
 \boxed{\quad
 \{K\le_{C/J}W : K+V_i=W\ \text{for every }i\}
 \ \longleftrightarrow\
 \{\text{joint algebras with those images}\},\qquad
 A_K=\{x\in C: dx\in K\}.
 \quad}
\]
Inclusions correspond in both directions. The inverse takes the submodule generated by \(dA\) in \(W\). Each \(V_i\) must by itself supply the entire missing quotient. Requiring a particular response \(b\in C\) puts the single incidence condition \(db\in K\) on the parameter space. If \(b\notin C\), some partial experiment already excludes it.

The precise result works for any family of at least three pairwise annihilating ideals in a commutative algebra, with no reducedness, smoothness or finite-dimensionality assumption. The Lean presentation uses submodules of \(\Omega^1_{C/R}\) containing \(J\Omega^1_{C/R}\). [RestrictionCotangent](RestrictionCotangent.lean) defines the order isomorphism `classification`, the isomorphism \(C/A_K\simeq W/K\) in `discrepancyEquiv`, and the action of multiplication. [ProperProjections](ProperProjections.lean) constructs \(C\) and proves `properClassification` and `marked_iff` for products, including different algebras at different sites.

**Why three?** Two independent corrections outside one site force products of changes at that site into every candidate algebra. Changes on distinct sites multiply to zero. In general, for overlapping ideals with sum \(J\) and \(A+J=C\), differential reconstruction returns **exactly \(A+J^2\)**. For two sites it can send the diagonal to the full product. This gives both a sharp failure and a test of when linearization works. [RestrictionBoundary](RestrictionBoundary.lean) proves `closure_eq`, `exact_iff_square` and `two_sites`.

### Adding information and testing errors

Fix proper images and a point \(K\) of this space.

* **Add information.** For any set \(S\subseteq C\), the algebra generated by \(A_K\) and \(S\) corresponds exactly to \(K+\langle dS\rangle_C\). A seemingly nonlinear generation question becomes one submodule membership test.
* **Detect a discrepancy.** Over a field \(k\), an experiment takes a linear quotient, kills \(A_K\), retains \(b\), and must allow multiplication by every attainable response. Its least state dimension **on compatible inputs** is the least finite \(\dim_k(W/P)\) with \(K\subseteq P\) and \(db\notin P\). If none exists no finite experiment of this kind works. Every intermediate stable linear space is already an algebra.

The precise statements in [DifferentialMemory](DifferentialMemory.lean) are `mem_adjoin_iff`, `product_mem`, `retains_iff_intermediate` and `retains_iff_differential`. The stability requirement matters. One freely chosen scalar question can separate any single vector outside a subspace.

On unrestricted inputs \(B\), the corresponding minimum is the least dimension of **the image of \(A\)** in any quotient \(B/I\) in which \(b\) remains outside that image. In associative noncommutative algebras take a right ideal and a linear quotient. The multiplication pairing \((a,x)\mapsto f(ax)\) explains why the two sizes coincide. The conductor gives the exact threshold when every further ideal reduction loses the discrepancy. See [RelativeDuality](RelativeDuality.lean), `memory_iff_image`, `maximal_pairing` and `conductor_threshold`.

For any allowed linear operations \(T_i\), the underlying formula minimizes the rank of \(x\mapsto(w\mapsto f(T_w x))\) over scalar readouts killing all continuations of the prescribed invisible inputs and detecting \(b\). The empty word is included. This also works in an infinite-dimensional ambient space. See [ContinuationRank](ContinuationRank.lean), `retains_iff_rank`.

## Extending the same experiment

Let \(C\) be the promised input space inside \(B\). The allowed controls \(T_i\) on \(B\) preserve \(C\). Fix an equivariant surjection \(q:C\to Y\) with induced actions \(S_i\). For any linear extension \(r:B\to Y\) of \(q\), form one map
\[
 E_r(b)_{w,i}=(rT_i-S_i r)\,T_w b .
\]
Include the empty word. Every row of \(E_r\) is zero on \(C\). Its kernel is the largest invariant part of \(B\) where this extension commutes with the controls.

**The least dimension on arbitrary inputs inducing precisely the identifications of \(q\) on \(C\) is**
\[
 \dim Y+\min_{r|_C=q}\operatorname{rank} E_r .
\]
The map \((r,E_r)\) attains the indicated dimension for each finite candidate. The two readouts are independent because a promised input can correct \(r\) without affecting \(E_r\). In the other direction a detector lets one extend the readout through its quotient. See [DetectorExtension](DetectorExtension.lean), `extension`, `free_extension` and `extension_cost`.

In the history classification, take \(Y=C/A_F\) for an invariant family \(F\le H_A\) detecting \(b\). Then \(\dim Y=\dim F\). Minimize the **sum** over \(F\) and \(r\). This gives the exact unrestricted minimum under extensions of the actual controls on \(C\). Optimizing the two terms independently would permit two different experiments. See [JointExtension](JointExtension.lean), `unrestricted`.

## Several simultaneous constraints

Suppose an algebra \(R\) acts by \(\rho\) on \(B\), preserving \(A\) and each input subspace \(C_i\). Write \(\rho(I)C_i\) for the linear span of all indicated products. One stable quotient killing \(A\), retaining \(b\), and using at most \(n_i\) coordinates on each \(C_i\) exists exactly when
\[
 \exists I_i\text{ right ideals of }R,\qquad
 \dim_k R/I_i\le n_i,\qquad b\notin A+\sum_i\rho(I_i)C_i.
\]
The ideals may be chosen in reverse order under inclusion of the input spaces. For one linear operator use monic polynomials of degrees at most \(n_i\). For a nilpotent \(T\) the criterion reduces to
\[
 b\notin A+\sum_i T^{n_i} C_i.
\]
Include \(B\) among the \(C_i\) for an overall bound. [StateProfile](StateProfile.lean) and [PolynomialProfile](PolynomialProfile.lean) prove these results. The [thermal example](../Thermofield/JointThermalResponses.md) gives systems in which all proper collections of constraints agree and the full collection separates them.

## Scope

The space of attainable answers forgets any difference between sources that give exactly the same answers. If shared causes, energy, locality, positivity, paths, or uniformity in a limit matter, the maps from the source spaces and the relevant restrictions must be specified. A metric cannot in general be deduced from an abstract algebra. The [evidence map](JointResponseAtlas.md) records where these distinctions already matter in the corpus.
