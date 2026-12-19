# A third subspace carries a number

[Overview](JointResponse.md) · [One operator and its subspaces](JointResponseFiltration.md)

## A six-dimensional example

Work in \(R=\mathbf Q[t]/t^4\). Fix a rational number \(r\). The allowed triples of readings are
\[
 \boxed{\quad (x,\ x+d,\ x+(2+rt)d),\qquad x\in R,\quad d\in(t^2).\quad}
\]
Every pair gives **all** pairs agreeing modulo \(t^2\). Any two readings determine the third. The abstract algebra is always the same, because projecting onto any chosen pair identifies it with \(R\times_{R/(t^2)} R\).

Let \(A_r\) be this algebra of triples, \(M=A_r^*\), \(T\) dual multiplication by the diagonal \(t\). Each \(P_i\) is the subspace of questions asked at site \(i\). The common space has dimension six. For **any** \(r,s\), after omitting a site there exists an invertible linear map between the two six-dimensional spaces matching the shifts and every question at both remaining sites. The map is allowed to depend on the omitted site.

There is a direct experiment using only the operator and the positions of the three subspaces. For a candidate \(c\) ask for a single \(S\) acting by
\[
 S|_{P_0}=0,\qquad S|_{P_1}=T^2,\qquad S|_{P_2}=2T^2+cT^3.
\]
It exists **if and only if \(c=r\)**. No coordinates on the individual subspaces are needed. This fixes \(r\) with labelled sites. With arbitrary permutation of the sites the exact invariant is \(r\) up to sign.

In particular, compare \(1\) and \(2\). All the following tests agree.

* Every proper subsystem, with the actual shift and local questions.
* The abstract algebra, with its diagonal copy of \(R\).
* The possible leading terms at every order.
* At **every** \(j\), the entire space of lists \(a\) admitting an operator acting by \(a_iT^j\) on the sites.

The three subspaces taken together distinguish the systems, even up to relabelling. In coefficients \(x_i=a+b t+c_i t^2+d_i t^3\), the equations are
\[
 c_2-2c_1+c_0=0,\qquad d_2-2d_1+d_0=r(c_1-c_0).
\]
For nonzero \(r\), a pure quadratic change therefore needs all the \(c_i\) equal. Allowing a cubic correction permits the extra direction \((0,1,2)\) on the quadratic row. It is the slope of the required correction that is lost on separating the orders.

See [ThreeSiteFamily](ThreeSiteFamily.lean) `pairs`, `two_sites` and `same_abstract`, [MixedOrders](MixedOrders.lean) `belongs`, `same_leading`, `independent_pure`, `identifies` and `size`, [MarkedTriples](MarkedTriples.lean) `levels`, `pair_model`, `reads_mark`, `fixed`, `unlabelled` and `separation`. These are in `Detector.Jets.ThreeSites` under `HTGeometry.ConstraintRelativity`.

## Which positions are possible?

Let \(R\) be any commutative ring and \(I\) an ideal. Require a subalgebra \(A\subseteq R^n\) containing the diagonal \(R\), \(n\ge3\), such that each pair gives exactly the pairs congruent modulo \(I\). Fix two distinct sites \(o,e\). Suppose their readings determine all the others.

**Then \(I^2=0\).** For a third site, choose one tuple vanishing at \(o\) and taking a prescribed value \(v\in I\) at the third site. Prescribe a second vanishing at \(e\) with value \(w\in I\) at the third site. Their product vanishes at both determining sites, hence everywhere, giving \(vw=0\).

There is an exact converse and a classification. In the square-zero case choose points
\[
 p_i\in\operatorname{End}_R(I),\qquad p_o=0,\quad p_e=1,\qquad
 p_j-p_i\text{ surjective for }i\ne j.
\]
Take the tuples \(\big(x+p_i v\big)_i\) for \(x\in R,\ v\in I\). These give exactly the desired algebras, once each. Another pair determines the tuple precisely when the corresponding difference is injective as well. The coordinates are recovered by setting the first reading to zero and varying the second.

If \(R\) is finite-dimensional over a field, \(\dim A\ge\dim R+\dim I\), with equality exactly for these laws. Every pair is then determining. Thus after fixing two sites the **positions of all other sites in an endomorphism ring** parameterize a realization problem. The geometry of invertible differences has a classical relative in [projective lines over rings](https://arxiv.org/abs/1304.0098).

[TwoSiteDetermination](TwoSiteDetermination.lean) proves `Pairs.square`, `directions`, `determined` and `classification`. [PairGeometry](PairGeometry.lean) proves `pairEquiv`, `lower`, `at_minimum` and `minimum_class` in `Detector.Configuration.Pairs`.

## A necessary geometric test outside the minimum

Let \(A\subseteq\prod_iD_i\) be any law projecting onto every site, and let \(P_i\subset A^*\) be the dual sites. For a set \(S\) define
\[
 I_i(S)=\{a_i:a\in A,\ a_j=0\ (j\in S)\},\quad
 H_i(S)=P_i\cap\sum_{j\in S}P_j .
\]
The conditional changes \(I_i(S)\) are ideals. Under the dual inclusion \(D_i^*\hookrightarrow A^*\), the annihilator of \(I_i(S)\) maps **onto** \(H_i(S)\). Products give
\[
 I_i(S) I_i(U)\subseteq I_i(S\cup U)\subseteq I_i(S)\cap I_i(U).
\]
In finite dimension, if \(D_i\) is a principal ideal ring, \(h_i(S)=\dim H_i(S)\) therefore satisfies
\[
 h_i(S\cup U)\le h_i(S)+h_i(U),\qquad
 \max_{j\in S}\dim(P_i\cap P_j)\le h_i(S)\le\sum_{j\in S}\dim(P_i\cap P_j)
\]
for nonempty \(S\). A general arrangement of subspaces fails even this test. Three distinct lines in a plane have zero pairwise intersections and each lies in the sum of the other two. The test is necessary. The six-dimensional example shows how much information can remain beyond such dimensions.

[OverlapIdeals](OverlapIdeals.lean) proves `Diagram.overlap_eq`, `rank_identity`, `union`, `subadditive` and `pair_bounds` in `Detector.Configuration`.
