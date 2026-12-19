# Subspaces, local actions and their common realization

[Overview](JointResponse.md) · [Classifying the possible laws](JointResponseFibres.md#three-spaces-at-one-resolution) · [One detector](JointResponseDetector.md)

A local question can mean “what is the value at this site?”, “what is its third coefficient?” or any scalar combination of such questions. Place the local questions from all sites inside a common vector space. Their linear dependencies specify which answers can be given simultaneously.

**A law can be recovered by testing which operations respect those dependencies.** At minimum dimension, this principle also works in reverse. The law fixes the geometry of the questions up to a precise freedom of calibration.

## Start with questions

Fix a field \(k\), finitely many finite-dimensional commutative unital \(k\)-algebras \(D_i\), and a finite-dimensional \(k\)-space \(M\). Put \(B=\prod_iD_i\). Start with linear maps
\[
 r_i:D_i^*\longrightarrow M,\qquad P_i=\operatorname{im}r_i.
\]
These maps specify how each site asks questions. A covector \(z\in M^*\) gives a tuple of answers \(w\in B\) by \(f(w_i)=z(r_i f)\). Write \(W\) for the space of all answers. The \(P_i\) span \(M\) exactly when the answers determine \(z\). Retaining all questions at site \(i\), meaning \(r_i\) is injective, is equivalent to projecting \(W\) onto \(D_i\).

A tuple \(b\in B\) acts on the questions by \(f\mapsto b_i f\), where \((b_i f)(x)=f(b_i x)\). Ask for one linear operator \(S\) on \(M\) with
\[
 S r_i f=r_i(b_i f) \quad\text{for every }i,f.
\]
When the sites span, the operator exists precisely for
\[
 b\in\operatorname{Stab}(W)=\{b:bW\subseteq W\},
\]
and is unique. This is an algebra. Composition and addition on \(M\) realize multiplication and addition of tuples.

If \(1\in W\), the algebra lies inside \(W\). The quotient \(M\to\operatorname{Stab}(W)^*\) matching all site questions is then canonical. It is an isomorphism precisely when \(W\) is multiplicatively closed. Equivalently, starting with the covector that answers \(1\), translating by the allowed operators gives every covector on \(M\).

More generally, for two spanning families \(r,s\), a linear map carrying \(r_i f\) to \(s_i f\) for every \(i,f\) exists exactly when \(W_s\subseteq W_r\). It is unique and surjective. Thus the diagram with all question labels retained is classified by its embedded space of answers. [ConfigurationRecognition](ConfigurationRecognition.lean) proves `realizable`, `quotient_iff`, `isomorphism_iff`, `canonical`, `recognition` and `cyclic_model`.

## Start with a law

Fix a unital subalgebra \(A\subset B\) projecting onto every site. The canonical configuration has
\[
 M=A^*,\qquad r_i f(a)=f(a_i),\qquad S_b\phi(a)=\phi(ba)\quad(b\in A).
\]
For a different configuration require only two things.

1. Each \(r_i\) is injective.
2. For every \(b\in A\), some linear operator performs its local actions simultaneously.

No relation between operators for different \(b\)'s is stipulated. The sites can have overlapping images. There can even be unused states.

**Minimum and rigidity.** Then \(\dim M\ge\dim A\). At equality the sites span, the tuples that act are exactly \(A\), and there is a linear isomorphism \(E:M\to A^*\) and a unit \(u_i\in D_i^\times\) for each site with
\[
 E(r_i f)(a)=f(u_i a_i),\qquad E S_b E^{-1}\phi(a)=\phi(ba).
\]
In particular the actual subspaces \(E(P_i)\) are exactly the canonical ones. The minimum exists over every field. [ConfigurationMinimum](ConfigurationMinimum.lean) proves `minimum`, `attained`, `membership`, `minimum_model` and `intertwines`.

There is a useful local form of the proof. With the answers on a set \(S\) fixed at zero, consider what can change at a new site \(i\). The changes for \(A\) sit inside the changes for \(W\). Multiply a tuple in \(A\) by a reading taking value \(1\) at \(i\). Comparing successive increments gives the dimension inequality, including for every subset. Equality in the total forces equality at each increment, for **every order** of inspection.

At equality \(W=uA\) for a unit \(u\in B^\times\). To see the issue, surjectivity at each site by itself gives no single reading invertible everywhere over a finite field. The equalities of the change spaces let one construct that reading a site at a time. [ReadingDimension](ReadingDimension.lean) proves `decrease`, `saturated`, `local_multiple`, `simultaneously` and `rigid`. It also covers algebras \(A\) acting on \(W\) without assuming their projections are full.

This size question differs from finding the least quotient that detects **one** forbidden input. A [full-cost detector](JointResponseDetector.md) brings the two questions together.

## Maps between configurations

Now keep the site subspaces and their local algebra actions. Forget the individual scalar questions. Let \(A,L\subseteq B\) be two laws projecting onto all sites. A map \(L^*\to A^*\) must carry each site into its counterpart and commute there with all local actions. The complete space of such maps is
\[
 (L:A)=\{c\in B:cA\subseteq L\},\qquad
 \phi\longmapsto [a\mapsto\phi(ca)].
\]
Composition is multiplication of the relative multipliers. Endomorphisms recover \(A\). A map onto **each** corresponding site exists precisely for \(A\subseteq L\). One global surjection without the site conditions would only compare dimensions.

If the laws contain a common \(t\) that generates every site algebra, the data reduce to
\[
 \boxed{\quad (M,T,(P_i)_i),\quad T P_i\subseteq P_i.\quad}
\]
Here \(T\) is dual multiplication by \(t\). The maps are exactly the intertwiners of \(T\) preserving each specified site. This is an ordinary problem about invariant subspaces, with a geometric interpretation of its endomorphisms, maps and quotients. See `maps`, `composition`, `reconstruct`, `inclusion` in [LocalMultipliers](LocalMultipliers.lean) and `control_maps`, `control_inclusion` in [ControlConfiguration](ControlConfiguration.lean).

## The subspaces can be observed

In a finite-dimensional ambient algebra \(B\), take an input \(\delta\notin A\) that falls into the image of \(A\) modulo **every nonzero ambient ideal**. Then every smallest detector \(q:B\to M\) of \(\delta\) has dimension \(\dim A\). If \(e_i B\) supplies site \(i\), use \(P_i=q(e_i B)\). For a product, \(e_i\) is the idempotent selecting that factor. More generally, require \(e_i b=0\) exactly when the projection of \(b\) onto site \(i\) vanishes.

For any normalized scalar output \(z(q\delta)=1\), the record \(v\mapsto [a\mapsto z(\rho(a)v)]\) identifies these actual subspaces with the dual configuration above. In particular a tuple \(b\) is allowed precisely when one operator can send \(q(e_i y)\) to \(q(e_i b y)\) for every \(i,y\).

For two laws with such detectors, one common control generating all site algebras suffices. **Inclusion of the embedded laws is equivalent to a single intertwiner between the two actual state spaces mapping each supplied subspace onto its counterpart**, from the larger law to the smaller. No prior identification of the state coordinates or scalar outputs is necessary.

[DetectorSites](DetectorSites.lean) proves `Exposed.full`, `port_site`, `joint_action` and `single_operator`. [StateInclusion](StateInclusion.lean) proves `canonical` and `states`. All configuration results are in `HTGeometry.ConstraintRelativity.Detector.Configuration` or its `Diagram` namespace.

The [filtered classification](JointResponseFiltration.md) gives a way to read the joint algebra directly from one operator and its invariant subspaces.
