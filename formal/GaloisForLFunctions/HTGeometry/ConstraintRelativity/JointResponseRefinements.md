# Which joint laws exist, and which decisions can persist?

[Overview](JointResponse.md) · [The tree](JointResponseTree.md) · [Differential classification](JointResponseFibres.md) · [States](JointResponseStates.md)

Suppose at least three sites share \(X\). Work in \(B=\mathbb R[X]^I\) with \(R=\mathbb R[X]\). Let \(U\) be a finite-colength algebra containing \(X^N B\). The question is to find all subalgebras \(L\subseteq U\) that preserve every proper projection and impose exactly \(h\) further independent linear conditions over \(\mathbb R\). One can take \(U\) to be the compatibility algebra of the partial record. One can also start at a particular law already selected.

## The part forced by multiplication

Choose one reference site \(o\) and write
\[
 M=\{x\in U:x_o=0\},\qquad
 F_h=R\mathbf1+M^2+X^hU.
\]
All three terms are forced. The diagonal expresses the shared control. The last expresses the height. The middle is the essential restriction. For \(x,y\in M\), correct \(x\) and \(y\) at two different sites away from \(o\) to get elements of \(L\). The two corrections multiply to zero. A law element vanishing at \(o\) times a compatible element lies in \(L\), since one can correct the latter at \(o\). Thus \(xy\in L\).

Conversely **every \(R\)-submodule between \(F_h\) and \(U\) is already an algebra**. Subtract the value at \(o\) before multiplying. The two centred factors multiply into \(M^2\). Hence the remaining conditions on an intermediate submodule concern only its length and its projected images.

[CentredProducts](../../HilbertMetric/Kernels/CentredProducts.lean) `vanishing_factor`, `square_forced`, `square_sufficient` · [BranchBase](../../HilbertMetric/Kernels/BranchBase.lean) `base_interval`, `Layer.contains`, `Layer.level`, `Layer.loss`

## A feasibility test and a device producing every possibility

For each site write \(c_i=c_i(U)=\min\{m:X^m e_i\in U\}\). The level of height \(h>0\) is nonempty exactly when
\[
 \boxed{\qquad X^{h-1+c_i}e_i\notin F_h \quad\text{for every }i.\qquad}
\]
Equivalently \(c_i(F_h)=h+c_i\) for every site, a formulation also valid at \(h=0\). This uses no proposed law. All computations take place by order \(N+h\), since \(X^{N+h}B\subseteq F_h\).

Build **one state space** \(Q_h=B/F_h\) with shift \(T[x]=[Xx]\). Pick a real linear functional \(z\) on it nonzero on each nonzero last vector \([X^{c_i(F_h)-1}e_i]\) of the isolated strings. There is such a functional by avoidance of finitely many proper hyperplanes. Set
\[
 \boxed{\qquad L_z=\{x\in U:z(T^j[x])=0,\quad 0\le j<h\}.\qquad}
\]
When the test passes, the \(L_z\) are exactly the desired laws. The sensor sees every terminal coefficient, so no isolated string is allowed to shorten. There are at most \(h\) extra scalar conditions. Either fact in isolation would be insufficient. Together they force all projections to agree and the extra codimension to be exactly \(h\).

For the converse, pull a sensor meeting every last vector back from \(B/L\). The law lies inside the resulting silent space. Any further enlargement would shorten each site string, so equality follows. This same sensor is optimal for the **different** experiment on \(Q_h\) allowing multiplication by arbitrary members of \(F_h\).

[SilentSignals](../../HilbertMetric/Kernels/SilentSignals.lean) `silent_kernel`, `silent_bound`, `silent_level` · [BranchCriterion](../../HilbertMetric/Kernels/BranchCriterion.lean) `at_full_length`, `silent_relative`, `layer_iff`, `marks_iff` · [LayerSensors](../../HilbertMetric/Kernels/LayerSensors.lean) `layer_by_sensors`, `same_sensor`

## Deciding many observations at once

A useful way to probe a law is to ask whether some signals must always occur together. Take **any** set of required signals \(D\) and a **finite** list \(w_1,\dots,w_s\) that must be forbidden. Write
\[
 F=F_h+\operatorname{span}_R D.
\]
There is one law making all of those decisions precisely when
\[
 D\subseteq U,\qquad c_i(F)=c_i+h\ \ (\forall i),\qquad w_j\notin F\ \ (\forall j).
\]
The sensor can be chosen nonzero on each forbidden class in addition to the last vectors. Thus exclusions which are separately possible, with the same positive requirements at the same height, can be made together in any finite number. The field here is \(\mathbb R\).

If the positive requirements are feasible, \(F\) is the intersection of **all** laws meeting them. For \(D=\varnothing\), the observed level therefore recovers \(F_h\) itself, independently of the chosen reference site. The intersection need not have the original projected images.

[SimultaneousExclusions](../../HilbertMetric/Kernels/SimultaneousExclusions.lean) `extra_marks`, `avoid_iff`, `common_iff` · [ForcedSignals](../../HilbertMetric/Kernels/ForcedSignals.lean) `observations`, `consequence`

## Predicting how long a chosen answer can continue

Suppose \(L\) has height \(r>0\) under \(U\). For \(s\ge0\) let
\[
 B_s(H)=\{x\in U:X^s x\in H\}.
\]
This operation reverses an extension. If \(H\) has height \(r+s\), then
\[
 H\subseteq L\quad\Longleftrightarrow\quad B_s(H)=L
             \quad\Longleftrightarrow\quad X^s L\subseteq H.
\]
It follows that **the longest continuation can be tested from the given law by linear algebra**,
\[
 \boxed{\quad\text{there is a descendant of }L\text{ at height }r+s
       \quad\Longleftrightarrow\quad B_s(F_{r+s})\subseteq L.\quad}
\]
An obstruction is a specific signal \(x\) rejected by \(L\) whose \(s\)-th shift is already forced at the higher level. Even when the higher level is populated, its branches need not have passed through this \(L\).

More generally take \(F=F_{r+s}+\operatorname{span}_R D\) with \(D\subseteq U\). To require \(D\) in the descendant and exclude a finite list \(w_j\), test
\[
 B_s(F)\subseteq L,\qquad w_j\notin F+X^s L\quad(\forall j).
\]
Indeed \(B_s(F+X^sL)=B_s(F)+L\). If this equals \(L\), each isolated string of \(F+X^sL\) must reach its full length \(r+s+c_i\), since \(r\) is positive. The feasibility test applies. At the root use the original length test.

[AncestorDivision](../../HilbertMetric/Kernels/AncestorDivision.lean) `back_shift`, `back_length`, `back_iff` · [ContinuationTest](../../HilbertMetric/Kernels/ContinuationTest.lean) `back_target`, `continuation_iff`, `continuation_test`
