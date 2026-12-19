# Reading the laws from one detector

[Overview](JointResponse.md) · [A three-branch example](JointResponseContact.md)

The point of a detector is to tell whether one datum can come from the proposed law. In the setting below the same detector can answer a second question. **What other laws could have given the earlier measurements?**

## What is measured

Let \(A\) be a unital commutative \(k\)-subalgebra of \(B\). A detector is a surjective linear map \(q:B\to M\) killing \(A\), retaining \(\delta\), with an induced representation
\[
 \rho:A\to\operatorname{End}_k M,\qquad q(ay)=\rho(a)q(y).
\]
The minimum finite dimension of \(M\) is \(\mu_A(\delta)\). The experiments are linear quotients. A scalar readout chosen separately for each multiplication would be a different test.

In **any smallest detector**, pick any \(z\in M^*\) with \(z(q\delta)=1\). Then
\[
 u\longmapsto [a\mapsto z(\rho(a)u)]
 \quad\text{identifies}\quad M\simeq (A/\ker\rho)^*.
\]
Indeed, the kernel of this record would yield a smaller detector. Hence the translates of \(z\) exhaust \(M^*\). They identify precisely the same operators as \(\rho\). Every endomorphism commuting with the operators of the detector is itself \(\rho(a)\) for some \(a\). These claims require no finite dimension for \(B\) or \(A\).

Call the minimum **full** if \(A\) is finite dimensional and \(\mu_A(\delta)=\dim A\). This is the largest possible minimum by [multiplication duality](RelativeDuality.lean). Then \(\rho\) is faithful. One can recover a copy of the entire algebra \(A\) as a subalgebra of endomorphisms of the minimal detector.

## Recovering the family

Fix a character \(\epsilon:A\to k\), put \(\mathfrak m=\ker\epsilon\), and let \(\delta\notin A\) satisfy
\[
 \delta^2=0,\qquad a\delta=\epsilon(a)\delta.
\]
Suppose a coarser measurement determines \(Y=A+k\delta\). A refinement \(L\) is a unital subalgebra with \(L+k\delta=Y\) and \(\delta\notin L\). These are exact embedded objects. They can be isomorphic as abstract algebras.

Set \(v=q\delta\). In a minimum detector with full cost form the linear subspace
\[
 T=\{u\in\ker z:\ (\rho(a)-\epsilon(a)I)u\in kv\quad\forall a\in A\}.
\]
Every refinement, exactly once, is given by
\[
 \boxed{\quad L_u=\{a+z(\rho(a)u)\delta:a\in A\},\quad u\in T .\quad}
\]
The scalar \(d_u(a)=z(\rho(a)u)\) is the coefficient in the equation
\(\rho(a)u=\epsilon(a)u+d_u(a)v\). Composing two such actions forces
\(d_u(ab)=\epsilon(a)d_u(b)+\epsilon(b)d_u(a)\). Conversely the detector record realizes every such derivation. This is why a tangent vector to the algebra gives an actual neighbouring algebra. The square of the correction vanishes exactly.

There are three qualifications.

* Changing \(z\) to another normalized \(z'\) sends \(u\) to \(u-z'(u)v\). The law is unchanged.
* When the cost is smaller, the visible tangent space consists precisely of derivations annihilating \(\ker\rho\). This is a sharp description of what is lost.
* To specify which measurements can be omitted, keep their positions in \(Y\). For \(s_i=a_i+c_i\delta\), requiring \(L_u+ks_i=Y\) excludes exactly \(z(\rho(a_i)u)=c_i\). Only the marked operator \(\rho(a_i)\) and scalar \(c_i\) are needed for this test.

If each \(ks_i\) is a nonzero ideal in \(B\) and every nonzero ideal contains one of these directions, a refinement has all the prescribed images **if and only if** its minimum detector dimension is full. For example these are precisely the last coefficients on the branches of a product of truncated polynomial rings. An omitted direction lying in \(L\) would give a further ideal reduction that keeps the discrepancy and shrinks the image of \(L\). If all are excluded, every nonzero ideal absorbs the discrepancy.

## One parameter, two precisions

Suppose \(x\in\mathfrak m\), \(b\in B\), \(xb=\delta\notin A\), and \(a\delta=\epsilon(a)\delta\) for every \(a\in A\). Now \(\delta^2=0\) follows. The two conditions on the ambient experiment are

1. Every input killed by multiplication by \(x\) is in \(Y=A+k\delta\).
2. Every nonzero ideal of \(B\) contains some \(xa+c\delta\) with \(a\in\mathfrak m\) and \(c\ne0\).

These conditions concern multiplication alone. They say nothing about optimal detectors or the number of laws. Condition 2 forces every refinement to have full cost, since every derivation kills \(xa\). For the earlier observation, an ideal \(I\) with \(xI\ne0\) contains an input mapping under \(x\) to \(xa+c\delta\). Condition 1 now puts \(b\) in \(Y+I\). The largest ideal reduction retaining \(b\) is exactly the kernel of multiplication by \(x\).

For finite-dimensional \(A\), in **every** smallest \(q\) for \((A,\delta)\),
\[
 \begin{aligned}
   \mu_A(\delta)&=\dim A=\dim M,\\
   \mu_Y(b)&=\dim xA=\operatorname{rank}\rho(x),\\
   q_{\rm old}(y)&=q(xy)\in \operatorname{im}\rho(x).
 \end{aligned}
\]
The last map is itself a smallest detector for \((Y,b)\). Every alternative refinement has the same new cost. The earlier experiment can be located inside the later one.

Test just \(x\) and write \(T_x=\{u\in\ker z:\rho(x)u\in kv\}\). Then
\[
 \boxed{\quad \mu_A(\delta)-\mu_Y(b)=\dim T_x
       =\dim T+\dim(\mathfrak m^2/x\mathfrak m).\quad}
\]
Indeed \(T\) is dual to \(\mathfrak m/\mathfrak m^2\), and the one-control condition annihilates only \(x\mathfrak m\) inside \(\mathfrak m\). The products impose the missing equations. For a field of size \(Q\) this gives the exact count
\[
  |\{L\}|\cdot |\mathfrak m^2/x\mathfrak m|=Q^{\,\mu_A(\delta)-\mu_Y(b)} .
\]
These are counts in fixed coordinates. The [polynomial example](JointResponseContact.md) shows how much can disappear after identifying coordinate changes.

## Lean statements

All modules are in `HTGeometry.ConstraintRelativity.Detector`.

| Result | Statements |
|---|---|
| Minimum quotient, dual record, commutant | [DetectorAlgebra](DetectorAlgebra.lean) `exists_minimum`, `minimal`, `cyclic`, `range`, `commutant`, `size` |
| State equation and change of output | [DetectorTangents](DetectorTangents.lean) `directions_iff`, `visible`, `identify`, `renormalize` |
| All embeddings, one further restriction | [DetectorSections](DetectorSections.lean) `presentation`, `sections`, `proper_iff` |
| Exact equivalence with full cost | [DetectorReconstruction](DetectorReconstruction.lean) `full_iff`, `cost_iff_images`, `recover_point`, `reconstruct`, `always_reconstruct` |
| Previous minimum and actual map | [DetectorReduction](DetectorReduction.lean) `earlier`, `restrict`, `nested` |
| One operation versus all | [DetectorBalance](DetectorBalance.lean) `tangent_eq`, `balance`, `single_iff`, `joint_le_single`, `excess` |
| Sharp count and both minima | [DetectorExchange](DetectorExchange.lean) `full_refinement`, `exchange`, `count`, `on_detector` |
