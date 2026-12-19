# Polynomial branches and a symmetry that cannot be continued

[Overview](JointResponse.md) · [The geometry of three sites](JointResponseSites.md) · [Detector reconstruction](JointResponseDetector.md)

## A three-element field

Each of three instruments returns a polynomial. Their first two coefficients agree. Write the next two as
\[
 x_i=a+b t+c_i t^2+d_i t^3 \pmod{t^4}.
\]
Use arithmetic in \(\mathbf F_3\). At precision \(t^3\) impose one additional equation, with \(v=0\) or \(1\).
\[
 \sum_i c_i+v b=0 .
\]
Omit any one instrument and the equation can always be satisfied by choosing its missing coefficient. Both laws are symmetric. Replacing the coordinate independently on one instrument by \(t+c t^2\) changes its quadratic coefficient by \(cb\), so independent calibrations can exchange the laws.

At precision \(t^4\), ask for a law with **one more independent equation**, still admitting every allowed proper observation and inducing the given lower law. All such extensions take the form
\[
 \sum_i d_i+\sum_i\lambda_i c_i+w b=0,\qquad
 \sum_i\lambda_i=2v .
\]
Multiplication forces the second condition. The lists \((\lambda,w)\) and \((\lambda+r\mathbf1,w+rv)\) describe the same law, since one may add \(r\) times the earlier equation.

Each lower law has nine extensions. For \(v=0\) three retain the full permutation symmetry. For \(v=1\) none do. Indeed, invariance under all transpositions forces equal weights, and three equal weights sum to zero. The free \(w\) gives the three choices when permitted. Under independent coordinate changes all eighteen extensions are equivalent. A *shared* coordinate change fixes each law.

Even the smallest detector sizes agree. For the discrepancy on a single branch at the newest order the two sizes, on compatible and arbitrary inputs respectively, change from \((1,4)\) to \((2,6)\).

**The lost information is which identification of the instruments must continue to work.** Retaining an independent-calibration class at each precision, its size, and the number of extensions fails this test. In the independent description one would have to transport the symmetry action as well.

The exact counts, classes and sizes are [ContactLastLayer](ContactLastLayer.lean) `LastLayer.Three.nine`, `three`, `none`, `one_class` and `memory`. The extension count fixes the upper divisor as in the classification below. Merely pulling the lower equation back unchanged would be a different question.

## The full classification

Let \(n\ge3\), \(p\in k[t]\setminus\{0\}\) and \(B=k[t]^n\), with \(k\) any field. Write \(C\) for the tuples congruent to each other modulo \(p\). Seek unital **\(k\)-subalgebras** \(A\subseteq C\) giving the same image as \(C\) whenever any one branch is omitted. The common polynomial \(t\) is not required to belong to \(A\). Fix an index \(o\).

Choose a monic divisor \(g\mid p\), write \(Q_g=k[t]/g\), and take units \(u_i\in Q_g^\times\), \(u_o=1\), and \(v\in Q_g\) with
\[
 \sum_i u_i=p'v\quad\text{in }Q_g.
\]
One obtains a law by writing \(x_i=f+p z_i\) and imposing
\[
 \boxed{\qquad v f'+\sum_i u_i z_i=0\quad\text{in }Q_g.\qquad}
\]
Every law occurs exactly once. The case \(g=1\) gives \(C\). The equations include the derivative of the common polynomial, even though the observations themselves do not involve derivatives. Changing \(f\) by \(p h\) changes each \(z_i\) by \(-h\). The balance equation is exactly what makes the answer independent of this choice. The derivative of \(f\) expresses the product rule for the discrepancy. A unit weight lets any one branch supply a correction.

[ContactLaws](ContactLaws.lean) proves `proper` and `unique_parameters`. [ContactClassification](ContactClassification.lean) proves `represents` and `classification`. In particular the version requiring the whole diagonal polynomial ring is \(v=0\).

## Change of coordinates

Consider changes on an individual branch of \(k[t]/(p g)\) fixing its reduction modulo \(p\). Exactly the following transformations occur.
\[
 f\longmapsto f+p c f',\qquad c\in Q_g,\quad 1+c p'\in Q_g^\times .
\]
Under pullback by a list \(c_i\), the weights become \(u_i(1+c_i p')\), and \(v\) becomes \(v+\sum_i u_i c_i\). Normalize at \(o\) again. A common \(c\) multiplies the whole equation by one unit. Independent changes identify two laws with fixed \(g\) precisely when their normalized weights agree modulo the ideal \((p')\) in \(Q_g\). This criterion has no separate condition on the two values of \(v\).

Permutation symmetry forces \(u_i=1\) for every \(i\). For fixed divisor \(g\), a symmetric law exists exactly when \(p'\) divides \(n\) in \(Q_g\). For \(p=t^d,\ d\ge2\), a strict symmetric law for some divisor exists exactly when \(n=0\) in \(k\).

See [ContactCoordinates](ContactCoordinates.lean) `displacement`, `coordinate_iff`, [ContactOrbits](ContactOrbits.lean) `transport`, `transfers`, `orbits`, [ContactShared](ContactShared.lean) `shared` and [ContactSymmetry](ContactSymmetry.lean) `invariant_iff`, `symmetric_divisor`, `symmetric_contact`.

## Vary the precision

For monic \(q\mid g\), discarding multiples of \(p q\) replaces the law by its parameters reduced modulo \(q\). The discrepancy \(C/A\) is linearly isomorphic to \(Q_g\). The remaining dimensions are
\[
 \dim B/A=(n-1)\deg p+\deg g,\qquad
 \dim \operatorname{im}(A\bmod p q)=\deg p+(n-1)\deg q .
\]

Given a law at \(q\), ask for **all** extensions with divisor \(g\). When \(g\mid q^N\) for some \(N\), units lift freely. One can choose lifts of \(v\) and \(n-2\) of the non-normalizing weights. Balance determines the last weight. Thus the fibre has \((n-1)(\deg g-\deg q)\) free scalar parameters. This is also the gain in the dimension of the image. The equality concerns this particular family.

When \(g\mid q p'\), a symmetric lift exists precisely when the lower law is symmetric and \(p' V=n\) modulo \(g\) for **any** lift \(V\) of its lower \(v\). Then \(\deg g-\deg q\) parameters remain. For the last step \(p=g=t^d,\ q=t^{d-1},\ d\ge2,\ n=0\) in \(k\), the obstruction reduces to \(d\,v(0)=0\). The example above has \(d=2\).

[ContactDimensions](ContactDimensions.lean) proves `reduced_law`, `missing`, `codim_law` and `image_dimension`. [ContactLifts](ContactLifts.lean) proves `Coordinates.fibre`, `dimension`, `count` and `layers`. [ContactShared](ContactShared.lean) proves `obstruction` and `symmetric_count`.

## One mark, two input spaces

Put \(p=t^d,\ g=t^r\) with \(0<r\le d\). Mark the response supported at \(o\) with value \(t^{d+m}\), \(0\le m<r\). A single linear quotient preserving multiplication by the law can detect this mark with at most \(l\) states on \(C\) and \(s\) on \(B\) exactly when
\[
 l\ge m+1,\qquad s\ge d+(n-1)(m+1).
\]
At \(m=r-1\), take **any** scalar readout \(f\) vanishing on \(A\) but detecting the mark. The radical of \((x,y)\mapsto f(xy)\) on the ambient algebra is precisely the tuples divisible by \(t^{d+r}\). If only multipliers from \(A\) are permitted, the inputs invisible to all those translates, modulo \(A\), have dimension \((n-2)(d-r)\).

[ContactMemory](ContactMemory.lean) proves `joint`, `radical` and `invisible_dimension`. The Lean namespace for this chapter is `HTGeometry.ConstraintRelativity.Contact`.
