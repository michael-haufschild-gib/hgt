# What can every experiment on k sites miss?

[Overview](JointResponse.md) · [Reciprocal metrics](JointResponseFrames.md) · [Maps between laws](JointResponseTransitions.md)

**Answer in the one-parameter real model.** Fix \(k\ge1\) and \(n\ge0\). With \(k+n\) sites there is one observation record on every set of at most \(k\) sites. The laws with that record contain an entire interval whose points correspond to **all** linear families on \(n\) sites at half the precision. The correspondence preserves their inclusion order, relative dimensions, directed distances and transition maps. One fixed orthogonal projection recovers each original metric at every scale, up to the same scalar factor. The number of sites is optimal under the stated contact and precision conditions.

Put another way, even when every local experiment is specified in full, the freedom in the common source can be as large as the whole class of linear systems one started with.

## The construction

Let \(R=\mathbb R[X]\). Split the labels into \(k\) anchors and \(n\) further sites, \(m=k+n\). At each site allow a polynomial reading to precision \(2N\). The common partial record says that on every selection of at most \(k\) sites **all** tuples agreeing modulo \(X^N\) occur. We describe the full laws using polynomial lifts.

1. Place the \(m\) labels at distinct real coordinates. For a vector \(y\) of readings, fit a polynomial of degree \(<k\) in the **site coordinate** to its values at the anchors. At the remaining sites subtract that prediction from the reading. This gives a linear residual \(D y\) with \(n\) coordinates. The control \(X\) is independent of the site coordinate.
2. The last \(n\) columns form an identity matrix. Orthonormalize the rows by \(P=(DD^\top)^{-1/2}D\). Thus \(PP^\top=I_n\), \(P\mathbf1=0\). The kernel can realize arbitrary readings on any \(k\) sites, by interpolation, and the same holds for fewer sites.
3. Choose **any** \(R\)-submodule \(X^N R^n\subseteq L\subseteq R^n\). Define
\[
 \boxed{\quad A(L)=\{\,f\mathbf1+X^N y:\ f\in R,\ y\in R^m,\ Py\in L\,\} .\quad}
\]
The choice of \(f\) does not affect the test because \(P\mathbf1=0\). The product of two corrections is a multiple of \(X^{2N}\) and already lies in every \(A(L)\). Thus the result is a unital algebra even when \(L\) has no product. On any \(k\) sites the common part \(f\) and a correction with \(Py=0\) suffice. This proves independence from \(L\) for the **whole image** on each selection.

[ContactInterval](../../HilbertMetric/Kernels/ContactInterval.lean) `Contact.change_iff`, `depth`, `closed`, [InterpolationResidual](../../HilbertMetric/Kernels/InterpolationResidual.lean) `freely`, `free_sites`, [OrthogonalResidual](../../HilbertMetric/Kernels/OrthogonalResidual.lean) `normalize`, `orthogonal`. The normalization uses the positive square root from [ConstitutivePositiveConeMidpointRecovery](../ConstitutivePositiveConeMidpointRecovery.lean).

## What the interval contains

Write \(A_-=A(X^N R^n)\) and \(A_+=A(R^n)\). The latter is the full set of congruent tuples. Every intermediate \(R\)-submodule \(A_-\subseteq U\subseteq A_+\) is \(A(L)\) for the unique
\[
 L=\{Py:X^N y\in U\}.
\]
In particular every such submodule is closed under multiplication. Inclusion is reflected as well as preserved. This is an interval **inside** the fibre of laws with the given partial record. Other points of that fibre can fail to contain \(A_-\).

The discrepancy quotient \(A_+/A(L)\) is linearly isomorphic to \(R^n/L\), induced by \(f\mathbf1+X^N y\mapsto Py\bmod L\). It follows that
\[
 \Delta(A(L))=\Delta(A_+)+\Delta(L),\qquad
 \Delta(A_-)-\Delta(A_+)=nN ,
\]
where \(\Delta(U)\) is the codimension of \(U\) in its whole polynomial space. Here the proof uses the same additivity of codimension as [the curve Euler characteristic calculation](../../CurvesOverFiniteFields/EulerCharacteristic.lean).

[ContactResidual](../../HilbertMetric/Kernels/ContactResidual.lean) `classify`, `inside_algebra`, [ContactCodimension](../../HilbertMetric/Kernels/ContactCodimension.lean) `quotient`, `codimension`, `width`, [ObservationInterval](../../HilbertMetric/Kernels/ObservationInterval.lean) `Contact.interval`.

## Why this many sites?

Take *any* two linear families \(U,V\) of precision \(2N\) on \(m\) sites, with the same projection to **one** nonempty set \(S\) of size \(k\). Suppose the coordinates of every element of \(V\) agree modulo \(X^N\). Then
\[
 \Delta(U)-\Delta(V)\le (m-k)N.
\]
To see the exact cause, hold every coordinate in \(S\) at zero. Write \(C_S(U)\subseteq R^{S^c}\) for the available changes elsewhere. The loss decomposes as
\[
 \Delta(U)=\Delta(U|_S)+\Delta(C_S(U)).
\]
In the comparison, the first terms cancel. The second is largest for \(U\) when \(C_S(U)=X^{2N}R^{S^c}\), and smallest for \(V\) when \(C_S(V)=X^N R^{S^c}\). These two equations together characterize equality. Our two endpoints attain equality simultaneously for every \(S\) of size \(k\).

Even an embedding required only to send strict inclusions to strict inclusions needs \(m\ge k+n\) if \(N>0\), the chosen projection is the same, and outputs satisfy this contact condition. Indeed, independent delays on \(n\) sites admit a chain of \(nN\) strict steps. Each step changes the integer loss by at least one. This proves optimality for representing **all** families, with no minimality claim about an individual example or a prescribed table of distances.

[OmittedSites](../../HilbertMetric/Kernels/OmittedSites.lean) `Omission.split_loss`, [OmissionWidth](../../HilbertMetric/Kernels/OmissionWidth.lean) `width_bound`, `equality`, [IndependentOrders](../../HilbertMetric/Kernels/IndependentOrders.lean) `Box.span`, [ObservationInterval](../../HilbertMetric/Kernels/ObservationInterval.lean) `Contact.required`.

## What the common geometry still sees

Write \(Y_U,G_U\) for the [canonical frame and Gram matrix](JointResponseFrames.md) of \(U\). The same projection \(P\) works for all precisions and all \(L\),
\[
 \begin{aligned}
 P Y_{A(L)} &= X^N Y_L P,\\
 P Y_{A(L)}P^\top &= X^N Y_L,\\
 P G_{A(L)}P^\top &= X^{2N}G_L .
 \end{aligned}
\]
Thus every allowed reciprocal geometry occurs literally in this part of the joint apparatus. Choosing a common set of coordinates for every \(L\) is crucial here.

The underlying general principle is useful independently. For a fixed real matrix \(T\), and families \(L,U\) of the same precision,
\[
 TL\subseteq U,\quad T^\top U\subseteq L
 \quad\Longleftrightarrow\quad TY_L=Y_U T
 \quad\Longleftrightarrow\quad TG_L=G_U T .
\]
The two inclusions make \(T\) intertwine the first two orthogonal projections and survive removal of the first layer. Conversely, intertwining the metrics identifies the initial ranges in the required directions and the same test repeats after division. In the construction, \(P\) sends \(A(L)\) into \(X^N L\), and \(P^\top\) sends \(X^N L\) back into \(A(L)\).

[FrameIntertwining](../../HilbertMetric/Kernels/FrameIntertwining.lean) `frame_intertwines`, [MetricIntertwining](../../HilbertMetric/Kernels/MetricIntertwining.lean) `metric_intertwines`, [ContactCompression](../../HilbertMetric/Kernels/ContactCompression.lean) `compression`, `compressed_frame`, `compressed_metric` and [OrthogonalResidual](../../HilbertMetric/Kernels/OrthogonalResidual.lean) `every_metric`.

## The maps between laws survive too

Let \(d(L,H)=\min\{a\ge0:X^aH\subseteq L\}\) and \(S_{L,H}\) be the corresponding [normalized change of frames](JointResponseTransitions.md), with target first. Then
\[
 \begin{aligned}
 d(A(L),A(H))&=d(L,H),\\
 P S_{A(L),A(H)}&=S_{L,H}P,\\
 P S_{A(L),A(H)}P^\top&=S_{L,H}.
 \end{aligned}
\]
There is **no delay factor** in the last equation. It cancels between source and target. These equalities therefore include the leading map at \(t=0\).

In particular fix **any** \(n\times n\) table of nonnegative integers \(d_{ij}\le N\) with zero diagonal and the directed triangle inequality. Put
\[
 L_i=\prod_a X^{d_{ia}}R,\qquad U_i=A(L_i).
\]
To put \(X^mL_j\) inside \(L_i\) requires \(m+d_{ja}\ge d_{ia}\) for every \(a\). The triangle inequality gives sufficiency of \(m=d_{ij}\), and \(a=j\) forces necessity. Hence \(d(U_i,U_j)=d_{ij}\). All \(U_i\) agree in every experiment on at most \(k\) sites. The same \(P\) even works for **all possible tables**. At a fixed \(N\) the partial record is independent of the table. Repeated laws are allowed when two labels have zero distance in both directions.

The resulting block maps represent the [Gibbs mirror product](../Thermofield/JointThermalResponses.md) faithfully for all real scales including zero. Thus the partial record alone imposes no constraint beyond the directed distance axioms and the chosen upper bound on this class of products. The indices of the product label **different full laws**. They are not the sites being deleted.

[ContactTransitions](../../HilbertMetric/Kernels/ContactTransitions.lean) `isometry`, `transitions`, `compressed_transition` and [HiddenDistances](../../HilbertMetric/Kernels/HiddenDistances.lean) `Box.realized`, `Contact.tables`, `Contact.hidden_product`.

## Precedents and the boundary of the claim

The interpolation step is the familiar evaluation-code construction. Quotients of nested codes and information on subsets have a long history, including [relative generalized Hamming weights](https://www.rmatsumoto.org/repository/e95-a_11_2067.pdf). The present record is an exact image of a linear space over the reals, with no probability distribution on its elements. The algebra step uses a square-zero ideal. Classification of embedded subalgebras of products with a prescribed conductor belongs to the theory of [curve singularities and territories](https://arxiv.org/abs/2604.03930). The embedding of a distance table by its columns also appears directly in [MirrorLimit](../Thermofield/MirrorLimit.lean).

The synthesis to evaluate for novelty is the **simultaneous** interval, sharp site count, orthogonal recovery of the reciprocal metric and preservation of the whole family of transition operators with one fixed calibration. These theorems use a choice of ambient apparatus. They do not say that any specific physical system possesses these hidden degrees of freedom.
