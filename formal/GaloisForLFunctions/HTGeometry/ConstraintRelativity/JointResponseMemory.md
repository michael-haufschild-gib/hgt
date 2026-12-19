# Missing readings as a physical state

[Overview](JointResponse.md) · [The frame](JointResponseFrames.md) · [The triangle](JointResponseTriangles.md) · [Three branches](JointResponseBranches.md)

A law \(L\) specifies the polynomial signals one source can supply. What can be learned from the signals it **cannot** supply? Their classes modulo \(L\) form a state space. Its advance is multiplication by \(X\). Its input is the insertion of a constant signal. The law gives a reversible linear experiment on this space. The experiment returns the same frame that measures the cost of a signal.

There are two different counts. One counts the states forced by the measurements. The other measures how many state directions are still free when fitting the update. They can move in opposite directions.

## A reversible device from a law

Let \(V=\mathbb R^I\) for finitely many sites, \(B=V[X]\), and \(X^N B\subseteq L\subseteq B\) an \(\mathbb R[X]\)-submodule. Write
\[
 Q=B/L,\qquad T[v]=[Xv],\qquad E a=[a],\qquad T^N=0.
\]
This works for linear families. Multiplication of two admissible signals is an additional property.

To store \(v\), take the orthogonal projection \(P\) onto \(L(0)\). Store \(w=(I-P)v(0)\). The rest has the form
\[
 v-w=(P+X(I-P))v'.
\]
Repeat with \(v'\) in the next [layer of the frame](JointResponseFrames.md). Vanishing of all stored vectors is exactly membership in \(L\). The sum of the inner products of corresponding stored vectors defines a positive definite form \(g\) on \(Q\).

Send an input \(a\) down the layers. At each layer retain \((I-P)a\) as the next stored value and pass \(w+Pa\) to the next layer. This exchanges two orthogonal components. The process defines
\[
 \mathcal U(x,a)=(Tx+Ea,Cx+Da),\qquad
 \mathcal U:Q\oplus V\longrightarrow Q\oplus V.
\]
It is a bijection preserving \(g\oplus\langle\, ,\,\rangle_V\). Equality of the next \(N\) outputs on zero input means equality of initial states. The update is reversible even though the unforced state advance \(T\) dies in \(N\) steps. The output carries away what \(T\) forgets.

[LayerHistory](../../HilbertMetric/Kernels/LayerHistory.lean) `store_reduce` · [LayerExchange](../../HilbertMetric/Kernels/LayerExchange.lean) `split_pass` · [HistoryOutput](../../HilbertMetric/Kernels/HistoryOutput.lean) `balance` · [StateGeometry](../../HilbertMetric/Kernels/StateGeometry.lean) `scalar_definite` · [StateEvolution](../../HilbertMetric/Kernels/StateEvolution.lean) `tick_mk` · [ReversibleState](../../HilbertMetric/Kernels/ReversibleState.lean) `conserves`, `reversible`, `observable`

## What is measured

Feed back the next state multiplied by a real setting \(t\). The state response is \(R_t a=(I-tT)^{-1}Ea\). This inverse is a finite sum for every real \(t\). The frame \(Y=Y_L\) satisfies
\[
 \boxed{\quad \mathcal U(tR_ta,a)=(R_ta,Y(t)^\top a).\quad}
\]
Keep the input and output coordinates fixed across settings. Taking an inner product gives
\[
 (1-st)g(R_s a,R_t b)=a^\top (I-Y(s)Y(t)^\top)b .
\]
Call a finite set \(S\) admissible when \(st\ne1\) for all \(s,t\in S\), including \(s=t\). In particular any finite subset of \((-1,1)\) works. Measure the matrix with blocks
\[
 H_{st}=\frac{I-Y(s)Y(t)^\top}{1-st}\qquad(s,t\in S).
\]
It is the Gram matrix of the sampled state vectors in the coordinate inputs. These experiments measure **full labelled responses**. Separate uncalibrated measurements of \(Y(t)Y(t)^\top\) do not supply the cross terms in this formula.

[FramePulse](../../HilbertMetric/Kernels/FramePulse.lean) `transfer` · [StateKernel](../../HilbertMetric/Kernels/StateKernel.lean) `state_kernel`, `measured_pair` · [StateDimension](../../HilbertMetric/Kernels/StateDimension.lean) `samples_gram`

## Every distinct setting counts

Put \(U=E(V)\), \(K_0=0\), \(K_{m+1}=U+TK_m\). Write \(r_m=\dim K_m\), and let \(\ell\) be the first \(m\) with \(K_m=Q\). Then \(\ell\le N\). For **any** admissible \(S\) of size \(m\),
\[
 \boxed{\quad \operatorname{rank}H_S=r_m.\quad}
\]
In particular the first repeated rank certifies full size, even if that size was unknown.

Here is the mechanism. Write \(J(S)=\sum_{s\in S} R_s(V)\). For \(t\notin S\) the invertible map \(P_t=I-tT\) satisfies
\[
 P_tJ(S\cup\{t\})=U+TJ(S).
\]
Indeed \(P_tR_t=E\) and \(P_tR_s=E+(s-t)TR_s\). Multiplying all these factors carries \(J(S)\) onto \(K_m\). Reachability stops growing only when it is all of \(Q\).

One more count is decisive. For \(m>0\) the vectors **fed into** the update, \((sR_s a,a)\), span a space of dimension \(\dim V+r_{m-1}\). Fix \(t\in S\). The injective map \((x,a)\mapsto(P_t x-tEa,a)\) sends them to \(((s-t)R_s a,a)\). The vectors for \(s=t\) already supply all of the second summand.

[AddFeedback](../../HilbertMetric/Kernels/AddFeedback.lean) `insert_seen` · [FeedbackSpan](../../HilbertMetric/Kernels/FeedbackSpan.lean) `transport` · [ControlIndex](../../HilbertMetric/Kernels/ControlIndex.lean) `stable_iff` · [MeasuredRanks](../../HilbertMetric/Kernels/MeasuredRanks.lean) `rank_controls`, `plateau` · [IncomingTrial](../../HilbertMetric/Kernels/IncomingTrial.lean) `remove_span` · [FreePortCount](../../HilbertMetric/Kernels/FreePortCount.lean) `trials_size`

## All smallest realizations

Allow **any** real linear update \(W\) on a state space \(M\) with the same input and output coordinates. Require preservation of a positive definite inner product on \(M\) plus the usual input inner product. To fit the measurements, for each \(s\in S\) and \(a\in V\) require some state \(y\) such that
\[
 W(sy,a)=(y,Y(s)^\top a).
\]
No degree bound, shift model or triangle parametrization is imposed on \(W\). Identify two devices only by an isometry on states intertwining the updates and leaving the input and output labels fixed.

**Minimum size.** The smallest possible state dimension is \(r_m\). Any two matching state records have precisely the measured pairings. Hence every fit contains an isometric copy of \(J(S)\). On \(J(S)\oplus V\) the measured instructions specify an isometry of one subspace onto another. It extends to a full orthogonal update in this same space.

**All choices at that size.** In the measured coordinates on \(J(S)\) each equivalence class has exactly one representative. Once one completion has been chosen, the others correspond bijectively to the isometries of the orthogonal complement of the prescribed inputs. For \(m>0\) this complement has dimension
\[
 \boxed{\quad d_m=r_m-r_{m-1}=\operatorname{rank}H_S-\operatorname{rank}H_{S\setminus\{t\}}\quad(t\in S).\quad}
\]
The choices thus form a space with a free transitive action of \(O(d_m)\). A basis identifies that group with the usual orthogonal matrices. For \(d_m=0\) there is one choice. For \(d_m=1\) there are two. For \(d_m\ge2\) reflections alone give a real line's worth of pairwise inequivalent choices.

**Continuation.** Compare each least device with the actual response at any one fresh admissible setting.

| Number of settings \(m>0\) | Size of least fitting device | Choices fitting the additional true measurement |
|---|---|---|
| \(m<\ell\) | below full | none |
| \(m=\ell\) | full, at least two choices | exactly one |
| \(m>\ell\) | full, unique | that unique choice |

A least device passing one further test matches **every** setting, including those outside the original interval. It is an isometric realization of the original update. For \(m>\ell\) every fit, even on a larger state space, contains a copy of the original experiment intertwining the update. The bound concerns recognition among conservative devices. Knowledge of a special family in advance can make much less data sufficient.

[MeasuredEmbedding](../../HilbertMetric/Kernels/MeasuredEmbedding.lean) `Matches` · [MinimalInterpolation](../../HilbertMetric/Kernels/MinimalInterpolation.lean) `rank_floor`, `rank_attained` · [UniqueMinimalClasses](../../HilbertMetric/Kernels/UniqueMinimalClasses.lean) `minimal_unique`, `distinct_classes` · [SpaceOfUpdates](../../HilbertMetric/Kernels/SpaceOfUpdates.lean) `possibilities` · [LastRankIncrease](../../HilbertMetric/Kernels/LastRankIncrease.lean) `measured_freedom` · [NumberOfUpdates](../../HilbertMetric/Kernels/NumberOfUpdates.lean) `two_updates`, `different_updates` · [ExtendibleUpdate](../../HilbertMetric/Kernels/ExtendibleUpdate.lean) `extra_iff`, `extension_test` · [SharpRecognition](../../HilbertMetric/Kernels/SharpRecognition.lean) `identify_at_index` · [SharpExperiment](../../HilbertMetric/Kernels/SharpExperiment.lean) `all_continue`, `sharp_recognition`

## An experiment in six dimensions

For the [three-site law](JointResponseBranches.md#geometry), write \(r\) for the tilt. Set \(d=x_1-x_0\), \(c=x_2-2x_1+x_0\). Use subscripts for polynomial coefficients. The state coordinates are
\[
 A=(d_0,c_0),\qquad B'=(d_1,c_1),\qquad C'=(c_2,c_3-rd_2).
\]
Within these pairs use positions 1 and 2. Then
\[
 T_r(A,B',C')=(0,A,(B'_2,C'_1-rB'_1)),\qquad
 E_r a=((a_1-a_0,a_2-2a_1+a_0),0,0).
\]
The **unmarked advances are all linearly conjugate**. The shear adding \(sA_1\) to \(B'_2\) and \(sB'_1\) to \(C'_1\) intertwines \(T_r\) and \(T_{r+s}\). There is no linear intertwiner at all preserving the labelled inputs for different tilts. Indeed
\[
 \boxed{\quad T_r^2 E_r(0,1,2)+uT_r^3 E_r(0,0,1)=0
                 \quad\Longleftrightarrow\quad u=r.\quad}
\]
Precisely that signal \(X^2(0,1,2)+uX^3(0,0,1)\) preserves determinant order twelve when adjoined as a channel.

| Tilt | Measured ranks at \(m=0,1,2,3,4,5\) | Least updates at 3 | At 4 | At 5 |
|---|---|---|---|---|
| \(r=0\) | \(0,2,4,5,6,6\) | two, neither continues | two, one continues | one |
| \(r\ne0\) | \(0,2,4,6,6,6\) | parametrized by \(O(2)\), one continues | one | one |

Thus at three settings the system that reveals **more** state also admits **more** inequivalent least updates. At four settings the dimensions coincide and the ambiguity has reversed. In this family existence of one global polynomial generator is equivalent to rank five at three settings, to failure of every smallest three-setting device on a fourth, and to having two smallest devices at four settings. These are statements about different experiments on the same law. When the triangle family is known in advance, a single shape measurement at an unknown interior scale already identifies its parameters.

[TriangleStates](../../HilbertMetric/Kernels/TriangleStates.lean) `stored_iff` · [TriangleDynamics](../../HilbertMetric/Kernels/TriangleDynamics.lean) `chart_bijective`, `chart_step` · [MarkedAdvance](../../HilbertMetric/Kernels/MarkedAdvance.lean) `conjugate_advance`, `marked`, `marked_class` · [TriangleRanks](../../HilbertMetric/Kernels/TriangleRanks.lean) `third_rank` · [TriangleExperiment](../../HilbertMetric/Kernels/TriangleExperiment.lean) `count`, `rank_three`, `unique_four` · [TriangleCompletions](../../HilbertMetric/Kernels/TriangleCompletions.lean) `family_at_three`, `one_extends`, `none_extend` · [TriangleCorrespondence](TriangleCorrespondence.lean) `response_preserves_order`, `generator_from_rank`, `generator_from_updates`, `generator_from_continuation`

## Prior work and scope

Minimal unitary realizations of lossless rational transfer functions are classical, as are their [state-space parametrizations](https://www-sop.inria.fr/members/Martine.Olivi/Papiers/LFT.pdf#page=6). The measured matrix is a finite version of a [de Branges–Rovnyak kernel](https://arxiv.org/abs/math/0610638). Extending a partially specified isometry is a standard method of [Nevanlinna–Pick interpolation](https://nyjm.albany.edu/j/2005/11-13p.pdf#page=27). The spaces obtained by applying resolvents to inputs are [rational Krylov spaces](https://arpi.unipi.it/retrieve/e0d6c92d-6716-fcf8-e053-d805fe0aa794/KrylovJacobi-revised.pdf#page=5).

The connection here starts from a **specified quotient by admissible readings**. It gives its canonical frame, all minimum devices for any admissible finite record, and the exact continuation count. In the three-branch family these computations read a coefficient of the gluing law independently of the algebraic and volume tests. No priority claim for the realization or interpolation methods is implied.
