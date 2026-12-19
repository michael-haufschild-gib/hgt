# Union-closed tables

Frankl’s question asks whether every finite union-closed table \(C\) with a nonempty row has some column \(j\) with \(2f(j)\ge |C|\), where \(f(j)\) counts rows containing \(j\). **The general case remains unresolved here.** These are Lean results for explicit classes and restrictions on any counterexample. The local research corpus supplied the distinction theorems. No literature priority claim is intended.

## A row bound for any failure

Adjoin the empty row. If all columns remain below half, [some least principal restriction](PrincipalRestriction.lean) has that property and contains a nonempty row. A principal restriction retains all rows contained in a chosen row. Inside it let \(N\) count rows, \(n\) distinct nonzero column profiles, and \(M\) the maximum frequency. [The strict bound](Boundary.lean) gives

\[
3M\ge N+2n,\qquad N\ge 4n+3(N-2M)\ge4n+3.
\]

Thus the conjectured conclusion holds when every nontrivial principal restriction has at most \(4n+2\) rows using its **own** profile count. The proof needs the bound on restrictions, since different columns may coincide there.

Delete a most frequent column by fixing it absent. Choose a winner in the remaining rows with largest original frequency. Each column is determined by its [largest negative row](MaximalNegatives.lean). A violation would leave only such rows and the top in the 11 class. Then [rectangles of opposite pairs](ProfilePacking.lean) indexed by minimal negative profiles are disjoint. The [area bound](RectanglePacking.lean) would leave [a single containment test](SingleProfile.lean) to distinguish [at least three rows](RemainingTests.lean).

## Transpose the generators

Write \(G_r\) for the generators and \(H_x=\{r:x\in G_r\}\). A row \(S\) determines the set of generators that do not fit inside it. The same operation for the transpose recovers \(S\). [GeneratorDuality](GeneratorDuality.lean) exchanges the two union families, including the empty unions, and sends the negatives at \(x\) exactly onto the rows containing \(H_x\).

* When labels are columns, fix \(j\) with \(H_j\ne\varnothing\). It suffices to generate just the rows missing \(j\), and to have \(H_j\cup H_x\in C\) for every \(x\). Then \(j\) or **every** member of \(H_j\) is abundant. [LocalTranspose](LocalTranspose.lean) also counts lost images against unused positives.
* For symmetric incidence every edge has an abundant endpoint. At a looped vertex equality means the neighbourhood is a clique. With loops everywhere all columns tie exactly when incidence is an equivalence relation. See [SymmetricIncidence](SymmetricIncidence.lean).
* Take all unions of translates of any nonempty pattern \(P\) in a finite abelian group. **Every** column is abundant. Equality at one column is equivalent to \(P\) being a coset of a subgroup. If nonzero ordered differences are unique, then \(2f(j)-|C|\ge 2^{|P|-1}-1\). [TranslatedPatterns](TranslatedPatterns.lean) centres the incidence table at any prescribed column. [PrivateGenerators](PrivateGenerators.lean) counts distinct excess rows using private entries.

## Condition on negative answers

Intersect rows answering 01 with rows answering 10 at a pair of columns. Form each intersection’s core by uniting all rows it contains. The loss is the number of distinct intersections minus the number of distinct cores. It cannot increase when another column is fixed absent. With the empty row present, if both columns occur at most half the time, making one of them exceed half by \(r\) votes after fixing the other absent costs **more than twice** \(r\) plus its former shortfall. This follows from [Daykin’s inequality on opposite answers](OppositeIntersections.lean) and [the four cell counts](Conditioning.lean).

On an inclusion-minimal set meeting every nonempty row, loss at most two on each pair forces either strict abundance or [exactly one row per pattern](ThinTransversals.lean). Under weak frequencies, lift the reconstruction after a negative answer by uniting each negative row with a private witness. [Adjoining the empty row](TransversalDichotomy.lean) leaves all losses unchanged.

**Two is sharp for a designated transversal.** Take two copies of a k-set. Include the empty row, every nonempty front subset with the full back, and each front singleton with its own back position removed. The front is minimal. Every distinct front pair [loses exactly three intersections](ThreeLossBound.lean). Each front column [falls short by k−2 votes](ThreeLoss.lean) when k ≥ 3. Every back column is abundant in that case.

**One pair must defeat several tests.** In the least failing restriction, take any minimal nonempty row \(K\) and any \(x\in K\). Fixing \(x\) absent makes some \(y\) abundant. For that pair, [the intersection loss is at least two](DoubleCollision.lean). [Adjoining \(K\) to the 01 rows](AtomCollisions.lean) loses at least the number of distinct profiles on \(K\), itself at least three. A loss counts inputs minus distinct outputs.

Let each row [report which selected legal rows it contains](DualLoss.lean), separating the 01 rows and 10 rows separately. Label each opposite union by the union of its reports. Forgetting those labels [loses at least two distinctions](AtomicReports.lean), at least three when \(y\notin K\). [All three obstructions](RowBarrier.lean) persist in the original table, for every such choice of tests. The supplied generators always separate.

## Two further tests

**Circular order.** In each exterior fibre of a nonempty row \(K\), order its \(k\) columns cyclically. Pair a marked no to the next yes by filling the intervening arc. [Reversal](CircularIntervals.lean) gives the [exact boundary balance](IncidenceBalance.lean). [Minimal forbidden observations](ForbiddenInsertions.lean) recover the blocked triples where 001 cannot change to 011. If all columns of \(K\) are below half, one fibre blocks every circle and contains at least \((k-1)(k-2)\) such triples. The global number must be [strictly larger](StrictBound.lean). This uses [successive column removals](Peeling.lean) to rule out global equality in the [local covering bound](CountingObstructions.lean).

**Union probes.** At \(i\) cancel rows differing only at \(i\), leaving negatives \(A\) and positives \(B\). For a positive probe \(K\), retain outputs \(S\cup K\in B\). If \(i\) is rare, some nonempty \(U\subseteq A\) of size at most \(|B|+1\) has even counts at every retained output of every probe. [UnionParity](UnionParity.lean) proves this conveys exactly the parity information of containment in the rows of \(B\). Union closure makes erasure propagate upward between realized outputs. [ShortProbe](ShortProbe.lean) finds one input whose active probes have a logarithmic transversal.

[Minimal detection](../MinimalDetection.lean) and [occupied histories](../OccupiedHistories.lean) give a common set of questions on which [every disjoint probe preserves every pattern through erasure](SurvivingPatterns.lean). At first detectable order \(d\), either \(2|U|\ge 3\cdot2^d\) or \(U\) is an [affine cube](AffineUnions.lean) of size \(2^d\). Then each probe retaining even one output contains a single nonzero toggle pairing **all** inputs. [GapApplication](GapApplication.lean) gives the resulting test.

## Checks of scope

The following finite comparisons used direct enumeration, separate from the Lean proofs. Numbers denote bit masks, with union given by bitwise OR.

* The 113 unions of cyclic translates of \(\{0,1,3\}\) modulo nine have frequency 75 at every column. Every nonempty row has a fibre blocking every circle. At mask 1 the unpaired input 124 has no retained output. The translate theorem still applies.
* In \(C=\{0,22,23,76,93,94,95,112,118,119,124,125,126,127,243,246,247,253,254,255\}\), at mask 1 the only nonempty retained fibres are \(\{0,76\},\{0,112\},\{0,76,112\}\). None is a singleton. Their parities determine every input bit, proving abundance at this column. Its frequency is 10.
* For \(\{0,5,10,13,14,15\}\), masks 1 and 2 both tie. Fixing mask 1 absent makes mask 2 occur twice in three rows. Four opposite intersections have a single core. Thus loss three already permits the strict rise.
