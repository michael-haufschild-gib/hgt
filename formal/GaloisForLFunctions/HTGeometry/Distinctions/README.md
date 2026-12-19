# The geometry of distinctions

**What can move if all we know is which yes/no questions can be asked?**

Write down a set \(X\) of items and a family \(H\subseteq\mathcal P(X)\) of unnamed tests. A test lists the items that answer yes. There are no designated partners, preferred observations, directions of motion, measures or parameters of time. Mathematically this input is a hypergraph. The distinctive question is which families determine their own logic and laws of change.

## A starting point with no list of questions

An experiment takes a set of items, possibly with some marked reference answers mixed in. Keep **one record of a collection of experiments**. Use only equality of records. No ordering of records or readings is required.

A proposed reading assigns one answer to each item. It reports the set of answers present in an experiment, including the marked answers. Retain it if any two equally recorded collections give it the same set of reports. This test has a precise inverse. Whenever the record came from keeping the separate sets of reports of some readings, [exactly those readings survive](TheSingleReading.lean), with duplicates removed. For arbitrary records [recoding](OneAnonymousRecording.lean) this way gives a criterion for such an origin.

There is a shorter input for representable records. For each collection list the individual experiments whose addition leaves the record unchanged. These lists give [a closure operator](OneClosure.lean). Two collections agree exactly when they have the same closure.

### Where agreement and composition enter

Allow an item any set of outputs, even none. A sample takes the union of possible outputs and keeps its reference values. A proposal is admissible if equally recorded collections stay equal. A result of two stages is any proposal producing exactly the same observations on every collection as those stages in succession.

For a representable record the following are [equivalent](DetectingAnIdleAction.lean).

1. No other proposal looks like doing nothing.
2. Each allowed proposal has exactly one output per input.
3. Any two allowed proposals in a specified order have exactly one result.

For a nonempty domain the test is that there is at least one reading and the readings separate items. Two indistinguishable items let one [add the other as a possible output](FirstCorrespondences.lean) without detection. After separation, actions on items can be read in the opposite direction as [substitutions of readings](SubstitutingReadings.lean).

Now order changes by inclusion of the sets of inputs they disturb. Ask when the minimal nonempty ones are exactly the changes exchanging two distinct readings, with all exchanges present. [The general criterion](ExchangeOnAnyScale.lean) requires the separation test above and three properties of the table of answers. Its rows are items and its columns are readings.

* Permuting any two columns gives rows already in the table.
* Copying one column onto a different one always produces some absent row.
* For two different unordered pairs of columns, neither set of rows distinguishing the pair contains the other.

Why the last two? A one-way copy disturbs exactly the same inputs as a swap. If one disagreement set contains a different pair's, the combined action can fit inside one of the two sets too. Conversely every substituted reading gives a lower bound on the affected inputs. With incomparable bounds, only [four substitutions](FourSubstitutions.lean) fit inside any one bound. These are doing nothing, exchanging and copying in either direction.

[Reversal and compatibility](ReversalOfAProposal.lean) now follow. Repeating any first change undoes it. Two distinct first changes have a common result for both orders precisely when no reading changes in both. Disturbed **items** can overlap.

With at least two columns, [these tests reduce to multiplicities](AnyNumberOfAnswers.lean). On a finite table check that rows are distinct and all rearrangements of each observed row occur. Some absent row must use only values present together in one row. From three columns on there must be a nonconstant row with a repeated value. With exactly four columns there must be a row in which two values coincide and the remaining two differ. For [infinitely many columns](ExchangeByMultiplicity.lean), test rearrangements inside every finite region, fixing the exterior. Require an absent rearrangement allowing changes of counts but no new value in one such region. The same short patterns work.

### Why two answer values are special

Discard even the requirement that a report be the union of the item answers. Require only respect for equality of recordings and exact reporting of sets of reference answers alone. Such a response is one fixed original reading exactly when adding references to a single item never removes its initial answer. This is [automatic in every family](ForcingTwoAnswers.lean) exactly when there are at most two answers, the domain is empty or there is at most one reading.

For larger answer scales, the [general classification](AllCalibratedResponses.lean) assigns to each reading the reports it can certify throughout the corresponding class of samples. Different certified answers may never occur on intersecting classes. The classes must cover all samples. Taking all certificates consistent with these choices gives a unique presentation. Varying the references for one item gives a [partition of a cube into stars](EveryStarPartition.lean).

With two readings, join the two answers of each item by an undirected edge. Distance counts edges. On sets of answers use Hausdorff distance, allowing infinity. An available response is [a choice of one of the readings](TwoReadings.lean) on each class of sets at finite distance. Two choices differ observably only on classes containing disagreement. For distinct readings this gives three sharp tests.

* [Connectedness](ConnectedAnswers.lean) forces one fixed reading to suffice on all finite samples.
* [A finite cover by balls of bounded radius](WhenFiniteTestsDetermine.lean) makes agreement on finite samples determine the whole response.
* [Bounded diameter](UniformDiameter.lean) forces one reading to suffice everywhere.

Reading \(n\) or \(n+1\) on the natural numbers gives a connected graph of unbounded diameter. [Use the first on bounded reports and the second otherwise](ConnectedButUnbounded.lean). Every finite sample agrees with the first reading, yet the set of all items distinguishes them.

## What follows from absolutely any family

A change is any function \(f:X\to X\) such that the pullback \(f^{-1}D\) of every available test \(D\) is again available. In words, for each possible question about the result some question about the input gives the same answer. This is a choice of what counts as an admissible change. Neither a list of changes nor an inverse is an input.

A first change moves an inclusion-minimal nonempty set \(S\) of items. Consider *all* changes fixing the exterior of \(S\), including the identity. This is where the algebra is determined.

* **Composition.** The family separates the items exactly when two stages of answers determine a [unique outcome for every two changes](WhenCompositionIsForced.lean). That outcome acts by function composition. If items have identical profiles there is already an invisible first change. It sends one of them to the other while fixing everything else.
* **Reversibility.** All nonidentity changes on \(S\) move all of \(S\). Hence if a sequence brings even one item of \(S\) back to itself, the sequence acts as the identity everywhere. In particular [return of one item](ActionAtAMinimalSupport.lean) by another allowed change implies a two-sided inverse.
* **Order and direction.** To each item assign the set of items of \(S\) still reachable from it. The sets [shrink under every change](FutureOfOneItem.lean). Equal reachable sets inside \(S\) mean that exactly one reversible change carries the first item to the second. An irreversible change strictly shrinks every such set. For finite \(S\) a sequence containing [at least \(|S|\) irreversible steps](StrictTimeFromIrreversibility.lean) takes everything outside \(S\). This gives an ordering of events without specifying elapsed time.
* **Classification.** A nontrivial monoid is the full collection of changes on one minimal moved set in some separating table exactly when
  \[
       a\ne 1,\quad ab=b \quad\Longrightarrow\quad cb=b\ \text{for all }c.
  \]
  Indeed the image of \(b\) then lies entirely outside \(S\). Conversely [left multiplication and unary encoding](TheAlgebraOfOneSite.lean) realize every such monoid. The encoding uses reference items. They are fixed automatically when comparing smaller moved sets. It does not claim that all changes of the entire table fix the references.

Thus **every nontrivial group occurs**. More strongly, on a chosen family of self-inverse first movements of the very same support, the pattern of which two can be performed in either order can be [any symmetric reflexive relation](CompatibilityOnOneSupport.lean). Finite patterns have finite models. Separation and minimality alone cannot explain why the pattern sometimes takes the form of disjoint pairs.

### How much can one question reveal?

Given transformations \(M\), let \(C(M)\) consist of every function \(f\) such that, for each question \(D\), some \(g\in M\) gives the same answer as \(f\) on **all** inputs. Different questions may use different \(g\). With only fixed reference items added, a given transformation monoid is the entire algebra on the prescribed items [exactly when](WhichActionsAreUnary.lean) \(C(M)=M\). When the image of one item identifies the transformation, [two copies](WhyTwoCopiesSuffice.lean) always suffice. The two copies let a single question test two images independently.

For a group, the moving items fall into orbits. In each orbit exactly one group element carries a given item to any specified item. A single such orbit suffices to realize every nontrivial group except [the cyclic groups of orders 3, 4 and 5](ThreeExceptionalGroups.lean). These require [exactly two](OneOrbitOrTwo.lean).

For example, on a pentagon any yes/no test picks out at most two vertices or is the complement of such a choice. Reflection on each of these sets individually gives a rotated copy. Although the rotation may depend on the set, a family closed under all rotations must accept the reflection too. Conversely if an extra permutation survives all questions in any regular group action, normalize it to fix the identity. [Two-element subsets](TranslatedQuestions.lean) force it to fix or invert each element. If it moves \(a\), [three-element subsets](AGroupOfAtMostFive.lean) force every element to lie among \(1,a,a^{-1},a^2,a^{-2}\).

## A test using only the numbers of yes answers

There is a full classification for **any finite family of at least two distinct questions**, with no prior logic. A row is the set of questions a given item answers yes. An exchange of questions means the new answer to each is the old answer to the other, with every other answer unchanged.

[The count theorem](ExchangeFromCounts.lean) says the following two descriptions are equivalent.

* Every exchange is possible and the first changes of items are precisely these exchanges.
* No row repeats. Whenever a row occurs, **all rows of that size** occur. At least one possible row is missing. With four questions there must also be a row with one or three yes answers.

Once distinctness has been checked, count the rows of each size \(k\). On \(n\) questions each count must be zero or \(\binom{n}{k}\). This test uses only the recorded data.

Why these conditions?

1. A function on items passes the test exactly when its answers come from a [substitution of questions](RawProfiles.lean). A substitution can repeat or omit a question. Because the rows are distinct, each valid substitution determines exactly one function.
2. Whole layers allow arbitrary swaps. Any change which reads question \(j\) in place of \(i\) has to move every item that distinguishes them. Their swap moves exactly these items. All the swaps are [minimal by inclusion](OtherFirstMovements.lean).
3. A one-way copy would move precisely the same items. Under symmetry one copy permits every copy. On a finite table [this fills the entire cube](MatchingFinitePatterns.lean). At four questions, if all rows have even size, swapping two disjoint pairs at once is still a first movement. [These are the only obstructions](ExchangeFromProfiles.lean), with the [four-question exception](SplitParity.lean) detected by one odd row.
4. Each first change reverses itself. For two distinct first changes, [the two orders give the same result](OrderOfTwoExchanges.lean) exactly when they change disjoint sets of questions. Their moved items can overlap.

For example, keep the six rows of size two among four questions. Interchanging the first two questions moves exactly the four rows on which they differ. Interchanging the last two moves exactly the same four rows. Doing both together still moves just those four. Add all four one-yes rows. Those rows distinguish the two movements, and only single swaps are first.

### What larger changes remain?

Keep distinct rows, distinct columns and all swaps. For infinite tables also require closedness. This means a proposed row belongs to the table if every finite part of it can be matched. The condition is automatic for finite tables.

* Every [injective substitution](InjectionsOnQuestions.lean) works, since every finite part can be realized by swaps. Reversible changes correspond exactly to bijective substitutions.
* **Every noninjective substitution works precisely when every union of its fibres is a row.** A collision gives two representatives for one image question. It then implements [any copy on a finite part of the image](CopyingInsideTheImage.lean). The image questions can therefore have [any pattern of answers](EveryUnionOfFibres.lean). On a finite table the test only asks if all subset sums of the fibre sizes are recorded sizes.
* [Every change is reversible](GlobalReversibility.lean) exactly when the questions are finite in number and one of the two constant rows is missing. If both occur, reading the same question everywhere works. On infinitely many questions even an injective shift can omit one question.
* If some row is missing, a noninjective substitution has [finite image](InfiniteImages.lean). On \(n\) questions the number \(r\) of different questions it uses satisfies [\(2r\le n\)](HalfRank.lean). At equality either [every group has two members or one group has \(r+1\) and the others have one](TwoShapesAtEquality.lean).

There are two ways to ask how small a change is. Minimize the items it moves or minimize the questions it changes. When the first test gives exactly the exchanges, [the second agrees](WhenTheTwoTestsAgree.lean) with just two exceptions. Both constant rows must be present and either there are three questions, or there are four with a nonconstant row and its complement. In the three-question case, reading the same question everywhere changes just two questions. In the four-question case, copy one representative throughout each side of the indicated division of the questions.

### Infinite tables

On infinitely many distinct questions, closedness and pure exchange together have an [exact description](InfiniteTables.lean). No row repeats and two unique finite cutoffs \(b,c\) determine every recorded row. Keep **all rows with fewer than \(b\) yes answers or fewer than \(c\) no answers**, and no others. A cutoff of zero allows none at that end. To see the bound, pick a missing row. Some finite part cannot be matched. A recorded row with enough yes and no answers would [match it by finitely many swaps](FittingAnswers.lean).

The entire set of laws of change also has a [two-case description](InjectionsOrConcentration.lean). Either the substitution is injective or it repeats one question everywhere except at fewer than \(\min(b,c)\) positions. Every nonempty set of at most \(\min(b,c)\) questions is possible as the [image of a substitution with a collision](SharpInfiniteRanks.lean).

## When the questions recover a logic as well

Suppose that for every available test \(D\), asking \(D\) after a function \(f\) gives the same answers as asking some available test before it. In symbols,

\[
                 D\in H \quad\Longrightarrow\quad f^{-1}(D)\in H .
\]

The inverse-image notation applies to **any function**. It allows many items to have the same image. For the families recognized below, the following conclusions hold.

1. **Every such function has an inverse.** The inverse satisfies the same test. This works even between different systems and without finiteness or atoms. See [inversion](InversionFromTests.lean) and [the argument](AutomaticReversibility.lean).
2. **The smallest changes are exchanges.** Compare the sets of items moved by nonidentity functions satisfying the test. Keep every inclusion-minimal such set. The [same comparison](ComparingMovements.lean) can be made with the sets of tests whose answers change. Each first movement undoes itself. Among all the items it moves, exactly two have maximal patterns of yes answers. It exchanges those two and its action everywhere else is forced.
3. **The smallest tests are the same objects.** They are exactly all two-element sets of distinct maximal profiles. Each selects [one first movement](MotionAtEveryPair.lean). One can also characterize it by requiring that every test constant on that set keep its answers. The identity and that exchange are the [only two local functions](ForcedLocalMotion.lean).
4. **Successive answers determine the operation.** Require an outcome \(r\) to give exactly the two-stage answers \(r^{-1}D=g^{-1}(f^{-1}D)\) on the available tests. Those answers determine a unique admissible function. For distinct first movements a single outcome works for both orders **if and only if the two sets of moved maximal profiles are disjoint**. This is compatibility. See [exchange, arity, composition and compatibility](ExchangeFromPredicates.lean).
5. **There is a boundary to the discrete picture.** A change contains a first movement below it exactly when it moves a maximal profile. In particular an atomless system has no first movements. Every nonidentity change still [contains an involution](LocalInvolution.lean) that leaves all previously fixed answers fixed. [The exact criterion](FirstChangesBelow.lean) for every movement to contain an elementary one is that the action on atoms be faithful.

The input includes the family of questions. The chosen standard for an admissible function is preservation of what can be asked. The chosen standard for a first movement is minimality by inclusion. Neither a particular change nor the time at which it occurs follows from these data.

## A four-alternative example

Imagine that the items are the six two-element and the four three-element subsets of \(\{A,B,C,D\}\). For each item \(S\) include the test which says yes on \(T\) when \(S\cup T\) is everything and \(S\cap T\) is nonempty. Then discard the names of the four alternatives, the contents of the items and which item supplied which test.

The smallest tests still have two members each. For example one of them lists the item missing A and the item missing B. The exchange they determine also interchanges AC with BC and AD with BD. It fixes AB and CD. Thus **two refers to the maximal items affected**, even when many other items move. The exchange involving C and D can be applied in either order with this one. The exchange involving B and C cannot. The three changes involving AB, BC and AC have no commonly moved maximal item, though every two of them do.

## Why should the first change be reversible?

In an atomic logic with at least three alternatives we can strip the family down much further. Keep one question for each indivisible alternative, asking which items include it. Erase the names. This is the [unique least family](LeastQuestionSet.lean) among the available observations recovering the order by inclusion of affirmative profiles. For the four-alternative example only four questions remain.

Here is a [test on the raw data](RecognizingTheLeastFamily.lean) for this second presentation. Check the profile order as before. For every maximal profile collect the items whose yes answers are **not** contained in it. Require those collections to be exactly the given questions. No grouping of questions into pairs appears in the check.

1. Every maximal profile answers no to just one question. Every item answers no to at least one. Therefore every question must occur as a [pullback](QuestionPullbacks.lean). Otherwise the item saying no to that question alone would be sent to something saying yes to everything.
2. A change to only one question is impossible. Its old answer would have no source. If exactly two change, they have to [exchange answers](ExchangingTwoQuestions.lean). All other answers stay fixed. Every choice of two distinct questions works, and determines just one function.
3. This gives exactly the same first movements whether one [minimizes the set of changed questions](TwoChangedQuestions.lean) or [minimizes the set of moved items](ReversibleFirstChanges.lean). In fact, if a question pulls back to a different one, every fixed item agrees on them. Swapping those two moves a subset of the originally moved items.
4. The exchange moves precisely the items on which those questions disagree. Two distinct exchanges allow a common result in both orders [exactly when no question changes in both](CompatibilityOnQuestions.lean).

Here the larger changes can be irreversible. On an infinite set of alternatives with all subsets available, attach one extra copy to one alternative and identify the resulting set with the original. Expand every item to include all copies of each of its members. This preserves the questions under pullback. No image separates the two copies. [The same phenomenon](IrreversibleSparseMaps.lean) holds for every infinite atomic logic admitting all gluings. Restoring all the regional tests removes [precisely the maps that miss items](ExchangeOnTheLeastFamily.lean). **All first movements survive unchanged.**

With a diffuse part no inclusion-minimal sufficient family exists. Every sufficient collection can [lose a member](UnavoidableQuestions.lean). The obstruction has a local explanation. If a question alone is needed for some comparison, the region for which it is needed [cannot split](EssentialQuestions.lean). It must be an atom.

## Exactly which regional families qualify?

There is a [membership-only criterion](RecognitionOfUnaryTables.lean). It decides whether there is a classical logic with precisely the given regional tests. No hidden realization is required to apply the criterion.

* Order the items by inclusion of their yes answers. Adjoin a bottom and a top. For every maximal item \(m\) adjoin one new atom. It lies below an old item \(i\) exactly when \(i\) does not lie below \(m\). New atoms compare only with themselves among new atoms.
* Check that this is a preorder and every two labels have a greatest common refinement. Call a refinement null if it lies below every label. For each label collect the labels with which it has only null refinements in common. Require each such collection to be a principal lower set and the collections to distinguish labels. Also require a proper nonzero part below each original item.
* A label's predicted test lists those original items which together with the label cover everything and have a nonzero common part. Check that these predictions for the original items give the family exactly. For an empty set of items require an empty family.

The greatest label in each separation profile gives negation. The common-refinement test on three labels is unchanged under permutation. From it follow [double negation](SeparationProfiles.lean), [distributivity](LogicFromSeparation.lean) and [uniqueness of the Boolean operations](RecognitionOfLogic.lean). If an item exists, any two realizations agree via exactly one isomorphism over the items. The [abstract profile order](UniqueTestFamily.lean) itself generates exactly one recognized family. Its [isomorphisms](ChangesOfProfileOrder.lean) are precisely the functions passing the inverse-image test.

## Where the inverse is stored

There is a [unique assignment](CanonicalTestIndex.lean) \(x\mapsto D_x\) of the tests to the items such that \(x\in D_y\) exactly when \(y\in D_x\), and \(x\notin D_x\). To find the inverse image of an item under an admissible function, pull back its assigned test and look up which item owns the resulting test.

Allowing self-membership gives exactly the [order involutions](SymmetricAssignments.lean). Keep only the items that mark themselves. This set alone identifies the assignment, with a [single exception](FibresOfTheDiagonal.lean). When four atoms exhaust the system, all three perfect matchings produce the same marks. Specifying the partner of any one atom resolves that ambiguity. Keeping each marked item's assigned test as well recovers [the whole order of binary losses](OrderFromSelfIncidences.lean).

The [minimal nonempty diagonals](PredicatesAndSteps.lean) are precisely the minimal original tests. For arbitrary collections of these symmetric assignments, [recovery fails](RecoveryFromDiagonals.lean) exactly when some item marks itself in every assignment. This holds for infinite collections too. A [rule using triples](WhatTheFirstMovesForce.lean) reconstructs how each exchange acts on the other exchanges.

## When can local changes be combined?

Each symmetric assignment has a partial description. Keep only items that belong to their assigned test and record which test each received. Two descriptions [extend to one](GluingAssignments.lean) precisely when they agree on overlaps. The least extension acts by successive application [precisely for disjoint domains](GluingAndComposition.lean). An exchange present in both descriptions cancels when performed twice.

For [arbitrary families](AllAssignmentFamilies.lean), agreement must be accompanied by existence of the union of all proposed upper answers together with the original statement, in the sense of a least expressible bound. Any minimal extension is then least. One can [refine to disjoint changes](CoherenceToDisjointness.lean) with exactly the same fixed statements and upper bounds.

**Classification.** Suppose every nonzero statement contains an atom. Then the following conditions are equivalent.

* Every agreeing family admits a common extension.
* Every agreeing family admits a [least extension](UniversalExtension.lean).
* [Every permutation of the atoms](RenamingsOfAtoms.lean) extends to exactly one symmetry of the whole logic.
* For some infinite cardinal \(\kappa\), the sets of atoms one can express are [exactly](ThresholdNormalForm.lean) the sets of size less than \(\kappa\) and their complements.

The proof uses partial exchanges across a cut. A selected set outside the cut can be exchanged with distinct atoms inside. Gluing recovers the selected set as the extra atoms in the upper answer. Conversely, each extra atom in a joint answer has a distinct source inside the cut. The [smallest missing size](OmittedCardinals.lean), when there is one, is the unique threshold.

The logic of finite and cofinite sets of natural numbers [admits every such gluing](OneCopyAndTwo.lean). On two copies together, one agreeing family has no extension and another has extensions with no smallest one. In fact [doubling any logic](CompletenessByDoubling.lean) admits every gluing exactly when the original logic has arbitrary suprema. Restrict the exchange of the copies to chosen subregions. Gluing these restrictions would express their union.

Without atoms there is another [exact criterion](BoundedExtensions.lean). For every family that has a common extension to have a least one, it is necessary and sufficient that each region movable to a disjoint copy admit all unions of its parts. If every agreeing family extends, the only [remaining obstruction](UniversalExtension.lean) concerns unions of parts such that no two taken together admit a nontrivial internal exchange.

## The language reconstructed from the tests

In this presentation the original items are all proper statements that split into two nonzero parts. Regional tests erase internal distinctions in one region and leave the outside exact. Every predicate reports whether a statement can be mistaken for truth. Falsehood, truth and the atoms are absent from the items. Both constant predicates are absent too. The [recognition test for an extra predicate](RecognizingNewReadings.lean) determines whether it comes from a further observation. The underlying observation, if it exists, is unique.

The statements ordered by implication form a Boolean algebra \(B\). Treat weaker ways of speaking as sublanguages. Require the strongest expressible consequence \(U x\) of each statement to exist, and require negation of retained statements to remain expressible. Order all such languages by loss of information. Write this order as \(O(B)\).

The Lean definition [`Statements.Loss`](Expressible.lean) uses one unary operator. It is extensive, monotone and idempotent, with its fixed statements closed under negation. A loss can be presented without a list of possible worlds. No pairs of worlds, coordinates, independent factors, ordering of steps, compatibility relation, product of losses or time parameter are specified.

There is a second presentation by the order \(O(B)\) alone. [`reconstruction`](ReconstructionOfStatements.lean) shows that as soon as a proper statement can be split into two nonzero parts, an isomorphism of loss orders lifts to exactly one isomorphism of statement algebras. The lift intertwines all reversals and all their finite words. [Small cases](LanguageClassification.lean) account for the exceptions. This is a reconstruction theorem for orders that arise this way. It does not turn an arbitrary partial order into such a system.

## Recovering statements without being told their logic

Imagine a box of slips. A slip lists all the items that could have produced one particular answer. Only the names of the items survive. There are no answer names, test identifiers, logical operations, allowed moves or distinguished pairs. Throw away slips listing a single item. The data are a set \(X\) and a family of subsets \(H\subseteq\mathcal P(X)\), a hypergraph.

**Reconstruction theorem.** Suppose a realization by classical statements and observations as above exists. Include the tests erasing all internal distinctions in any one region while leaving the outside exact. Include any further losses one wishes. If there are three disjoint nonzero parts, the slips recover the implication order on the very same items, the entire family of tests, and each test's canonical motion. Infinite and atomless realizations are allowed.

The following procedure uses only membership in the slips.

1. Form the **span** of two distinct items occurring together by intersecting all slips containing them. For each other item in that span, look for a fourth, also internal. From each endpoint the spans to those two internal items must meet only at the endpoint. If every internal item has such a partner, retain the comparison. This works even when there are no internal items. The [comparison test](VisibleComparisons.lean) detects precisely comparable distinct labels whose smaller member can split. [Uniqueness](OppositeInASpan.lean) of each partner follows.
2. On each slip ignore items that never participate in a comparison. Of the remaining items, [exactly one](PeakOfABlock.lean) compares with all the others on that slip. Draw arrows to it from every item on the slip, including the previously ignored ones. Add self arrows and arrows from the sole absent item to everything. The resulting arrows are [exactly implication](LogicFromBlocks.lean).
3. The item reached from everywhere is truth. Each slip through truth is one test. For such a slip \(F\), find the regions \(r\) for which combining the part inside \(r\) of one member with the outside part of any other always gives another member. These are [exactly the retained statements](FreeRegions.lean). The least retained upper bound of each item restores the answers. Add the identity test, which leaves no slip. [Deleting the test identifiers](UngroupedSymmetries.lean) changes none of the symmetries.
4. A collection of tests recovers every distinction exactly when their slips through truth intersect only at truth, with the identity represented by its singleton. This is equivalent to [joint injectivity](TruthClasses.lean) of the original answers. Compatibility is the case of two tests. A test's [reversal](MotionFromAnswers.lean) is defined by the two bounds recovered from its answers.

For regional erasures alone the slips are exactly the nontrivial [half-open intervals](UnlabelledIntervals.lean) \((a,b]\). In step 1 one can then retain a comparison just when there is [no smallest slip](LeastBlocks.lean) containing the two items. With only four statements the only nontrivial slip consists of the three nonzero items. They can be permuted arbitrarily. With at most two statements no slip survives. See [exceptions](ExceptionalTables.lean).

If one slip alone is known *and* the statement logic is given, its greatest member \(m\) determines the part of the world it describes. The slip specifies the loss inside \(m\) exactly. The [space of all realizations](AllModelsOfABlock.lean) is the entire ordered family of losses confined to the complement of \(m\). Uniqueness holds exactly when that complement is zero or an atom.

### Does any such interpretation exist?

[Recognition works in both directions](TwoTableTests.lean). The rule above proposes an order. Apply the common-refinement test to that order. Check that all nontrivial half-open intervals occur. For each slip through the inferred truth check the least bounds and the hitting condition below. Require the slips to be [exactly the non-singleton classes](RecognizingAllBlocks.lean) generated by these bounds. To include small systems also try each order consisting of equality, arrows from one chosen bottom and arrows to one chosen top. If the test passes there is [one way](UniqueGrouping.lean) to restore the collection of answer partitions, including the exact reading.

Even the ambiguity has a precise form. Using the restored partitions form the [candidate principal ideals](LogicFromFibers.lean). Write \(x\preceq y\) if each such set containing \(y\) contains \(x\).

* This says \(x\) implies \(y\) in [at least one interpretation](PossibleAndCertain.lean). Keeping the strict comparisons and equality gives exactly the implications true in **every** interpretation. For nonempty slip data this is the [original rule with spans and peaks](FromTheNakedSets.lean).
* Every [greatest label](TruthDeterminesTheLogic.lean) of this preorder gives exactly one interpretation. Choose it as truth. Among tied distinct items, retain just the arrows to the chosen truth. All remaining comparisons stay as they are.
* With four statements, all three labels on the one slip are tied at the top. Choosing one as truth makes the other two the exchanged atoms. Whenever any slip exists, [different choices give different reversals](AmbiguityOfTheMotion.lean). The common fixed items of the reversals identify the choice. They are exactly the absent label and truth.

## A dynamics on constraints

For any collection \(D\) of allowed statements call a region free if the replacement in step 3 stays inside \(D\). Write \(N D\) for the statements meeting every nonzero free region. This operation is defined even when no original experiment produced \(D\). If least free upper bounds exist, the operation [preserves freedom exactly](Normalization.lean) and gives the truth class of the unique loss with those retained statements. The [recognition test](RecognitionOfBlocks.lean) for a truth class is existence of these bounds and \(N D=D\).

A region becomes free at the next step just when inside every nonzero free region there is a nonzero free part that [decides it](LocalDecisions.lean), lying inside it or outside it. A further change to the allowed family comes from regions which are now free but had no nonzero free part before. [The next test](NewFreeRegions.lean) requires each of them in full. The next such collection can only lie outside the previous one, and after that [there are none](ThreeIterations.lean).

| Statement algebra | Universal identity | Sharpness |
| --- | --- | --- |
| Finite | \(N^2=N\) | This identity for all initial families [characterizes finiteness](FinitenessFromIteration.lean). |
| [Atomic](StableFreedom.lean) | \(N^3=N^2\) | [Bounded-prefix events](PrefixConstraints.lean) among all sets of bit streams require two steps. |
| Arbitrary | \(N^4=N^3\) | [Two copies of the same events](ThreeStepsNecessary.lean), one in the prefix algebra and one in the full power set, require three steps. |

The last example distinguishes two different changes. After two steps the second component has to be the entire space. The first component is still arbitrary. After three steps both must be the entire space. The operation on families is different from the involution on an individual statement.

## Measuring the difference between two observations

For languages \(u,v\), write \(\delta(u,v)\) for the union of the regions \(D_u(x)\) of uncertainty about questions \(x\) retained by \(v\). Unions can be taken in the order completion. Then

\[
  \delta(u,v)\le r\ \longleftrightarrow\ \forall x,\quad U_u(x)\le U_v(x)\vee r.
\]

Thus one can recover the order at every region. Symmetrize by \(d(u,v)=\delta(u,v)\vee\delta(v,u)\). [This distance](DirectedDistance.lean) gives the smallest region outside which the two languages agree on everything. The triangle inequality uses union. It is also exactly [the union of all the disagreements between their reversals](DistanceByMotion.lean), tested on the original statements. On a set of points this means the two observers give a point [different classes of alternatives](DistanceOfTwoTests.lean).

### Closed balls and simultaneous prescriptions

A ball consists of the observations agreeing with \(u\) outside \(r\). The largest part \(k=L_u(r)\) certifiable to be inside \(r\) is the true free region. Both observations [retain it](AgreementRegions.lean). Every observation confined to \(k\) gives [exactly one point of the ball](AllMembersOfABall.lean) and the correspondence preserves order and directed distance. At its two endpoints one keeps everything or erases every distinction there. The [diameter](TrueRadius.lean) is \(k\) if it splits into two nonzero parts, and zero otherwise.

In a complete logic, arbitrary such prescriptions \((u_i,r_i)\) have a common solution exactly when

\[
           d(u_i,u_j)\le L_{u_i}(r_i)\vee L_{u_j}(r_j)
           \qquad\text{for every }i,j.
\]

In particular [pairwise intersection suffices](IntersectionOfBalls.lean). The intersection is itself a ball at any solution with radius the infimum of the radii. In an incomplete logic the same test produces a completed ball. A [choice inside its free part](WhichFillingsReturn.lean) must still give expressible combined reports on all original questions. Every [minimal or maximal](ExtremalSolutions.lean) original solution coincides with the corresponding completed endpoint.

### Which logics permit all such constructions?

The following conditions on the original logic are [equivalent](UniversalIntersection.lean).

* Every pairwise intersecting collection of balls has a common observation. Using only original radii or using all completed radii gives the same test. Whenever this holds, there is a least solution.
* Any disjoint family of regions can be erased independently. Retain precisely the statements taking each region whole or missing it.
* On opposite sides of any statement, pick equally indexed families of nonzero parts, disjoint on each side. Both families have least upper bounds.
* Every family of pairwise recovering observations has [one simultaneous product](ConcurrentProducts.lean). It retains exactly their common statements, and its upper answer is the least bound of the input and all the individual upper answers.

For the last condition each subfamily contributes a [factor](SelectingSubfamilies.lean). Composition of reversals of two selections is [symmetric difference](CompositionOfSelections.lean), for infinite selections as well. Each nonidentity member selected can be recovered from the action.

The least solution to consistent prescriptions has the completed answer
\[
             x\vee\bigvee_i (U_{u_i}x\wedge\neg k_i).
\]
Every piece gained on the far side of \(x\) requires a corresponding source inside \(x\). Using a [disjoint refinement](LocalParts.lean) gives exactly the [opposite-side condition](ReassemblingReports.lean) above. Conversely erase the union of each matched pair across the cut, fixing the outside. The resulting report on \(x\) must [supply the required join](ArbitraryDisjointErasures.lean). Requiring a **greatest** solution for all consistent prescriptions [characterizes completeness](AllGreatestSolutions.lean).

**Classification without assuming atoms.** Complete logics always pass. Otherwise let \(\kappa\) be the least size of a collection missing a least upper bound. It is [infinite and regular](RegularityOfTheFirstGap.lean). Call a region small when it cannot contain \(\kappa\) disjoint nonzero parts. The [exact test](OneSmallSide.lean) is that every statement or its negation be small. If both sides are large, use each side to supply matching parts for the other. This would recover both halves of a [missing join](DisjointFirstGap.lean).

In the incomplete case exactly one side is small, and that is exactly the side on which [all joins exist](OneCompleteSide.lean). In the completion, keep all cuts with a small side. This gives [exactly the original logic](CanonicalCuts.lean). Conversely applying this construction to any complete algebra with any regular threshold gives [a system passing the test](AllCutModels.lean).

There is a second description. Partition the completion into small original regions \(p_i\). Such partitions [always exist](DisjointCoordinates.lean). Choose a statement independently inside each complete interval \([0,p_i]\). The [possible tuples](RestrictedProduct.lean) are exactly those empty outside fewer than \(\kappa\) places or full outside fewer than \(\kappa\) places. Which partition to use need not be unique. The [complete invariants](ExactDescent.lean) for these incomplete systems are the isomorphism type of the completion and \(\kappa\). Every isomorphism between the completions restricts uniquely at equal thresholds. This [also applies](DescentFromCompatibility.lean) to the relabelling of visible supports determined by compatibility.

**Atomic case.** A small region contains fewer than \(\kappa\) atoms. Compare this with gluing coherent partial exchanges above. In the incomplete case [all independent observations have products](RegularAtomicTables.lean) exactly when the cutoff in the atomic description is regular. A singular cutoff such as [\(\aleph_\omega\) on \(\aleph_\omega\) atoms](WhenBinaryProductsDoNotSuffice.lean) allows every gluing of partial exchanges while some independent observations have no product.

### When one reading can stand for several

For a partition of statements by equality of an anonymous answer, say \(x\) avoids \(y\) when every member of the class of \(x\) is disjoint from \(y\). There is a [unique loss with precisely those classes](RecognizingAnswerPartitions.lean) exactly when avoidance is symmetric and each class has a greatest member. With symmetry alone there is still a least way to respect the equalities in the completed logic. It [merges precisely the classes with equal avoidance profiles](UniversalReciprocalLoss.lean). This also [computes arbitrary joins](ComputingArbitraryJoins.lean).

Keeping the answers of several readings simultaneously means identifying inputs only when **all** the answers agree. For observations of arbitrary sets of points, a single equivalent reading exists exactly when at each point there is a [smallest fibre among the observations](SmallestFibreAtEachInput.lean). It can come from a different observation at each point.

For two observations on any Boolean algebra this is equivalent to [each of the following](VectorAndComposition.lean).

1. The pointwise intersection of their upper reports is itself an observation.
2. The pointwise union is itself an observation.
3. Reading successively in either order produces exactly the union, with no additional alternatives.
4. The two directed differences \(\delta(u,v)\) and \(\delta(v,u)\) are disjoint.

In the binary case this [recovers agreement of the partial exchanges](WhereSingleReadingsOccur.lean). Recovery asks that the pointwise intersection be exact. Commutation by itself is weaker. The projections of a two-by-two square commute, yet which rows and columns meet a set of squares cannot be summarized by one partition of the squares.

## What is forced

Put \(Lx=\neg U\neg x\) and \(D(x)=Ux\wedge\neg Lx\). These are the part one can certify and the region of uncertainty. Compare statements by their Boolean-valued distance \(d(x,y)=x\mathbin{\triangle} y\), the region on which they disagree.

1. **Reversal.** In the interval \([Lx,Ux]\) the farthest statement from \(x\) is uniquely determined. It is \(T x=Lx\vee(Ux\wedge\neg x)\). It has the same bounds, so \(T^2=1\). Equivalently \(x\wedge Tx=Lx\) and \(x\vee Tx=Ux\). This rule chooses the greatest possible disagreement. Other reversible maps inside an interval need not satisfy it. See [uniqueness](ForcedReversal.lean), [distance](ReversalBalls.lean) and [recognition](RecognizingReversal.lean).
2. **Elementary exchange.** [`Loss.minimal`](PairsFromImplication.lean) proves every least nontrivial step from the identity merges exactly two distinct atoms, and conversely. Its reversal interchanges them. It has exactly one nonidentity order symmetry fixing every retained statement [pointwise](InvisibleSymmetries.lean). In an atomless algebra there are no elementary steps. Arbitrary losses still reverse. Reversal preserves implication exactly when no three mutually exclusive alternatives are possible together [under that loss](ImplicationAndReversal.lean).
3. **Recovery.** For any collection, require each nonzero statement to contain a nonzero part retained by at least one member. For two losses this is exactly disjointness of every uncertainty of one from every uncertainty of the other. Equivalently \(L_v U_u\le U_u L_v\), which forces equality. It also says \(x=L_u x\vee L_v x\) for all \(x\). See [`recovery`](LanguageRecovery.lean). The reverse inequality alone gives a weaker law [governing composition](CompositeLanguage.lean).
4. **Geometry.** For two losses recovery is equivalent to \(d(T_u x,T_v x)=d(T_u x,x)\vee d(x,T_v x)\) for every statement [`geodesic`](ReversalDistance.lean). For distinct elementary losses it is equivalent to commutation of reversals [`elementary_commute`](ElementaryCompatibility.lean). Commutation alone does not suffice in general.
5. **Composition.** Recovery gives a unique least common coarsening, with upper answers given by union. Its reversal is the composite in either order [`Apart.composition`](ReversalComposition.lean). One can identify this split using only comparisons in the lower interval [`order_only`](IntrinsicSplitting.lean). The interval is a [product](ProductIntervals.lean).
6. **Factors.** A factor of \(w\) is a loss with a recovering partner combining to \(w\). Partners are unique. Factors are exactly [coherent choices](SectionsOfLoss.lean) of retained parts of \(D_w(x)\) agreeing wherever uncertainties overlap. They form a [Boolean algebra](BooleanRegions.lean), with [composition of reversals](ProductsOfFactors.lean) given by symmetric difference. Every loss below \(w\) is a factor exactly in the [implication-preserving case](BinaryFactorCriterion.lean). No assumption of a unique decomposition into elementary parts enters these results.

## How much can be discarded?

Even keeping only the relation of two-member recovery has a precise interpretation for complete Boolean algebras. Give each loss its [support](UncertaintySupport.lean), the join of its uncertainty regions. Compatibility is disjointness of supports. A nonidentity loss with a nonidentity partner is visible. Its support and the complement of its support both split. Reverse inclusion of partner sets recovers [the order of these supports](CompatibilityProfiles.lean).

With [five disjoint nonzero parts](SizeOfTheCore.lean), any relation isomorphism between two such systems gives a [unique Boolean isomorphism](CompatibilityReconstruction.lean) on the underlying algebras matching all visible supports. Inside a class of equal supports the relation leaves the labels free. All invisible nonidentity losses also have identical partner sets. At four atoms there is an extra symmetry, exchanging complementary pairs, which [cannot come from a relabelling](SmallCompatibility.lean). Below four there are no nontrivial partners.

For arbitrary Boolean algebras the analogous conclusion holds in the [Dedekind–MacNeille completion](CompletionOfStatements.lean). Take all common partners of a family twice. The [fixed families](ClosedPolarFamilies.lean) are the identity alone, the entire set, and the losses supported in a two-sided completed region. These recover the [completed algebra](CompletionFromCompatibility.lean) at the same five-part threshold. The isomorphism restricts to the original statements exactly when it preserves one fact for each visible loss, namely whether a least original statement covers all its uncertainty [`lift_iff`](OriginalStatements.lean).

## Which combinations must be tested?

Call a family minimal if it recovers the statements and deleting any member destroys recovery. Each member then has a [private region](IndispensableMembers.lean) where it alone can certify any nonzero statement. It is exact throughout this region. Distinct private regions are disjoint.

* For [unrestricted losses](AritiesOfRecovery.lean), a minimal family of size at least three exists exactly when one can find that many disjoint nonzero statements, for finite sizes or in a complete algebra. A minimal pair needs [four parts](SmallRecoveryFamilies.lean).
* For [elementary losses](RecoveryOnSteps.lean), a nonempty family fails exactly when all its members erase one particular atom. A minimal recovering family is either two disjoint exchanges or all three edges of a triangle. If all members blur the same yes/no question, a [triangle is impossible](AritiesOfSteps.lean). This specifies where the two-member law comes from.
* For [finite families](FiniteFamilyRecovery.lean), recovery means the intersection of the completed supports is zero. This extends to every family precisely for [atomic algebras](CommonUncertainty.lean). Fix a nonempty set of support values and allow arbitrary multiplicities. A common atom prevents recovery. With nonzero common support containing no atom, [both outcomes are possible](AmbiguityOfSupports.lean). Recovery in that case requires infinitely many members.

## How the family test becomes motion

Keep only the elementary losses and a yes/no test of recovery for arbitrary collections of them. In the presence of at least three atoms, triples with repetitions suffice. The maximal failing collections [are the atoms](RecoveryStars.lean) in the reconstructed description. Even with four atoms, [every triple-test symmetry](AllStepSymmetries.lean) comes from exactly one permutation of those atoms.

Define the action of step \(u\) on step \(v\) as follows. Leave \(v\) alone if the steps coincide or recover together. Otherwise take the unique third step which makes the collection recover while every pair fails. For example, given AB and AC the rule returns BC. The reversal of the resulting step is [exactly](ProductFromRecovery.lean) \(T_u T_v T_u\). The operation and the test [determine one another](TernaryAlgebra.lean). This makes the steps an [involutory quandle](QuandleOfLosses.lean), meaning each acts by a self-inverse symmetry fixing itself and preserving the operation. Repeating an ordered pair of reversals on all statements has least period [one, two or three](ElementaryReturns.lean), according to whether they coincide, recover together, or are distinct and fail together.

There is an independent reason to choose this motion. Require a nonidentity symmetry attached to \(u\) to respect every relabelling that fixes \(u\). This forces the same action [except when there are exactly four atoms](NaturalReversal.lean). In that case the sole partner can also be reversed. Requiring every maximal failing family missing \(u\) to stay fixed as a set gives [a unique nonidentity action](LocalSymmetry.lean) even then.

## When losing the correspondence matters

Consider readings of individual items. Keep only the **set** of answers each reading produces on a sample. For example, two readings may give the sets \(\{0,1\}\) and \(\{0,1\}\). One can no longer tell whether zero was paired with zero or with one. Now take sets of samples, keeping the sets of reports, and repeat.

Fix any reading \(g\) we would like to recover. At each level the question is whether two collections giving the same separate reports always give the same \(g\)-report. The exact test changes only three times.

| Level | What the other readings have to do |
| --- | --- |
| An item | Taken together, distinguish every two inputs with different target answers. |
| A set of items | At each input, [some one reading](RecoveringAnImage.lean) certifies its target answer. Which reading works may depend on the input. |
| A set of sets | For each set [some one reading](CertifyingOneSet.lean) certifies the whole set of target answers. It must have a reliable witness inside for each answer present and cannot confuse an inside item with an item giving an absent answer. |
| Three or more iterations | [One single reading](ThreeLevels.lean) must suffice for the target everywhere. |

The last test uses the collection of **all singletons**. If a reading confuses two items, adding their pair gives the same report. If their target answers differ, the target report changes. The preceding level already requires a single reading that works at this collection.

For a fixed target and a nonempty supply of readings, one can determine exactly when the passage to the next level can fail. Extra copies of readings are allowed.

* [From an item to a set](LosingTheFirstLevel.lean) takes two readings. One input must have two distinct partners with target answers different from its own.
* [From a set to a set of sets](LosingTheSecondLevel.lean) takes two readings if there are two disjoint pairs with unequal answers within each pair. Otherwise it takes three readings and three different answers.
* [The last failure](FiveSuffice.lean) requires three different answers with at least two inputs each. Four readings suffice if two of the three answers have at least three inputs each. Otherwise five readings are [necessary and sufficient](SharpnessOfIteration.lean). The [empty family](NumberOfReadings.lean) has its own two degenerate cases.

The last threshold involves another kind of geometry. From every insufficient reading choose any two items it confuses with different target answers. Each choice is an edge between answers, with the actual input at each end recorded. For any sample, at least one edge must either miss the sample entirely or have a spare representative in the sample for each of its ends. Conversely a [family of edges passing this test](SelectionOfConfusions.lean) gives such readings by merging only one pair per reading.

[An equivalent rule](TransversalsAndCuts.lean) lets us pick at most one input per answer. If these inputs hit every edge involving their answers, delete those edges. The remaining answers must be impossible to divide into two classes separating every edge. With four readings, **every** selection must form [one triangle with one side doubled](UniqueFourPattern.lean), using eight distinct inputs. With five, six inputs suffice. For each of three answers \(a,b,c\), number two witnesses \(0,1\). Merge \(a_0b_0,a_0b_1,a_1c_0,a_1c_1,b_0c_0\) in the five separate readings.


## Scope

The proposed subject studies reconstruction, factorization and dynamics from the distinctions that survive a change of language. These results concern classical statements. Existence of all retained bounds, the choice of which observations are allowed, and use of strongest disagreement for the canonical motion have mathematical content. A bare collection of unnamed things does not specify those choices. No physical clock, Hamiltonian, statistical law or solution of a separate conjecture follows from these definitions alone. A claim of historical novelty would require a comparison outside this corpus.
