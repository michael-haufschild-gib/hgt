import GaloisForLFunctions.HTGeometry.Distinctions.Reconstruction.Consensus

/-!
# Detecting an incompatible family with four points

Put half the source mass on each of two opposite cells of a crossing, and half
the target mass on each of the others. Each cut forces a different destination
for the same source mass. These are the only tests needed for universal consensus.
-/

open scoped Classical NNReal
noncomputable section

namespace GaloisForLFunctions.HTGeometry.Distinctions.Reconstruction.Consensus

open _root_.HTGeometry Finset

variable {X I K L : Type*} {s t : Set X} {a b c d : X}

/-- A two-point probability profile, allowing endpoints to coincide. -/
def pair (a b x : X) : ℝ≥0 :=
  (if x = a then 2⁻¹ else 0) + (if x = b then 2⁻¹ else 0)

variable [Fintype X]

theorem pair_mass (a b : X) : nnProfileMass (pair a b) = 1 := by
  unfold nnProfileMass pair
  rw [sum_add_distrib, Fintype.sum_ite_eq', Fintype.sum_ite_eq', nnreal_invTwo_add_invTwo]

private theorem part_pair (s : Set X) (a b : X) :
    part s (pair a b) =
    (if a ∈ s then 2⁻¹ else 0) + (if b ∈ s then 2⁻¹ else 0) := by
  unfold part pair
  rw [← sum_filter, sum_add_distrib, sum_ite_eq', sum_ite_eq']
  simp only [mem_filter, mem_univ, true_and]

/-- At equal block masses optimality forbids any departure. -/
private theorem balanced {u v : X → ℝ≥0} {γ : FiniteNNCoupling u v}
    (k : Full γ s) (e : part s u = part s v) : Closed γ s :=
  (outgoing γ s).2.mp (k.trans (min_eq_left e.le))

/-- The two opposite source points and two opposite targets of a crossing force disjoint
maximal faces, regardless of all other fibres and all other observers. -/
theorem incompatible (p : a ∈ s ∧ a ∈ t) (q : b ∈ s ∧ b ∉ t)
    (r : c ∉ s ∧ c ∈ t) (w : d ∉ s ∧ d ∉ t)
    (γ : FiniteNNCoupling (pair a d) (pair b c)) : ¬(Full γ s ∧ Full γ t) := by
  rintro ⟨u, v⟩
  have h := balanced u (by simp [part_pair, p.1, q.1, r.1, w.1])
  have k := balanced v (by simp [part_pair, p.2, q.2, r.2, w.2])
  have z : ∀ y, γ.plan a y = 0 := by
    intro y
    by_cases eb : y = b
    · exact k a p.2 y (eb.symm ▸ q.2)
    by_cases ec : y = c
    · exact h a p.1 y (ec.symm ▸ r.1)
    have e : ∑ x, γ.plan x y = 0 := (γ.col y).trans (by simp [pair, eb, ec])
    exact (sum_eq_zero_iff_of_nonneg fun _ _ => zero_le).mp e a (mem_univ _)
  have ad : a ≠ d := fun e => w.1 (e ▸ p.1)
  have impossible := γ.row a
  rw [show (∑ y, γ.plan a y) = 0 from sum_eq_zero fun y _ => z y,
    pair, if_pos rfl, if_neg ad, add_zero] at impossible
  exact (inv_ne_zero two_ne_zero) impossible.symm

variable [Fintype K] [DecidableEq K] {F : I → X → K}

/-- Test only disjoint pairs of two-point source and target distributions. -/
def FourPoint (F : I → X → K) : Prop :=
  ∀ a b c d, a ≠ b → a ≠ c → a ≠ d → b ≠ c → b ≠ d → c ≠ d →
    Simultaneous F (pair a d) (pair b c)

theorem Universal.four (h : Universal F) : FourPoint F :=
  fun a b c d _ _ _ _ _ _ => h _ _ ((pair_mass a d).trans (pair_mass b c).symm)

theorem FourPoint.compatible (h : FourPoint F) : Compatible (blocks F) := by
  intro s hs t ht
  rintro ⟨a, b, c, d, p, q, r, w⟩
  have apart {u : Set X} {x y : X} (e : x ∈ u) (n : y ∉ u) : x ≠ y := fun l => n (l ▸ e)
  have plan := h a b c d (apart p.2 q.2) (apart p.1 r.1) (apart p.1 w.1)
    (apart q.1 r.1) (apart q.1 w.1) (apart r.2 w.2)
  obtain ⟨γ, k⟩ := (by_blocks F).mp plan
  exact incompatible p q r w γ ⟨k _ hs, k _ ht⟩

/-- Exact family criterion, with any number of observers. -/
theorem universal_iff : Universal F ↔ Compatible (blocks F) :=
  ⟨fun h => h.four.compatible,
    fun h _ _ m => (by_blocks F).mpr (compatible_plan h m)⟩

/-- Four distinct source points always suffice to detect a failure for some marginals. -/
theorem four_iff : FourPoint F ↔ Universal F :=
  ⟨fun h => universal_iff.mpr h.compatible, Universal.four⟩

/-- Restricting to probability profiles leaves the universal condition unchanged. -/
theorem probability_iff :
    (∀ u v, nnProfileMass u = 1 → nnProfileMass v = 1 → Simultaneous F u v) ↔
      Universal F :=
  ⟨fun h => four_iff.mp fun a b c d _ _ _ _ _ _ => h _ _ (pair_mass a d) (pair_mass b c),
    fun h u v m n => h u v (m.trans n.symm)⟩

variable [Fintype L] [DecidableEq L] [DecidableEq X]
  {F' : I → X → L} {G : SimpleGraph X}

/-- The edge measurements recover exactly the input needed by the consensus criterion. -/
theorem measured_blocks (t : ∀ x, Edges.TriangleAt G x)
    (e : ∀ i, Edges.SameTotals G (F i) (F' i)) : blocks F = blocks F' := by
  have h (i : I) (x : X) : {y | F i y = F i x} = {y | F' i y = F' i x} :=
    Set.ext fun y => (e i).pair (t y) (t x)
  ext s
  simp only [blocks, Set.mem_setOf_eq, h]

/-- Every fixed-marginal feasibility decision is determined by these same measurements. -/
theorem measured_consensus (t : ∀ x, Edges.TriangleAt G x)
    (e : ∀ i, Edges.SameTotals G (F i) (F' i)) (u v : X → ℝ≥0) :
    Simultaneous F u v ↔ Simultaneous F' u v := by
  rw [by_blocks, by_blocks, measured_blocks t e]

theorem measured_universal (t : ∀ x, Edges.TriangleAt G x)
    (e : ∀ i, Edges.SameTotals G (F i) (F' i)) : Universal F ↔ Universal F' := by
  rw [universal_iff, universal_iff, measured_blocks t e]

#print axioms incompatible
#print axioms universal_iff
#print axioms four_iff
#print axioms probability_iff
#print axioms measured_consensus
#print axioms measured_universal

end GaloisForLFunctions.HTGeometry.Distinctions.Reconstruction.Consensus
