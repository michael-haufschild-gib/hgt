import GaloisForLFunctions.HTGeometry.Distinctions.Reconstruction.TriangleCriterion
import GaloisForLFunctions.HTGeometry.ConstitutiveHierarchicalMaximalCouplingChain

/-!
# When every observer can attain its own optimum

One coupling works simultaneously for every observer, for every pair of marginals,
exactly when no two fibres cut the source into four nonempty regions. The failure
is witnessed by two uniform two-point distributions. In the positive case, orient
the cuts away from one point. Testing all resulting regions at least as large as
a given threshold produces a single nested chain containing each required cut.
-/

open scoped Classical NNReal
noncomputable section

namespace GaloisForLFunctions.HTGeometry.Distinctions.Reconstruction.Consensus

open _root_.HTGeometry Finset

variable {X I K : Type*} {s t : Set X} {H : Set (Set X)} {x y : X}

/-- A four-cell crossing between two unary tests. -/
def Cross (s t : Set X) : Prop :=
  ∃ a b c d, (a ∈ s ∧ a ∈ t) ∧ (b ∈ s ∧ b ∉ t) ∧
    (c ∉ s ∧ c ∈ t) ∧ (d ∉ s ∧ d ∉ t)

def Compatible (H : Set (Set X)) : Prop := ∀ s ∈ H, ∀ t ∈ H, ¬Cross s t

def blocks (F : I → X → K) : Set (Set X) :=
  {s | ∃ i x, s = {y | F i y = F i x}}

/-- Normalize the side of a cut at one point. -/
def away (r : X) (s : Set X) : Set X := if r ∈ s then sᶜ else s

private theorem Cross.symm (h : Cross s t) : Cross t s := by
  obtain ⟨a, b, c, d, p, q, u, v⟩ := h
  exact ⟨a, c, b, d, p.symm, u.symm, q.symm, v.symm⟩

private theorem Cross.compl (h : Cross sᶜ t) : Cross s t := by
  simp only [Cross, Set.mem_compl_iff, not_not] at h
  obtain ⟨a, b, c, d, p, q, u, v⟩ := h
  exact ⟨c, d, a, b, u, v, p, q⟩

private theorem Cross.away_left {r : X} (h : Cross (away r s) t) : Cross s t := by
  unfold away at h
  split at h
  · exact h.compl
  exact h

private def Laminar (H : Set (Set X)) : Prop :=
  ∀ s ∈ H, ∀ t ∈ H, ∀ x ∈ s, x ∈ t → s ⊆ t ∨ t ⊆ s

/-- A common exterior witness turns compatibility into ordinary laminarity. -/
private theorem orient (h : Compatible H) (r : X) : Laminar (away r '' H) := by
  rintro _ ⟨s, hs, rfl⟩ _ ⟨t, ht, rfl⟩ a ha ka
  by_cases e : away r s ⊆ away r t
  · exact Or.inl e
  right
  by_contra f
  obtain ⟨b, hb, kb⟩ := Set.not_subset.mp e
  obtain ⟨c, kc, hc⟩ := Set.not_subset.mp f
  have out (u : Set X) : r ∉ away r u := by by_cases k : r ∈ u <;> simp [away, k]
  have w : Cross (away r s) (away r t) :=
    ⟨a, b, c, r, ⟨ha, ka⟩, ⟨hb, kb⟩, ⟨hc, kc⟩, out s, out t⟩
  exact h s hs t ht w.away_left.symm.away_left.symm

variable [Fintype X] {u v : X → ℝ≥0}

def part (s : Set X) (u : X → ℝ≥0) : ℝ≥0 := ∑ x, if x ∈ s then u x else 0

def inside (γ : FiniteNNCoupling u v) (s : Set X) : ℝ≥0 :=
  part s (fun x => part s (γ.plan x))

def Full (γ : FiniteNNCoupling u v) (s : Set X) : Prop :=
  inside γ s = min (part s u) (part s v)

def Closed (γ : FiniteNNCoupling u v) (s : Set X) : Prop :=
  ∀ x ∈ s, ∀ y ∉ s, γ.plan x y = 0

private theorem restriction (s : Set X) (p : X → ℝ≥0) :
    part s p ≤ ∑ x, p x ∧ (part s p = ∑ x, p x ↔ ∀ x ∉ s, p x = 0) := by
  have l : ∀ x ∈ (univ : Finset X), (if x ∈ s then p x else 0) ≤ p x :=
    fun _ _ => by split <;> simp
  refine ⟨sum_le_sum l, (sum_eq_sum_iff_of_le l).trans ?_⟩
  constructor
  · intro h x k
    simpa only [if_neg k] using (h x (mem_univ x)).symm
  intro h x _
  by_cases k : x ∈ s
  · exact if_pos k
  exact (if_neg k).trans (h x k).symm

theorem outgoing (γ : FiniteNNCoupling u v) (s : Set X) :
    inside γ s ≤ part s u ∧ (inside γ s = part s u ↔ Closed γ s) := by
  have l : ∀ x ∈ (univ : Finset X),
      (if x ∈ s then part s (γ.plan x) else 0) ≤ if x ∈ s then u x else 0 := by
    intro x _
    by_cases k : x ∈ s
    · rw [if_pos k, if_pos k, ← γ.row x]
      exact (restriction s _).1
    rw [if_neg k, if_neg k]
  refine ⟨sum_le_sum l, (sum_eq_sum_iff_of_le l).trans ?_⟩
  constructor
  · intro h x hx
    have e := h x (mem_univ x)
    rw [if_pos hx, if_pos hx, ← γ.row x] at e
    exact (restriction s _).2.mp e
  intro h x _
  by_cases k : x ∈ s
  · rw [if_pos k, if_pos k, ← γ.row x]
    exact (restriction s _).2.mpr (h x k)
  rw [if_neg k, if_neg k]

private def transpose (γ : FiniteNNCoupling u v) : FiniteNNCoupling v u where
  plan x y := γ.plan y x
  row := γ.col
  col := γ.row

private theorem as_pairs (γ : FiniteNNCoupling u v) (s : Set X) :
    inside γ s = ∑ x, ∑ y, if x ∈ s ∧ y ∈ s then γ.plan x y else 0 := by
  apply sum_congr rfl
  intro x _
  by_cases h : x ∈ s <;> simp [part, h]

theorem incoming (γ : FiniteNNCoupling u v) (s : Set X) :
    inside γ s ≤ part s v ∧ (inside γ s = part s v ↔ Closed γ sᶜ) := by
  have e : inside γ s = inside (transpose γ) s := by
    rw [as_pairs, as_pairs, sum_comm]
    simp only [transpose, and_comm]
  rw [e]
  have k := outgoing (transpose γ) s
  refine ⟨k.1, k.2.trans ?_⟩
  simp only [Closed, Set.mem_compl_iff, not_not, transpose]
  exact ⟨fun h x hx y hy => h y hy x hx, fun h x hx y hy => h y hy x hx⟩

/-- A cut attains its maximum precisely when no mass crosses in at least one direction. -/
theorem full_iff (γ : FiniteNNCoupling u v) (s : Set X) :
    Full γ s ↔ Closed γ s ∨ Closed γ sᶜ := by
  rw [← (outgoing γ s).2, ← (incoming γ s).2, Full]
  constructor
  · intro h
    exact (le_total (part s u) (part s v)).elim
      (fun e => Or.inl (h.trans (min_eq_left e))) (fun e => Or.inr (h.trans (min_eq_right e)))
  rintro (e | e)
  · exact e.trans (min_eq_left (e.ge.trans (incoming γ s).1)).symm
  exact e.trans (min_eq_right (e.ge.trans (outgoing γ s).1)).symm

theorem full_compl (γ : FiniteNNCoupling u v) (s : Set X) : Full γ sᶜ ↔ Full γ s := by
  rw [full_iff, full_iff, compl_compl, or_comm]

theorem full_empty (γ : FiniteNNCoupling u v) : Full γ ∅ := by
  simp [Full, inside, part]

section Observers

variable [Fintype K] [DecidableEq K]

def Simultaneous (F : I → X → K) (u v : X → ℝ≥0) : Prop :=
  ∃ γ : FiniteNNCoupling u v,
    ∀ i, nnCouplingAgreementMass γ.plan (F i) = nnObserverCapacity u v (F i)

def Universal (F : I → X → K) : Prop :=
  ∀ u v, nnProfileMass u = nnProfileMass v → Simultaneous F u v

omit [Fintype K] in
private theorem part_fibre (w : X → ℝ≥0) (f : X → K) (k : K) :
    part {x | f x = k} w = nnFiberMass w f k := by
  apply sum_congr rfl
  intro x _
  by_cases h : f x = k <;> simp [h]

omit [Fintype K] in
private theorem inside_fibre (γ : FiniteNNCoupling u v) (f : X → K) (k : K) :
    inside γ {x | f x = k} = nnCouplingBlockMass γ.plan f k := by
  unfold inside
  simp_rw [part_fibre]
  rfl

theorem maximal (γ : FiniteNNCoupling u v) (f : X → K) :
    nnCouplingAgreementMass γ.plan f = nnObserverCapacity u v f ↔
    ∀ k, Full γ {x | f x = k} := by
  have le (k : K) (_ : k ∈ univ) :=
    le_min (nnCouplingBlockMass_le_left γ f k) (nnCouplingBlockMass_le_right γ f k)
  unfold nnCouplingAgreementMass nnObserverCapacity
  rw [sum_eq_sum_iff_of_le le]
  simp only [mem_univ, forall_const, Full, inside_fibre, part_fibre]

theorem by_blocks (F : I → X → K) :
    Simultaneous F u v ↔ ∃ γ : FiniteNNCoupling u v, ∀ s ∈ blocks F, Full γ s := by
  constructor
  · rintro ⟨γ, h⟩
    refine ⟨γ, ?_⟩
    rintro s ⟨i, x, rfl⟩
    exact (maximal γ _).mp (h i) _
  rintro ⟨γ, h⟩
  refine ⟨γ, fun i => (maximal γ _).mpr ?_⟩
  intro k
  by_cases e : ∃ x, F i x = k
  · obtain ⟨x, rfl⟩ := e
    exact h _ ⟨i, x, rfl⟩
  rw [show {x | F i x = k} = ∅ from Set.eq_empty_of_forall_notMem fun x l => e ⟨x, l⟩]
  exact full_empty _

end Observers

private def width (s : Set X) := (univ.filter (fun x => x ∈ s)).card

/-- Keep all unary tests at least as large as the threshold. -/
private def layer (H : Set (Set X)) (n : ℕ) (x : X) :=
  {s | s ∈ H ∧ n ≤ width s ∧ x ∈ s}

private theorem chain (H : Set (Set X)) (n : ℕ) : IsNestedObserverChain (layer H) n := by
  intro i j ij _ x y e
  ext s
  constructor
  · rintro ⟨hs, k, m⟩
    exact ⟨hs, k, ((Set.ext_iff.mp e s).mp ⟨hs, ij.trans k, m⟩).2.2⟩
  rintro ⟨hs, k, m⟩
  exact ⟨hs, k, ((Set.ext_iff.mp e s).mpr ⟨hs, ij.trans k, m⟩).2.2⟩

private theorem Laminar.larger (h : Laminar H) (hs : s ∈ H) (ht : t ∈ H) (hx : x ∈ s)
    (k : x ∈ t) (w : width s ≤ width t) : s ⊆ t := by
  rcases h _ hs _ ht x hx k with l | l
  · exact l
  have e : univ.filter (fun x => x ∈ t) = univ.filter (fun x => x ∈ s) :=
    eq_of_subset_of_card_le (fun _ m => mem_filter.mpr
      ⟨(mem_filter.mp m).1, l (mem_filter.mp m).2⟩) w
  intro z hz
  have m : z ∈ univ.filter (fun x => x ∈ s) := mem_filter.mpr ⟨mem_univ _, hz⟩
  rw [← e] at m
  exact (mem_filter.mp m).2

/-- A laminar region is exactly one answer class at its own cardinal threshold. -/
private theorem layer_fibre (h : Laminar H) (hs : s ∈ H) (hx : x ∈ s) :
    s = {y | layer H (width s) y = layer H (width s) x} := by
  ext y
  constructor
  · intro hy
    apply Set.ext
    intro t
    constructor
    · rintro ⟨ht, w, m⟩
      exact ⟨ht, w, h.larger hs ht hy m w hx⟩
    rintro ⟨ht, w, m⟩
    exact ⟨ht, w, h.larger hs ht hx m w hy⟩
  intro e
  exact ((Set.ext_iff.mp e s).mpr ⟨hs, le_rfl, hx⟩).2.2

private theorem laminar_plan (h : Laminar H) (m : nnProfileMass u = nnProfileMass v) :
    ∃ γ : FiniteNNCoupling u v, ∀ s ∈ H, Full γ s := by
  let n := Fintype.card X + 1
  let γ := nnObserverChainMaximalCoupling u v (layer H) n m
  refine ⟨γ, ?_⟩
  intro s hs
  by_cases k : s.Nonempty
  · obtain ⟨x, hx⟩ := k
    have w : width s < n := Nat.lt_succ_of_le (card_le_univ _)
    have e := nnObserverChainMaximalCoupling_agreement u v (layer H) n m (chain H n) w
    exact (layer_fibre h hs hx).symm ▸
      (maximal γ _).mp e (layer H (width s) x)
  rw [Set.not_nonempty_iff_eq_empty.mp k]
  exact full_empty _

theorem compatible_plan (h : Compatible H) (m : nnProfileMass u = nnProfileMass v) :
    ∃ γ : FiniteNNCoupling u v, ∀ s ∈ H, Full γ s := by
  by_cases k : Nonempty X
  · obtain ⟨r⟩ := k
    obtain ⟨γ, t⟩ := laminar_plan (orient h r) m
    refine ⟨γ, fun s hs => ?_⟩
    have e := t _ ⟨s, hs, rfl⟩
    unfold away at e
    split at e
    · exact (full_compl γ s).mp e
    exact e
  exact laminar_plan (fun _ _ _ _ x => (k ⟨x⟩).elim) m

#print axioms full_iff
#print axioms by_blocks
#print axioms compatible_plan

end GaloisForLFunctions.HTGeometry.Distinctions.Reconstruction.Consensus
