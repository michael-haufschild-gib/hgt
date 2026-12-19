import GaloisForLFunctions.HTGeometry.Distinctions.Reconstruction.EdgeProfiles

/-!
# The triangle criterion for observer reconstruction

With just two-point profiles, exact total defects recover every observer precisely
when each source point belongs to a triangle. Even full tables cannot overcome a
missing triangle. Pairs of different triangles need no links between them.
-/

open scoped Classical
noncomputable section

namespace GaloisForLFunctions.HTGeometry.Distinctions.Reconstruction.Edges

open _root_.HTGeometry Statements Tests

variable {X Y Z : Type*} {G : SimpleGraph X} {a b c d x y : X}

def TriangleAt (G : SimpleGraph X) (x : X) : Prop :=
  ∃ y z, G.Adj x y ∧ G.Adj x z ∧ G.Adj y z

def Side (G : SimpleGraph X) (x y : X) : Prop :=
  G.Adj x y ∧ ∃ z, G.Adj z x ∧ G.Adj z y

/-- Recover an individual value from the three edge sums on a triangle. -/
theorem invert (t : TriangleAt G x) {u v : X → ℕ}
    (h : ∀ a b, Side G a b → u a + u b = v a + v b) : u x = v x := by
  obtain ⟨y, z, p, q, r⟩ := t
  have xy := h x y ⟨p, z, q.symm, r.symm⟩
  have xz := h x z ⟨q, y, p.symm, r⟩
  have yz := h y z ⟨r, x, p, q⟩
  omega

variable [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y] [Fintype Z] [DecidableEq Z]
  {f : X → Y} {g : X → Z}

def SameTotals (G : SimpleGraph X) (f : X → Y) (g : X → Z) : Prop :=
  ∀ a b c d, G.Adj a b → G.Adj c d →
    finiteOverlapDefectMass (profile a b) (profile c d) f =
    finiteOverlapDefectMass (profile a b) (profile c d) g

def TotalsDetermine (G : SimpleGraph X) : Prop :=
  ∀ f g : X → Option X, SameTotals G f g → read f = read g

theorem SameTotals.collapse (h : SameTotals G f g) (e : Side G a b) :
    f a = f b ↔ g a = g b := by
  obtain ⟨m, z, p, q⟩ := e
  rw [← exchange_pos f z m.ne, ← exchange_pos g z m.ne, h z a z b p q]

theorem SameTotals.four (h : SameTotals G f g) (e : Side G a b) (k : Side G c d) :
    count (f c) (f d) (f a) + count (f c) (f d) (f b) =
    count (g c) (g d) (g a) + count (g c) (g d) (g b) := by
  rw [← dot, ← dot, mass_eq.mp (h a b c d e.1 k.1)]
  simp only [factor, h.collapse e, h.collapse k]

/-- Even in a partially covered graph, all agreements among covered points are known. -/
theorem SameTotals.pair (h : SameTotals G f g) (tx : TriangleAt G x)
    (ty : TriangleAt G y) : f x = f y ↔ g x = g y := by
  apply hit_eq.mp
  apply invert ty (u := fun c => hit (f c) (f x)) (v := fun c => hit (g c) (g x))
  intro c d k
  exact invert tx (u := fun a => count (f c) (f d) (f a))
    (v := fun a => count (g c) (g d) (g a)) fun _ _ e => h.four e k

theorem recover (t : ∀ x, TriangleAt G x) (h : SameTotals G f g) : read f = read g :=
  read_eq_iff.mpr fun x y => h.pair (t x) (t y)

/-- Recovery survives independent additive errors smaller than half a unit. -/
theorem recover_noisy (t : ∀ x, TriangleAt G x) (r : X → X → X → X → ℝ)
    (hf : ∀ a b c d, G.Adj a b → G.Adj c d →
      |finiteOverlapDefectMass (profile a b) (profile c d) f - r a b c d| < 1 / 2)
    (hg : ∀ a b c d, G.Adj a b → G.Adj c d →
      |finiteOverlapDefectMass (profile a b) (profile c d) g - r a b c d| < 1 / 2) :
    read f = read g :=
  recover t fun a b c d e k => noise (hf a b c d e k) (hg a b c d e k)

omit [DecidableEq X] in
theorem regional_mass [dec : DecidableEq X] (H : Set (X → ℝ)) (s : Set X) (a b : H) :
    finiteOverlapDefectMass a.val b.val (merge s) = signature H s a b := by
  have k : dec = (fun x y => Classical.propDecidable (x = y)) := Subsingleton.elim _ _
  subst dec
  exact merge_mass H s a b

theorem passes_regions (h : TotalsDetermine G) : SeparatesRegions (profiles G) := by
  intro s t hs e
  apply merge_injective_on_regions hs
  apply h
  intro a b c d p q
  let A : profiles G := ⟨profile a b, a, b, p, rfl⟩
  let B : profiles G := ⟨profile c d, c, d, q, rfl⟩
  exact (regional_mass (profiles G) s A B).trans
    ((congrFun (congrFun e A) B).trans (regional_mass (profiles G) t A B).symm)

section Missing

variable {s : Set X}

omit [Fintype X] [DecidableEq X] in
private theorem off (k : x ≠ a) (s : Set X) :
    merge (insert x s) a = merge s a := by simp [merge, k.symm]

/-- If an edge avoids the centre it meets the independent neighbourhood at most once.
The loss of one copy of the neighbourhood label is consequently invisible. -/
private theorem blind_edge (hx : x ∉ s) (hy : y ∈ s) (ha : x ≠ a) (hb : x ≠ b)
    (hs : ¬(a ∈ s ∧ b ∈ s)) :
    overlap (merge (insert x s) x) (merge (insert x s) y)
      (merge (insert x s) a) (merge (insert x s) b) =
    overlap (merge s x) (merge s y) (merge s a) (merge s b) := by
  have hy' : x ≠ y := fun e => hx (e.symm ▸ hy)
  rw [off ha, off hb, off hy', merge_none.mpr hy,
    show merge s x = some x by simp [merge, hx],
    show merge (insert x s) x = none by simp [merge]]
  have un : count (merge s a) (merge s b) none ≤ 1 := by
    by_cases p : a ∈ s
    · have q : b ∉ s := fun h => hs ⟨p, h⟩
      simp [count, hit, merge, p, q]
    by_cases q : b ∈ s <;> simp [count, hit, merge, p, q]
  have miss : count (merge s a) (merge s b) (some x) = 0 := by
    by_cases p : a ∈ s <;> by_cases q : b ∈ s <;> simp [count, hit, merge, p, q, ha, hb]
  have left := dot none none (merge s a) (merge s b)
  have right := dot (some x) none (merge s a) (merge s b)
  rw [show factor none none (merge s a) (merge s b) = 2 by simp [factor]] at left
  rw [miss] at right
  unfold factor at right
  split at right <;> omega

private theorem through (hx : x ∉ s) (nbr : ∀ z, G.Adj x z → z ∈ s)
    (indep : ∀ a b, G.Adj a b → ¬(a ∈ s ∧ b ∈ s)) (m : G.Adj x y) (p : G.Adj a b) :
    overlap (merge (insert x s) x) (merge (insert x s) y)
      (merge (insert x s) a) (merge (insert x s) b) =
    overlap (merge s x) (merge s y) (merge s a) (merge s b) := by
  by_cases ha : x = a
  · subst a
    rw [anchored, anchored, off m.ne, off p.ne]
  by_cases hb : x = b
  · subst b
    rw [second_flip, second_flip (merge s x), anchored, anchored, off m.ne, off ha]
  exact blind_edge hx (nbr y m) ha hb (indep a b p)

/-- Two collapses with the same totals and, in fact, the same labelled tables. -/
theorem indistinguishable (hx : x ∉ s) (nbr : ∀ z, G.Adj x z → z ∈ s)
    (indep : ∀ a b, G.Adj a b → ¬(a ∈ s ∧ b ∈ s)) :
    SameTotals G (merge (insert x s)) (merge s) := by
  intro a b c d p q
  apply mass_eq.mpr
  by_cases ha : x = a
  · subst a
    exact through hx nbr indep p q
  by_cases hb : x = b
  · subst b
    rw [first_flip, first_flip (merge s a)]
    exact through hx nbr indep p.symm q
  by_cases hc : x = c
  · subst c
    rw [flip, flip (merge s a)]
    exact through hx nbr indep q p
  by_cases hd : x = d
  · subst d
    rw [flip, flip (merge s a), first_flip, first_flip (merge s c)]
    exact through hx nbr indep q.symm p
  rw [off ha, off hb, off hc, off hd]

omit [Fintype X] [DecidableEq X] in
private theorem independent_region [Nontrivial X] (ht : ¬TriangleAt G x) :
    ∃ s : Set X, s.Nonempty ∧ x ∉ s ∧ (∀ z, G.Adj x z → z ∈ s) ∧
      ∀ a b, G.Adj a b → ¬(a ∈ s ∧ b ∈ s) := by
  by_cases k : ∃ z, G.Adj x z
  · exact ⟨{z | G.Adj x z}, k, fun p => p.ne rfl, fun _ h => h,
      fun a b p q => ht ⟨a, b, q.1, q.2, p⟩⟩
  obtain ⟨y, hy⟩ := exists_ne x
  refine ⟨{y}, ⟨y, rfl⟩, hy.symm, fun z m => (k ⟨z, m⟩).elim, ?_⟩
  intro a b hab h
  exact hab.ne ((Set.mem_singleton_iff.mp h.1).trans (Set.mem_singleton_iff.mp h.2).symm)

theorem missing [Nontrivial X] (ht : ¬TriangleAt G x) :
    ∃ s : Set X, (insert x s : Set X).Nontrivial ∧ x ∉ s ∧
      signature (profiles G) (insert x s) = signature (profiles G) s := by
  obtain ⟨s, ⟨y, hy⟩, hx, nbr, indep⟩ := independent_region ht
  refine ⟨s, ⟨x, Set.mem_insert _ _, y, Set.mem_insert_of_mem _ hy, ?_⟩, hx, ?_⟩
  · exact fun k => hx (k.symm ▸ hy)
  funext A B
  rw [← regional_mass, ← regional_mass]
  obtain ⟨a, b, p, e⟩ := A.property
  obtain ⟨c, d, q, l⟩ := B.property
  rw [e, l]
  exact indistinguishable hx nbr indep a b c d p q

end Missing

/-- Exact inverse criterion for all two-point profile families on a nontrivial source. -/
theorem totals_iff [Nontrivial X] :
    TotalsDetermine G ↔ ∀ x, TriangleAt G x := by
  constructor
  · intro h x
    by_contra k
    obtain ⟨s, hs, hx, e⟩ := missing k
    have eq := passes_regions h hs e
    exact hx (eq ▸ Set.mem_insert x s)
  exact fun t _ _ h => recover t h

/-- Even with a common output labelling one cannot bypass an uncovered vertex. -/
theorem tables_iff [Nontrivial X] :
    SeparatesRegions (profiles G) ↔ ∀ x, TriangleAt G x := by
  constructor
  · intro h x
    by_contra k
    obtain ⟨s, hs, hx, e⟩ := missing k
    exact hx (h hs e ▸ Set.mem_insert x s)
  exact fun t => passes_regions (totals_iff.mpr t)

#print axioms recover
#print axioms recover_noisy
#print axioms missing
#print axioms totals_iff
#print axioms tables_iff

end GaloisForLFunctions.HTGeometry.Distinctions.Reconstruction.Edges
