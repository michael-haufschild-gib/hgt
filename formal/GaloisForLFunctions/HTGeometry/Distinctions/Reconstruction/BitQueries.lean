import GaloisForLFunctions.HTGeometry.Distinctions.Reconstruction.Positivity

/-!
# Minimum number of individual yes/no measurements

A nonadaptive collection of comparisons of two-point profiles needs one
incident comparison for every unordered pair of free ends. Disjoint edges
cannot replace any of these comparisons. The sharp count holds on every
graph which permits identification by bits.
-/

open scoped Classical
noncomputable section

namespace GaloisForLFunctions.HTGeometry.Distinctions.Reconstruction.Edges

open Finset Statements Tests

/-- One query, allowing the two source edges to share endpoints. -/
structure Query (X : Type*) where
  a : X
  b : X
  c : X
  d : X
  left : a ≠ b
  right : c ≠ d

namespace Query

variable {X I : Type*} [DecidableEq X] {x y z : X}

def Supported (q : Query X) (G : SimpleGraph X) := G.Adj q.a q.b ∧ G.Adj q.c q.d

private def graph (q : Query X) : SimpleGraph X where
  Adj x y := x ≠ y ∧ (({x, y} : Finset X) = {q.a, q.b} ∨ ({x, y} : Finset X) = {q.c, q.d})
  symm := ⟨fun x y h => ⟨h.1.symm, by rw [pair_comm y x]; exact h.2⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

/-- The points selected by exactly one edge of the query. -/
def difference (q : Query X) : Finset X :=
  ({q.a, q.b} \ {q.c, q.d}) ∪ ({q.c, q.d} \ {q.a, q.b})

private theorem free_ends (p : z ≠ x) (q : z ≠ y) (k : x ≠ y) :
    (({z, x} : Finset X) \ {z, y}) ∪ ({z, y} \ {z, x}) = {x, y} := by
  ext w
  by_cases h : w = z
  · simp [h, p, q]
  by_cases m : w = x
  · simp [m, k, p.symm]
  simp [h, m]

private theorem read_pair (q : Query X) (k : x ≠ y) (p : q.graph.Adj z x)
    (r : q.graph.Adj z y) : q.difference = {x, y} := by
  have n : ({z, x} : Finset X) ≠ {z, y} := by
    intro e
    have m : x ∈ ({z, x} : Finset X) := mem_insert_of_mem (mem_singleton_self x)
    rw [e, mem_insert, mem_singleton] at m
    exact k (m.resolve_left p.ne.symm)
  unfold difference
  rcases p.2 with l | l <;> rcases r.2 with u | u
  · exact (n (l.trans u.symm)).elim
  · rw [← l, ← u]
    exact free_ends p.ne r.ne k
  · rw [← l, ← u, union_comm]
    exact free_ends p.ne r.ne k
  exact (n (l.trans u.symm)).elim

variable [Fintype X]

def answer (q : Query X) (f : X → Option X) := bit f q.a q.b q.c q.d

def Determines (Q : I → Query X) : Prop :=
  ∀ f g : X → Option X, (∀ i, (Q i).answer f ↔ (Q i).answer g) → read f = read g

/-- Every free pair has to be queried directly. -/
theorem required {Q : I → Query X} (h : Determines Q) (k : x ≠ y) :
    ∃ i, (Q i).difference = {x, y} := by
  by_contra none
  have agree (i : I) : (Q i).answer (background x y (fun _ => x)) ↔
      (Q i).answer (background x y id) := by
    let q := Q i
    have n : ¬ ∃ z, q.graph.Adj z x ∧ q.graph.Adj z y := by
      rintro ⟨z, p, r⟩
      exact none ⟨i, read_pair q k p r⟩
    exact blind_bits n (fun _ => x) id q.a q.b q.c q.d
      ⟨q.left, Or.inl rfl⟩ ⟨q.right, Or.inr rfl⟩
  have e := read_eq_iff.mp (h _ _ agree) x y
  simp [background, marked, k] at e

theorem lower [Fintype I] {Q : I → Query X} (h : Determines Q) :
    (Fintype.card X).choose 2 ≤ Fintype.card I := by
  have s : (univ : Finset X).powersetCard 2 ⊆
      univ.image (fun i => (Q i).difference) := by
    intro t ht
    obtain ⟨x, y, k, rfl⟩ := card_eq_two.mp (mem_powersetCard.mp ht).2
    obtain ⟨i, e⟩ := required h k
    exact mem_image.mpr ⟨i, mem_univ _, e⟩
  have k := (card_le_card s).trans card_image_le
  rwa [card_powersetCard, card_univ, card_univ] at k

abbrev Pairs (X : Type*) [Fintype X] := (univ : Finset X).powersetCard 2

/-- One incident comparison per free pair suffices, using only available profiles. -/
theorem attained {G : SimpleGraph X} (h : Common G) :
    ∃ Q : ↥(Pairs X) → Query X, Fintype.card ↥(Pairs X) = (Fintype.card X).choose 2 ∧
      (∀ i, (Q i).Supported G) ∧ Determines Q := by
  have choose (s : ↥(Pairs X)) : ∃ q : Query X, q.Supported G ∧
      ∀ f : X → Option X, ∀ x y, s.val = {x, y} → (q.answer f ↔ f x = f y) := by
    obtain ⟨a, b, k, e⟩ := card_eq_two.mp (mem_powersetCard.mp s.property).2
    obtain ⟨z, p, t⟩ := h a b k
    refine ⟨⟨z, a, z, b, p.ne, t.ne⟩, ⟨p, t⟩, ?_⟩
    intro f x y m
    have eq : ({a, b} : Set X) = {x, y} := by
      simpa only [coe_pair] using congrArg (fun u : Finset X => (↑u : Set X)) (e.symm.trans m)
    rcases Set.pair_eq_pair_iff.mp eq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact exchange_pos f z k
    exact (exchange_pos f z k).trans eq_comm
  obtain ⟨Q, task⟩ := Classical.axiomOfChoice choose
  refine ⟨Q, ?_, fun i => (task i).1, ?_⟩
  · rw [Fintype.card_coe, Pairs, card_powersetCard, card_univ]
  intro f g record
  apply read_eq_iff.mpr
  intro x y
  by_cases k : x = y
  · simp [k]
  let i : ↥(Pairs X) := ⟨{x, y}, mem_powersetCard.mpr ⟨subset_univ _, card_pair k⟩⟩
  exact ((task i).2 f x y rfl).symm.trans ((record i).trans ((task i).2 g x y rfl))

#print axioms required
#print axioms lower
#print axioms attained

end Query

end GaloisForLFunctions.HTGeometry.Distinctions.Reconstruction.Edges
