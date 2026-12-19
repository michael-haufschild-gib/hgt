import GaloisForLFunctions.HTGeometry.Distinctions.ThreeKernels

/-!
# Differences read on the singleton cuts

An order map with at least three output classes is determined by
its values on the singleton cuts. Relative to a base point, these
values are sets of size zero or two. Their differences have the
same property.
-/

open scoped Classical
noncomputable section

namespace GaloisForLFunctions.HTGeometry.Distinctions

namespace Observations

open Records Laws

namespace Maps

variable {X Y : Type*} {F : Setoid Y → Setoid X} {r : Setoid Y}

def delta (F : Setoid Y → Setoid X) (x y : X) :=
  {i | ¬F (questionOf {i}) x y}

def Short (S : Set Y) : Prop := S = ∅ ∨ ∃ a b : Y, a ≠ b ∧ S = {a,b}

def Together (r : Setoid Y) (S : Set Y) : Prop :=
  ∀ a ∈ S, ∀ b ∈ S, r a b

theorem Short.finite {S : Set Y} (h : Short S) : S.Finite := by
  rcases h with rfl|⟨a,b,_,rfl⟩
  · exact Set.finite_empty
  exact (Set.finite_singleton b).insert a

theorem together_empty (r : Setoid Y) : Together r ∅ := fun _ h => h.elim

theorem together_pair (r : Setoid Y) (a b : Y) : Together r {a,b} ↔ r a b := by
  refine ⟨fun k => k a (.inl rfl) b (.inr rfl),fun h x i y j => ?_⟩
  simp only [Set.mem_insert_iff,Set.mem_singleton_iff] at i j
  rcases i with rfl|rfl <;> rcases j with rfl|rfl
  · exact r.refl _
  · exact h
  · exact r.symm h
  exact r.refl _

theorem delta_comap (f : X → Y) (x y : X) :
    delta (Setoid.comap f) x y = toggle {f x} {f y} := by
  ext i
  change (¬questionOf {i} (f x) (f y)) ↔ _
  rw [asks,mem_toggle]
  simp only [Set.mem_singleton_iff,eq_comm (a := i)]

theorem delta_self (F : Setoid Y → Setoid X) (x : X) : delta F x x = ∅ :=
  Set.eq_empty_iff_forall_notMem.mpr fun _ k => k ((F _).refl _)

theorem two_copies (A B C : Set Y) :
    toggle (toggle A B) (toggle A C) = toggle B C := by
  rw [toggle_commute A B,toggle_assoc,toggle_twice]

theorem singleton_sum {a b : Y} (n : a ≠ b) :
    toggle ({a} : Set Y) {b} = {a,b} :=
  (insert_toggle (show a ∉ ({b} : Set Y) from n)).symm

/-- A finite subset at each point, with differences empty or of size two. -/
def Frame (v : X → Set Y) : Prop :=
  (∀ x, (v x).Finite) ∧ ∀ x y, Short (toggle (v x) (v y))

namespace Lawful
variable (h : Lawful F)
include h

theorem cocycle (o x y : X) :
    toggle (delta F o x) (delta F o y) = delta F x y := by
  ext i
  rw [mem_toggle]
  simp only [delta,Set.mem_setOf_eq]
  rw [narrow_triangle (h.2 _ (narrow_question _)) o x y]
  tauto

theorem null {x y : X} (n : F ⊥ x y) : delta F x y = ∅ :=
  Set.eq_empty_iff_forall_notMem.mpr fun _ k => k (h.1.monotone bot_le n)

theorem endpoints (k : ¬Narrow (F ⊥)) {x y : X} (n : ¬F ⊥ x y) :
    ∃ a b : Y, a ≠ b ∧ delta F x y = {a,b} ∧ ∀ r, F r x y ↔ r a b := by
  obtain ⟨d,t⟩ := atom_iff.mp (h.atomic k n)
  obtain ⟨a,b,p,e⟩ := Set.ncard_eq_two.mp d.property
  rw [show d = duo p from Subtype.ext e] at t
  have w (r : Setoid Y) : F r x y ↔ r a b := by
    rw [h.1.comparison,← t,collapse_le]
  refine ⟨a,b,p,?_,w⟩
  rw [← singleton_sum p]
  ext i
  change (¬F (questionOf {i}) x y) ↔ _
  rw [w,asks,mem_toggle]
  simp only [Set.mem_singleton_iff,eq_comm (a := i)]

theorem short (k : ¬Narrow (F ⊥)) (x y : X) : Short (delta F x y) := by
  by_cases n : F ⊥ x y
  · exact .inl (h.null n)
  obtain ⟨a,b,p,e,_⟩ := h.endpoints k n
  exact .inr ⟨a,b,p,e⟩

theorem read (k : ¬Narrow (F ⊥)) (r : Setoid Y) (x y : X) :
    F r x y ↔ Together r (delta F x y) := by
  by_cases n : F ⊥ x y
  · rw [h.null n]
    exact iff_of_true (h.1.monotone bot_le n) (together_empty r)
  obtain ⟨a,b,_,e,w⟩ := h.endpoints k n
  rw [e,together_pair,w]

theorem frame (k : ¬Narrow (F ⊥)) (o : X) : Frame (delta F o) :=
  ⟨fun x => (h.short k o x).finite,fun x y => by rw [h.cocycle]; exact h.short k x y⟩

theorem singleton_ext {G : Setoid Y → Setoid X} (g : Lawful G) (k : ¬Narrow (F ⊥))
    (l : ¬Narrow (G ⊥)) (o : X) (e : delta F o = delta G o) : F = G := by
  funext r
  apply Setoid.ext
  intro x y
  rw [h.read k,g.read l,← h.cocycle o,← g.cocycle o,e]

end Lawful

#print axioms delta_comap
#print axioms Lawful.cocycle
#print axioms Lawful.endpoints
#print axioms Lawful.short
#print axioms Lawful.read
#print axioms Lawful.frame
#print axioms Lawful.singleton_ext

end Maps

end Observations

end GaloisForLFunctions.HTGeometry.Distinctions
