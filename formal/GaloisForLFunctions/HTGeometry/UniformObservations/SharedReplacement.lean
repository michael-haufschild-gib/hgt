import GaloisForLFunctions.HTGeometry.UniformObservations.SharedTests

/-!
# The size and the order of a replacement

In a rectangular presentation, each shared exclusion test reads one
coordinate. Swapping the other coordinate preserves all single
detections. The replacement is unique and has two members. A choice
of which member comes first at one pair fixes the order everywhere.
-/

namespace GaloisForLFunctions.HTGeometry.UniformObservations.Exclusion.Shared

variable {E : Type*} {N : Set (Set E)} {m : E → E → E} {x y : E} {S : Set E}

private theorem row (s : Roles N) (l : Link N) (e : s.left l.src l.dst) (a : E) :
    a ∈ l.line ↔ s.left l.src a := by
  constructor
  · intro p
    by_contra n
    have u := ((s.cover _ _).mp p.1).resolve_left n
    have v := ((s.cover _ _).mp p.2).resolve_left (fun t => n (s.left.iseqv.trans e t))
    exact l.ne (s.separate e (s.right.iseqv.trans u (s.right.iseqv.symm v)))
  intro t
  exact ⟨(s.cover _ _).mpr (.inl t),
    (s.cover _ _).mpr (.inl (s.left.iseqv.trans (s.left.iseqv.symm e) t))⟩

/-- Each test follows one of the two inputs for every trial. -/
theorem follows (h : Binary.Responds N m) (l : Link N) :
    (∀ a b, m a b ∈ l.line ↔ a ∈ l.line) ∨ (∀ a b, m a b ∈ l.line ↔ b ∈ l.line) := by
  have aux (r : Setoid E) (a b : E) (t : r a b) : r l.src b ↔ r l.src a :=
    ⟨fun p => r.iseqv.trans p (r.iseqv.symm t),fun p => r.iseqv.trans p t⟩
  rcases (h.roles.cover _ _).mp l.touch with e|e
  · left
    intro a b
    rw [row h.roles l e,row h.roles l e]
    exact aux _ _ _ (h.incident a b).1
  right
  intro a b
  have r := row h.roles.swap l e
  rw [r,r]
  exact aux _ _ _ (h.incident a b).2

theorem same_pair {a b : E} (u : x ≠ y) (v : a ≠ b) :
    Same N {x,y} {a,b} ↔
      ∀ l : Link N, (x ∈ l.line ↔ y ∈ l.line) ↔ (a ∈ l.line ↔ b ∈ l.line) := by
  simp only [Same,single_pair u,single_pair v,Set.mem_univ,iff_self,true_and,not_iff_not]

theorem supplies (h : Binary.Responds N m) (n : ¬ Touch N x y) :
    Replacement N x y {m x y,m y x} := by
  have k := h.changes n
  refine ⟨⟨m x y,by simp⟩,compatible_pair k,?_,
    (same_pair (fun e => n (.inl e)) (fun e => k (.inl e))).mpr ?_⟩
  · intro a p
    simp only [Set.mem_insert_iff,Set.mem_singleton_iff] at p
    rcases p with rfl|rfl
    · exact ⟨h.reaches _ _,(h.reversed.reaches _ _).flip⟩
    exact ⟨h.reversed.reaches _ _,(h.reaches _ _).flip⟩
  intro l
  rcases follows h l with t|t
  · rw [t,t]
  rw [t,t]
  exact iff_comm

theorem replacement_iff (N : Set (Set E)) : Replaces N ↔ ∃ m, Binary.Responds N m :=
  ⟨Replaces.rectangle,fun ⟨_,h⟩ _ _ n => ⟨_,supplies h n⟩⟩

theorem unique (r : Replaces N) (n : ¬ Touch N x y) : ∃! S, Replacement N x y S := by
  obtain ⟨S,p⟩ := r n
  exact ⟨S,p,fun T t => (t.determined n).trans (p.determined n).symm⟩

theorem two (r : Replaces N) (n : ¬ Touch N x y) (t : Replacement N x y S) :
    ∃ a b, a ≠ b ∧ S = {a,b} := by
  obtain ⟨m,h⟩ := r.rectangle
  exact ⟨m x y,m y x,fun e => h.changes n (.inl e),
    (t.determined n).trans ((supplies h n).determined n).symm⟩

#print axioms follows
#print axioms supplies
#print axioms replacement_iff
#print axioms unique
#print axioms two

end GaloisForLFunctions.HTGeometry.UniformObservations.Exclusion.Shared
