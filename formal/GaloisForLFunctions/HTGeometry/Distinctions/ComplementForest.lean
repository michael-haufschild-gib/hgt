import GaloisForLFunctions.HTGeometry.Distinctions.BinaryEvidence

/-!
# Decomposing a family with unique blocks

Keep only the observations with at least three answers. Their blocks
are closed under complement. Conversely every such complement-closed
family without a repeated block extends uniquely by binary questions.
This gives a classification without a bound on the size of the set.
-/

open scoped Classical
noncomputable section

namespace GaloisForLFunctions.HTGeometry.Distinctions

namespace Observations

open Records Laws

namespace Blocks

variable {X : Type*} {D W : Set (Setoid X)} {s t : Setoid X} {A B : Set X}

theorem Has.nonempty (h : Has s A) : A.Nonempty := by
  obtain ⟨x,rfl⟩ := h
  exact ⟨x,self s x⟩

theorem Has.cell (h : Has s A) {x : X} (i : x ∈ A) : cell s x = A := by
  obtain ⟨y,rfl⟩ := h
  exact (cell_eq (s := s) (x := y) (y := x) i).symm

theorem Has.equal_or_disjoint (h : Has s A) (k : Has s B) : A = B ∨ Disjoint A B := by
  by_cases n : A = B
  · exact .inl n
  exact .inr (Set.disjoint_left.mpr fun _ i j => n ((h.cell i).symm.trans (k.cell j)))

theorem Has.proper (h : Has s A) (k : ¬Narrow s) : Aᶜ.Nonempty := by
  obtain ⟨x,rfl⟩ := h
  exact Set.nonempty_compl.mpr fun m => k (top_or_coatom.mp (.inl (cell_full.mp m)))

theorem Has.binary_eq (h : Has s A) (l : Narrow s) : s = questionOf A := by
  obtain ⟨x,rfl⟩ := h
  exact narrow_cell l _

theorem Has.two (h : Has s A) (g : Has s Aᶜ) : Narrow s := by
  have a (x y : X) (i : x ∈ A) (j : y ∈ A) : s x y :=
    (show y ∈ Blocks.cell s x by rw [h.cell i]; exact j)
  have b (x y : X) (i : x ∉ A) (j : y ∉ A) : s x y :=
    (show y ∈ Blocks.cell s x by rw [g.cell i]; exact j)
  intro x y z
  by_cases i : x ∈ A <;> by_cases j : y ∈ A <;> by_cases l : z ∈ A <;>
    first | exact .inl (a x y i j) | exact .inl (b x y i j) | exact .inr (.inl (a y z j l)) |
      exact .inr (.inl (b y z j l)) | exact .inr (.inr (a x z i l)) | exact .inr (.inr (b x z i l))

theorem Has.other (h : Has s Aᶜ) (l : Narrow s) (i : A.Nonempty) : Has s A := by
  rw [h.binary_eq l]
  obtain ⟨x,j⟩ := i
  exact ⟨x,(test_no (show x ∉ Aᶜ from fun k => k j)).trans (compl_compl A)⟩

theorem has_question (A B : Set X) (k : Has (questionOf A) B) : B = A ∨ B = Aᶜ := by
  obtain ⟨x,rfl⟩ := k
  by_cases i : x ∈ A
  · exact .inl (test_yes i)
  exact .inr (test_no i)

/-- Vertices with at least three branches. -/
def branching (D : Set (Setoid X)) := {s ∈ D | ¬Narrow s}

def Used (W : Set (Setoid X)) (A : Set X) := ∃ s ∈ W, Has s A

def Forest (W : Set (Setoid X)) : Prop :=
  Simple W ∧ (∀ s ∈ W, ¬Narrow s) ∧ ∀ A, Used W A → Used W Aᶜ

/-- Add all binary questions which reuse no block. -/
def fill (W : Set (Setoid X)) :=
  W ∪ {s | Narrow s ∧ ∀ x, ¬Used W (cell s x)}

def Exact (D : Set (Setoid X)) := Full D ∧ Simple D

theorem Exact.forest (h : Exact D) : Forest (branching D) := by
  refine ⟨fun _ i _ j => h.2 i.1 j.1,fun _ i => i.2,?_⟩
  rintro A ⟨s,⟨i,l⟩,a⟩
  obtain ⟨t,j,b⟩ := h.1 _ (a.proper l)
  refine ⟨t,⟨j,fun n => l ?_⟩,b⟩
  exact (h.2.eq i j a (b.other n a.nonempty)).symm ▸ n

theorem Forest.full (k : Forest W) : Full (fill W) := by
  rintro A ⟨x,i⟩
  by_cases g : Used W A
  · obtain ⟨s,j,a⟩ := g
    exact ⟨s,.inl j,a⟩
  refine ⟨questionOf A,.inr ⟨narrow_question _,fun y u => ?_⟩,x,test_yes i⟩
  by_cases v : y ∈ A
  · rw [test_yes v] at u; exact g u
  rw [test_no v] at u
  have m := k.2.2 _ u
  rw [compl_compl] at m
  exact g m

theorem Forest.simple (k : Forest W) : Simple (fill W) := by
  rintro s (i|⟨i,n⟩) t (j|⟨j,m⟩) x a
  · exact k.1 i j x a
  · exact (m x ⟨_,i,x,a⟩).elim
  · exact (n x ⟨_,j,x,a.symm⟩).elim
  exact binary_simple _ i j x a

theorem Forest.exact (k : Forest W) : Exact (fill W) := ⟨k.full,k.simple⟩

theorem Forest.recover (k : Forest W) : branching (fill W) = W := by
  ext s
  refine ⟨?_,fun i => ⟨.inl i,k.2.1 s i⟩⟩
  rintro ⟨i|⟨n,_⟩,l⟩
  · exact i
  exact (l n).elim

theorem Exact.recover [Nonempty X] (h : Exact D) : fill (branching D) = D := by
  have m : D ⊆ fill (branching D) := by
    intro s i
    by_cases l : Narrow s
    · refine .inr ⟨l,?_⟩
      rintro x ⟨t,⟨j,n⟩,v⟩
      exact n ((h.2.eq i j ⟨x,rfl⟩ v) ▸ l)
    exact .inl ⟨i,l⟩
  apply Set.Subset.antisymm _ m
  intro s i
  obtain ⟨x⟩ := ‹Nonempty X›
  obtain ⟨t,j,w⟩ := h.1.at_point (self s x)
  exact h.forest.simple (m j) i _ w ▸ j

def classification (X : Type*) [Nonempty X] :
    {D : Set (Setoid X) // Exact D} ≃ {W : Set (Setoid X) // Forest W} where
  toFun D := ⟨branching D.val,D.property.forest⟩
  invFun W := ⟨fill W.val,W.property.exact⟩
  left_inv D := Subtype.ext D.property.recover
  right_inv W := Subtype.ext W.property.recover

#print axioms Has.two
#print axioms Exact.forest
#print axioms Forest.exact
#print axioms Forest.recover
#print axioms Exact.recover
#print axioms classification

end Blocks

end Observations

end GaloisForLFunctions.HTGeometry.Distinctions
