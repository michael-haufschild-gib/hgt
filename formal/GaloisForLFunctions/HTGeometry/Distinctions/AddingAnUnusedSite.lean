import GaloisForLFunctions.HTGeometry.Distinctions.CountingSurvivingCubes

/-!
# Adding one site without adding a new group

Leave a new site unused or add it to one existing group. The old
groups and the choice are both determined by the result.
-/

open scoped Classical
noncomputable section

namespace GaloisForLFunctions.HTGeometry.Distinctions

namespace Contrast.Binary

open Finset

variable {V : Type*} [Fintype V] {d : ℕ}
  {P Q : Set (Set V)} {A B C D E : Set V} {i j : V}

/-- Only sites in A can belong to a group. -/
def inside (A : Set V) (d : ℕ) :=
  {P ∈ arrangements V d | ∀ C ∈ P, C ⊆ A}

def grow (i : V) (B C : Set V) : Set V := if C = B then insert i C else C

def cut (i : V) (C : Set V) : Set V := C \ {i}

omit [Fintype V] in
theorem cut_grow (n : i ∉ C) (B : Set V) : cut i (grow i B C) = C := by
  apply Set.ext
  intro j
  by_cases h : j = i
  · subst j
    simp [cut,n]
  by_cases g : C = B <;> simp [cut,grow,g,h]

omit [Fintype V] in
theorem grow_mem :
    j ∈ grow i B C ↔ (C = B ∧ j = i) ∨ j ∈ C := by
  by_cases h : C = B <;> simp [grow,h]

omit [Fintype V] in
theorem enlarge (n : i ∉ A) (h : P ∈ inside A d) (B : Set V) :
    grow i B '' P ∈ inside (insert i A) d ∧ cut i '' (grow i B '' P) = P := by
  have out (C : Set V) (k : C ∈ P) : i ∉ C := fun g => n (h.2 _ k g)
  have inv : ∀ C ∈ P, cut i (grow i B C) = C := fun C k => cut_grow (out C k) _
  have ne : Set.InjOn (grow i B) P :=
    fun C k D l e => (inv C k).symm.trans ((congrArg (cut i) e).trans (inv D l))
  refine ⟨⟨⟨⟨?_,?_⟩,ne.ncard_image.trans h.1.2⟩,?_⟩,?_⟩
  · rintro _ ⟨C,k,rfl⟩
    obtain ⟨j,g⟩ := h.1.1.1 C k
    exact ⟨j,grow_mem.mpr (.inr g)⟩
  · rintro _ ⟨C,k,rfl⟩ _ ⟨D,l,rfl⟩ j u v
    apply congrArg (grow i B)
    rcases grow_mem.mp u with ⟨a,rfl⟩|a <;> rcases grow_mem.mp v with ⟨b,g⟩|b
    · exact a.trans b.symm
    · exact (out D l b).elim
    · exact (out C k (g ▸ a)).elim
    exact h.1.1.2 _ k _ l _ a b
  · rintro _ ⟨C,k,rfl⟩ j g
    rcases grow_mem.mp g with ⟨_,rfl⟩|g
    · exact .inl rfl
    exact .inr (h.2 _ k g)
  apply Set.ext
  intro C
  constructor
  · rintro ⟨_,⟨D,k,rfl⟩,rfl⟩
    rwa [inv D k]
  exact fun k => ⟨_,⟨C,k,rfl⟩,inv C k⟩

omit [Fintype V] in
theorem destination (n : i ∉ A) (h : P ∈ inside A d)
    (g : B ∈ insert ∅ P) (e : grow i B '' P = grow i C '' P) : B ⊆ C := by
  intro j u
  rcases g with rfl|g
  · exact u.elim
  have a := e.le (show grow i B B ∈ grow i B '' P from ⟨B,g,rfl⟩)
  obtain ⟨D,k,l⟩ := a
  have t : D = B := calc
    D = cut i (grow i C D) := (cut_grow (fun t => n (h.2 _ k t)) _).symm
    _ = B := by rw [l,cut_grow (fun t => n (h.2 _ g t))]
  subst D
  have b : i ∈ grow i C B := by rw [l]; exact grow_mem.mpr (.inl ⟨rfl,rfl⟩)
  exact ((grow_mem.mp b).resolve_right fun m => n (h.2 _ g m)).1 ▸ u

omit [Fintype V] in
theorem no_singleton (n : i ∉ A) (h : P ∈ inside A d) (B : Set V) :
    {i} ∉ grow i B '' P := by
  rintro ⟨C,k,e⟩
  obtain ⟨j,l⟩ := h.1.1.1 _ k
  have a : j ∈ ({i} : Set V) := e ▸ (show j ∈ grow i B C from grow_mem.mpr (.inr l))
  exact n ((show j = i from a) ▸ h.2 _ k l)

#print axioms cut_grow
#print axioms grow_mem
#print axioms enlarge
#print axioms destination
#print axioms no_singleton

end Contrast.Binary

end GaloisForLFunctions.HTGeometry.Distinctions
