import GaloisForLFunctions.HTGeometry.Distinctions.MinimalDetection

/-!
# A minimal discrepancy forces every binary pattern

Mark an attained joint answer, retaining just agreement with
that answer separately at each reading. Deleting one reading
kills the discrepancy on the union of its two possible lifts.
Consequently the differences alternate with parity, even when
the original readings had unrestricted answer sets.
-/

open scoped Classical
noncomputable section

namespace GaloisForLFunctions.HTGeometry.Distinctions

namespace Contrast

open Records Laws

variable {I X R : Type*} [Fintype X] [AddCommGroup R]
  {F : I → Setoid X} {w : X → R} {A B : Set I} {o : X}

def pattern (F : I → Setoid X) (A : Set I) (o x : X) : Set A :=
  {i | ¬F i.val o x}

def cell (F : I → Setoid X) (A : Set I) (o : X) (D : Set A) :=
  {x | pattern F A o x = D}

def excess (F : I → Setoid X) (w : X → R) (A : Set I) (o : X) (D : Set A) :=
  total w (cell F A o D)

omit [Fintype X] in
theorem zero_pattern (F : I → Setoid X) (A : Set I) (o : X) :
    cell F A o ∅ = block F A o := by
  ext x
  change pattern F A o x = ∅ ↔ _
  rw [Set.eq_empty_iff_forall_notMem]
  exact ⟨fun h i l => by_contra (h ⟨i,l⟩),fun h i v => v (h _ i.property)⟩

def SameExcept {J : Type*} (i : J) (S T : Set J) :=
  ∀ j, j ≠ i → (j ∈ S ↔ j ∈ T)

theorem two_lifts {J : Type*} (i : J) (S T : Set J) :
    SameExcept i S T ↔ S = T ∨ S = toggle {i} T := by
  constructor
  · intro h
    by_cases e : i ∈ S ↔ i ∈ T
    · exact .inl (Set.ext fun j => by
        by_cases n : j = i
        · rwa [n]
        exact h j n)
    right
    ext j
    rw [mem_toggle,Set.mem_singleton_iff]
    by_cases n : j = i
    · subst j
      tauto
    rw [h j n]
    tauto
  rintro (rfl|rfl) j n
  · exact Iff.rfl
  rw [mem_toggle,Set.mem_singleton_iff]
  tauto

theorem changed_bit {J : Type*} (i : J) (S : Set J) : toggle {i} S ≠ S := by
  intro e
  have h := Set.ext_iff.mp e i
  rw [mem_toggle,Set.mem_singleton_iff] at h
  tauto

omit [Fintype X] in
theorem coarser (F : I → Setoid X) (o : X) (i : A) (D : Set A) :
    Readable F (A \ {i.val}) (cell F A o D ∪ cell F A o (toggle {i} D)) := by
  intro x y h
  have f (j : A) (n : j ≠ i) :
      j ∈ pattern F A o x ↔ j ∈ pattern F A o y := by
    have w : F j.val x y := h _ ⟨j.property,fun p => n (Subtype.ext p)⟩
    exact not_congr ⟨fun q => (F _).trans q w,fun q => (F _).trans q ((F _).symm w)⟩
  simp only [Set.mem_union,cell,Set.mem_setOf_eq,← two_lifts]
  exact ⟨fun p j n => (f j n).symm.trans (p j n),fun p j n => (f j n).trans (p j n)⟩

theorem total_union {C D : Set X} (w : X → R) (h : Disjoint C D) :
    total w (C ∪ D) = total w C + total w D := by
  unfold total
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro x _
  by_cases i : x ∈ C
  · simp only [Set.mem_union,i,true_or,if_true,if_neg (Set.disjoint_left.mp h i),add_zero]
  simp only [Set.mem_union,i,false_or,if_false,zero_add]

namespace Essential

variable (d : Essential F w A)
include d

theorem adjacent (o : X) (i : A) (D : Set A) :
    excess F w A o (toggle {i} D) = -excess F w A o D := by
  have h : ¬Detects F w (A \ {i.val}) :=
    fun h => (d.2 _ Set.sdiff_subset h i.property).2 rfl
  have n := invisible h (coarser F o i D)
  have r : Disjoint (cell F A o D) (cell F A o (toggle {i} D)) :=
    Set.disjoint_left.mpr fun _ a b => changed_bit i D (b.symm.trans a)
  rw [total_union _ r,add_comm] at n
  exact add_eq_zero_iff_eq_neg.mp n

theorem alternating (o : X) (D : Set A) :
    excess F w A o D =
      if Even D.ncard then total w (block F A o) else -total w (block F A o) := by
  haveI : Finite A := d.finite
  have t := Set.toFinite D
  induction D,t using Set.Finite.induction_on with
  | empty =>
    rw [excess,zero_pattern,Set.ncard_empty,if_pos (show Even 0 from ⟨0,rfl⟩)]
  | @insert i S n u ih =>
    rw [Set.ncard_insert_of_notMem n u,insert_toggle n,d.adjacent,ih]
    by_cases h : Even S.ncard <;> simp [Nat.even_add_one,h]

theorem onto (a : total w (block F A o) ≠ 0) :
    Function.Surjective (pattern F A o) := by
  intro D
  have t : excess F w A o D ≠ 0 := by
    rw [d.alternating]
    split
    · exact a
    exact neg_ne_zero.mpr a
  exact by_contra fun h => t (Finset.sum_eq_zero fun x _ => if_neg fun r => h ⟨x,r⟩)

theorem first (a : total w (block F A o) ≠ 0) (i : A) :
    First (fun x => i ∈ pattern F A o x) := by
  obtain ⟨x,p⟩ := d.onto a {i}
  refine question_first.mpr ⟨⟨x,?_⟩,o,?_⟩
  · change i ∈ pattern F A o x
    rw [p]; exact rfl
  exact fun k => k ((F _).refl o)

end Essential

#print axioms two_lifts
#print axioms coarser
#print axioms Essential.adjacent
#print axioms Essential.alternating
#print axioms Essential.onto
#print axioms Essential.first

end Contrast

end GaloisForLFunctions.HTGeometry.Distinctions
