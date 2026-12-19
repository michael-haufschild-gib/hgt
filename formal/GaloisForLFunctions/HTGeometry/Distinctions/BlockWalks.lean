import GaloisForLFunctions.HTGeometry.Distinctions.ComplementForest

/-!
# The geometry of complementary blocks

Joining each block to its complement creates one edge. The next
block of a walk lies strictly inside the previous block unless
the walk immediately returns. This forbids every reduced cycle.
Each block at a branching vertex must already be infinite.
-/

open scoped Classical
noncomputable section

namespace GaloisForLFunctions.HTGeometry.Distinctions

namespace Observations

open Records Laws

namespace Blocks

variable {X : Type*} {W D : Set (Setoid X)} {s t r : Setoid X} {A B C : Set X}

def Edge (W : Set (Setoid X)) (s t : Setoid X) (A : Set X) :=
  s ∈ W ∧ t ∈ W ∧ Has s A ∧ Has t Aᶜ

theorem Edge.rev (i : Edge W s t A) : Edge W t s Aᶜ :=
  ⟨i.2.1,i.1,i.2.2.2,by rw [compl_compl]; exact i.2.2.1⟩

namespace Forest
variable (k : Forest W)
include k

theorem neighbor (i : s ∈ W) (a : Has s A) : ∃! t, Edge W s t A := by
  obtain ⟨t,j,b⟩ := k.2.2 _ ⟨_,i,a⟩
  exact ⟨t,⟨i,j,a,b⟩,fun _ u => k.1.eq u.2.1 j u.2.2.2 b⟩

theorem distinct (d : Edge W s t A) : s ≠ t := by
  rintro rfl
  exact k.2.1 _ d.1 (d.2.2.1.two d.2.2.2)

theorem label (d : Edge W s t A) (e : Edge W s t B) : A = B := by
  by_contra n
  have i := (d.2.2.1.equal_or_disjoint e.2.2.1).resolve_left n
  have j := (d.2.2.2.equal_or_disjoint e.2.2.2).resolve_left (fun p => n (compl_injective p))
  have w : Aᶜ = B := Set.ext fun _ => ⟨fun a => by_contra fun b => Set.disjoint_left.mp j a b,
    fun b a => Set.disjoint_left.mp i a b⟩
  exact k.2.1 _ d.1 (d.2.2.1.two (w.symm ▸ e.2.2.1))

theorem reverse_iff (d : Edge W s t A) (e : Edge W t r B) : B = Aᶜ ↔ r = s := by
  refine ⟨fun w => ?_,?_⟩
  · subst B
    exact k.1.eq e.2.1 d.1 e.2.2.2 (by rw [compl_compl]; exact d.2.2.1)
  rintro rfl
  exact k.label e d.rev

theorem smaller (d : Edge W s t A) (e : Edge W t r B) (n : B ≠ Aᶜ) : B ⊂ A := by
  have l := (e.2.2.1.equal_or_disjoint d.2.2.2).resolve_left n
  apply Set.ssubset_iff_subset_ne.mpr
  refine ⟨fun _ p => by_contra fun v => Set.disjoint_left.mp l p v,?_⟩
  rintro rfl
  exact k.2.1 _ d.2.1 (e.2.2.1.two d.2.2.2)

theorem descends (i : Used W A) : ∃ B, Used W B ∧ B ⊂ A := by
  obtain ⟨s,j,a⟩ := i
  obtain ⟨t,d,_⟩ := k.neighbor j a
  obtain ⟨x,u⟩ := a.nonempty
  obtain ⟨r,e,_⟩ := k.neighbor d.2.1 (show Has t (cell t x) from ⟨x,rfl⟩)
  exact ⟨_,⟨_,d.2.1,e.2.2.1⟩,k.smaller d e
    (fun w => (show x ∈ Aᶜ by rw [← w]; exact self _ _) u)⟩

theorem infinite_block (i : Used W A) : A.Infinite := by
  intro g
  have l (n : ℕ) (a : Set X) (f : a.Finite) (j : Used W a) : n ≤ a.ncard := by
    induction n generalizing a with
    | zero => exact Nat.zero_le _
    | succ n ih =>
      obtain ⟨b,m,p⟩ := k.descends j
      exact Nat.succ_le_of_lt (lt_of_le_of_lt (ih b (f.subset p.1) m) (Set.ncard_lt_ncard p f))
  exact Nat.not_succ_le_self _ (l _ A g i)

theorem infinite_complement (i : Used W A) : Aᶜ.Infinite :=
  k.infinite_block (k.2.2 _ i)

end Forest

/-- Walks of positive length with no immediate reversal. -/
inductive Walk (W : Set (Setoid X)) : Setoid X → Setoid X → Set X → Set X → Prop where
  | single {s t : Setoid X} {A : Set X} : Edge W s t A → Walk W s t A A
  | extend {s t r : Setoid X} {A B C : Set X} :
      Walk W s t A B → Edge W t r C → C ≠ Bᶜ → Walk W s r A C

theorem Walk.first (p : Walk W s t A B) : s ∈ W ∧ Has s A := by
  induction p with
  | single d => exact ⟨d.1,d.2.2.1⟩
  | extend _ _ _ ih => exact ih

theorem Walk.last (p : Walk W s t A B) : ∃ r, Edge W r t B := by
  cases p with
  | single d => exact ⟨_,d⟩
  | extend _ d _ => exact ⟨_,d⟩

theorem Walk.nested (p : Walk W s t A B) (k : Forest W) : B ⊆ A := by
  induction p with
  | single _ => exact Set.Subset.refl _
  | extend q d n ih =>
    obtain ⟨_,e⟩ := q.last
    exact (k.smaller e d n).1.trans ih

theorem Walk.no_cycle (p : Walk W s t A B) (k : Forest W) : s ≠ t := by
  rintro rfl
  obtain ⟨_,d⟩ := p.last
  have u := p.nested k
  have h : A ≠ Bᶜ := by
    obtain ⟨x,i⟩ := d.2.2.1.nonempty
    exact fun w => (show x ∈ Bᶜ from w ▸ u i) i
  have j := (p.first.2.equal_or_disjoint d.2.2.2).resolve_left h
  have e : A = B := Set.Subset.antisymm (fun _ i =>
    by_contra fun l => Set.disjoint_left.mp j i l) u
  exact k.2.1 _ p.first.1 (p.first.2.two (e.symm ▸ d.2.2.2))

theorem Exact.finite [Finite X] [Nonempty X] (h : Exact D) : D = binary X := by
  apply h.1.exact
  intro s i
  by_contra l
  obtain ⟨x⟩ := ‹Nonempty X›
  exact h.forest.infinite_block (show Used (branching D) (cell s x) from
    ⟨_,⟨i,l⟩,x,rfl⟩) (Set.toFinite _)

theorem finite_determined {E : Type*} [Finite E] {C : Set (Set E)} (h : Positive C) :
    Determined C ↔ Negative C := by
  letI := h.many
  refine ⟨fun w => ?_,determines h⟩
  have d : Exact (experiments h.slots C) := ⟨full h,(determined_iff h).mp w⟩
  exact (negative_iff h).mpr d.finite.le

#print axioms Forest.neighbor
#print axioms Forest.distinct
#print axioms Forest.label
#print axioms Forest.reverse_iff
#print axioms Forest.smaller
#print axioms Forest.infinite_block
#print axioms Walk.nested
#print axioms Walk.no_cycle
#print axioms Exact.finite
#print axioms finite_determined

end Blocks

end Observations

end GaloisForLFunctions.HTGeometry.Distinctions
