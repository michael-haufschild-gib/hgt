import GaloisForLFunctions.HTGeometry.Distinctions.AnswerMotion
import Mathlib.Data.Finset.Powerset

/-!
# The metric intervals of a first distinction

At fixed distance from a starting state, the only choices are
which answers to lose and which to acquire. Inside a shortest
interval both choices are restricted by the endpoint. The same
calculation counts every sphere and the steps away from a target.
-/

open scoped Classical
noncomputable section

namespace GaloisForLFunctions.HTGeometry.Distinctions

namespace Motion

open Finset

variable {X : Type*} [DecidableEq X] {k i : ℕ}
  {s t u : State X k} {A B : Finset X}

theorem triangle (s u t : State X k) : gap s t ≤ gap s u + gap u t := by
  have j : Disjoint (s.val \ u.val) (u.val \ t.val) :=
    disjoint_left.mpr fun _ l r => (mem_sdiff.mp l).2 (mem_sdiff.mp r).1
  unfold gap
  rw [← card_union_of_disjoint j]
  apply card_le_card
  intro x v
  rw [mem_union,mem_sdiff,mem_sdiff]
  rw [mem_sdiff] at v
  tauto

theorem tight (s u t : State X k) :
    gap s u + gap u t = gap s t ↔
      s.val \ u.val ⊆ s.val \ t.val ∧ u.val \ s.val ⊆ t.val \ s.val := by
  have j : Disjoint (s.val \ u.val) (u.val \ t.val) :=
    disjoint_left.mpr fun _ l r => (mem_sdiff.mp l).2 (mem_sdiff.mp r).1
  have sub : s.val \ t.val ⊆ (s.val \ u.val) ∪ (u.val \ t.val) := by
    intro x v
    rw [mem_union,mem_sdiff,mem_sdiff]
    rw [mem_sdiff] at v
    tauto
  unfold gap
  rw [← card_union_of_disjoint j]
  constructor
  · intro h
    have z := eq_of_subset_of_card_le sub h.le
    refine ⟨fun x i => by rw [z]; exact mem_union.mpr (.inl i),?_⟩
    intro x l
    obtain ⟨a,b⟩ := mem_sdiff.mp l
    refine mem_sdiff.mpr ⟨?_,b⟩
    by_contra n
    have k : x ∈ s.val \ t.val := by
      rw [z]; exact mem_union.mpr (.inr (mem_sdiff.mpr ⟨a,n⟩))
    exact b (mem_sdiff.mp k).1
  rintro ⟨a,b⟩
  apply congrArg Finset.card
  apply Subset.antisymm _ sub
  intro x g
  rcases mem_union.mp g with i|i
  · exact a i
  obtain ⟨p,q⟩ := mem_sdiff.mp i
  exact mem_sdiff.mpr ⟨by_contra fun l => q (mem_sdiff.mp (b (mem_sdiff.mpr ⟨p,l⟩))).1,q⟩

/-- Keep the removed and added elements within prescribed sets. -/
abbrev band (s : State X k) (A B : Finset X) (i : ℕ) :=
  {u : State X k // gap s u = i ∧ s.val \ u.val ⊆ A ∧ u.val \ s.val ⊆ B}

theorem rebuild (s u : State X k) :
    (s.val \ (s.val \ u.val)) ∪ (u.val \ s.val) = u.val := by
  ext x
  simp only [mem_union,mem_sdiff]
  tauto

theorem remove_add (l : A ⊆ s.val) (r : Disjoint s.val B) :
    s.val \ ((s.val \ A) ∪ B) = A ∧ ((s.val \ A) ∪ B) \ s.val = B := by
  constructor <;> ext x <;> simp only [mem_union,mem_sdiff]
  all_goals
    have i : x ∈ A → x ∈ s.val := fun h => l h
    have j : x ∈ s.val → x ∉ B := fun h => disjoint_left.mp r h
    tauto

def options (s : State X k) (i : ℕ) (l : A ⊆ s.val) (r : Disjoint s.val B) :
    band s A B i ≃ ↥(A.powersetCard i) × ↥(B.powersetCard i) := by
  let f : band s A B i → ↥(A.powersetCard i) × ↥(B.powersetCard i) :=
    fun u => (⟨_,mem_powersetCard.mpr ⟨u.property.2.1,u.property.1⟩⟩,
      ⟨_,mem_powersetCard.mpr ⟨u.property.2.2,(gap_comm u.val s).trans u.property.1⟩⟩)
  apply Equiv.ofBijective f
  constructor
  · intro u v e
    have a : s.val \ u.val.val = s.val \ v.val.val := congrArg (fun z => z.1.val) e
    have b : u.val.val \ s.val = v.val.val \ s.val := congrArg (fun z => z.2.val) e
    apply Subtype.ext
    apply Subtype.ext
    exact (rebuild s u.val).symm.trans (by rw [a,b,rebuild])
  rintro ⟨⟨P,h⟩,⟨Q,g⟩⟩
  obtain ⟨p,c⟩ := mem_powersetCard.mp h
  obtain ⟨q,d⟩ := mem_powersetCard.mp g
  have a := Subset.trans p l
  have b : Disjoint s.val Q := disjoint_left.mpr fun _ z y => disjoint_left.mp r z (q y)
  have j : Disjoint (s.val \ P) Q :=
    disjoint_left.mpr fun _ z => disjoint_left.mp b (mem_sdiff.mp z).1
  have m : ((s.val \ P) ∪ Q).card = k := by
    rw [card_union_of_disjoint j,card_sdiff_of_subset a,d,← c,
      Nat.sub_add_cancel (card_le_card a),s.property]
  obtain ⟨e,w⟩ := remove_add a b
  let u : State X k := ⟨_,m⟩
  have x : s.val \ u.val = P := e
  have y : u.val \ s.val = Q := w
  refine ⟨⟨u,by rw [gap,x]; exact c,by rw [x]; exact p,by rw [y]; exact q⟩,?_⟩
  exact Prod.ext (Subtype.ext x) (Subtype.ext y)

variable [Fintype X]

theorem band_count (s : State X k) (i : ℕ) (l : A ⊆ s.val) (r : Disjoint s.val B) :
    Fintype.card (band s A B i) = A.card.choose i * B.card.choose i := by
  rw [Fintype.card_congr (options s i l r),Fintype.card_prod,Fintype.card_coe,
    Fintype.card_coe,card_powersetCard,card_powersetCard]

theorem count_congr {V : Type*} [Fintype V] {p q : V → Prop}
    [Fintype {x // p x}] [Fintype {x // q x}] (h : ∀ x, p x ↔ q x) :
    Fintype.card {x // p x} = Fintype.card {x // q x} :=
  Fintype.card_congr (Equiv.subtypeEquivRight h)

theorem interval_size (s t : State X k) (i : ℕ) :
    Fintype.card {u // gap s u = i ∧ gap s u + gap u t = gap s t} =
      (gap s t).choose i ^ 2 := by
  have a : s.val \ t.val ⊆ s.val := sdiff_subset
  have d : Disjoint s.val (t.val \ s.val) := disjoint_sdiff
  apply Eq.trans _ ((band_count s i a d).trans ?_)
  · apply count_congr
    intro u
    rw [tight]
  change (gap s t).choose i * (gap t s).choose i = _
  rw [gap_comm t,pow_two]

theorem sphere_size (s : State X k) (i : ℕ) :
    Fintype.card {u // gap s u = i} =
      k.choose i * (Fintype.card X - k).choose i := by
  have a : s.val ⊆ s.val := Subset.rfl
  have d : Disjoint s.val s.valᶜ :=
    disjoint_left.mpr fun _ j h => mem_compl.mp h j
  apply Eq.trans _ ((band_count s i a d).trans ?_)
  · apply count_congr
    intro u
    exact ⟨fun j => ⟨j,sdiff_subset,fun _ v => mem_compl.mpr (mem_sdiff.mp v).2⟩,And.left⟩
  rw [card_compl,s.property]

#print axioms triangle
#print axioms tight
#print axioms options
#print axioms band_count
#print axioms interval_size
#print axioms sphere_size

end Motion

end GaloisForLFunctions.HTGeometry.Distinctions
