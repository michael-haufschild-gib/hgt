import GaloisForLFunctions.HTGeometry.Distinctions.BranchRigidity

/-!
# What survives after cancellations

Keep just those histories whose full answer class has nonzero
total. On this support of a minimal detection every reading is
indispensable everywhere, regardless of extra neutral histories.
-/

open scoped Classical
noncomputable section

namespace GaloisForLFunctions.HTGeometry.Distinctions

namespace Contrast

open Records Laws

variable {I X R : Type*} [Fintype X] [AddCommGroup R]
  {F : I → Setoid X} {w : X → R} {A B : Set I} {o : X}

def live (F : I → Setoid X) (w : X → R) (A : Set I) :=
  {x | total w (block F A x) ≠ 0}

theorem live_inside {C : Set X} (r : Readable F A C) (u : total w C ≠ 0) :
    ∃ x ∈ C, x ∈ live F w A := by
  let v (x : X) := if x ∈ C then w x else 0
  have det : Detects F v A := by
    apply detects_iff.mpr
    refine ⟨Set.univ,fun _ _ _ => Iff.rfl,?_⟩
    simpa only [total,Set.mem_univ,ite_true,v] using u
  obtain ⟨x,k⟩ := det
  have a : x ∈ C := by
    by_contra m
    apply k
    apply Finset.sum_eq_zero
    intro y _
    by_cases p : y ∈ block F A x
    · rw [if_pos p]
      exact if_neg (mt (r _ _ p).mpr m)
    exact if_neg p
  refine ⟨x,a,?_⟩
  have e : total v (block F A x) = total w (block F A x) := by
    apply Finset.sum_congr rfl
    intro y _
    by_cases p : y ∈ block F A x
    · rw [if_pos p,if_pos p]
      exact if_pos ((r _ _ p).mp a)
    rw [if_neg p,if_neg p]
  exact fun t => k (e.trans t)

omit [Fintype X] in
theorem readable_block (l : B ⊆ A) (F : I → Setoid X) (o : X) :
    Readable F A (block F B o) :=
  fun _ _ k => ⟨fun t i p => (F i).trans (t i p) (k _ (l p)),
    fun t i p => (F i).trans (t i p) ((F i).symm (k _ (l p)))⟩

namespace Essential
variable (h : Essential F w A)
include h

theorem branches : Branches F A (live F w A) := by
  intro x u i
  let B := A \ {i.val}
  let D := block F B x
  let C := block F A x
  have sub : B ⊆ A := Set.sdiff_subset
  have g : C ⊆ D := fun _ q j t => q j (sub t)
  have r : Readable F A (D \ C) := fun y z e =>
    and_congr (readable_block sub F x _ _ e)
      (not_congr (readable_block Set.Subset.rfl F x _ _ e))
  have w0 : total w D = 0 := by_contra fun k => (h.2 B sub ⟨x,k⟩ i.property).2 rfl
  have union : C ∪ (D \ C) = D := by
    ext y
    simp only [Set.mem_union,Set.mem_sdiff]
    have t : y ∈ C → y ∈ D := fun l => g l
    tauto
  rw [← union,total_union _ (Set.disjoint_left.mpr fun _ t l => l.2 t)] at w0
  have k : total w (D \ C) ≠ 0 := by
    intro j
    rw [j,add_zero] at w0
    exact u w0
  obtain ⟨y,⟨p,q⟩,m⟩ := live_inside r k
  exact ⟨y,m,p,fun e => q (full_of_missing i p e)⟩

theorem persists : live F w A ⊆ core F A := (greatest F A).2 h.branches

theorem size : 2 ^ Nat.card A ≤ (live F w A).ncard := by
  obtain ⟨x,p⟩ := h.1
  exact h.branches.size (o := x) p (Set.toFinite _)

theorem minimum :
    (live F w A).ncard = 2 ^ Nat.card A ↔
      (∀ x ∈ live F w A, ∀ y ∈ live F w A, y ∈ block F A x → x = y) ∧
      (∀ i : A, Narrow (Setoid.comap (Subtype.val : live F w A → X) (F i.val))) := by
  obtain ⟨x,p⟩ := h.1
  exact h.branches.equality (o := x) p (Set.toFinite _)

end Essential

#print axioms live_inside
#print axioms Essential.branches
#print axioms Essential.persists
#print axioms Essential.size
#print axioms Essential.minimum

end Contrast

end GaloisForLFunctions.HTGeometry.Distinctions
