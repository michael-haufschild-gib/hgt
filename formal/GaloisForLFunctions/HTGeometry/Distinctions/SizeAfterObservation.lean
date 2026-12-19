import GaloisForLFunctions.HTGeometry.Distinctions.CombiningRepeatedHistories

/-!
# A gap that can be read without knowing the histories

Use only totals on the finest observable classes.
Their absolute sum is the least possible variation
of any population with those observations. A small
visible difference has a unit cube representative.
-/

open scoped Classical
noncomputable section

namespace GaloisForLFunctions.HTGeometry.Distinctions

namespace Contrast

open Records Laws Observations

namespace Gap

variable {I X R : Type*} {F : I → Setoid X} {x y o : X} {i j : I}
  {A B : Set I} {C U V P Q : Set X} {d : ℕ}


variable [Fintype X] {z v : X → ℤ} {r : X → ZMod 2}

open Finset


def measured (F : I → Setoid X) (z : X → ℤ) :=
  ∑ C ∈ univ.image (block F Set.univ), (total z C).natAbs

theorem Equivalent.measured_eq (h : Equivalent F z v) : measured F z = measured F v := by
  apply sum_congr rfl
  intro C k
  obtain ⟨x,_,rfl⟩ := mem_image.mp k
  rw [h]

theorem by_rows (F : I → Setoid X) (z : X → ℤ) :
    volume z = ∑ C ∈ univ.image (block F Set.univ),
      ∑ x ∈ univ.filter (fun x => x ∈ C), (z x).natAbs := by
  have l : ∀ x ∈ (univ : Finset X), block F Set.univ x ∈ univ.image (block F Set.univ) :=
    fun x k => mem_image_of_mem _ k
  have p := sum_fiberwise_of_maps_to l (fun x => (z x).natAbs)
  refine p.symm.trans (sum_congr rfl ?_)
  intro C k
  obtain ⟨x,_,rfl⟩ := mem_image.mp k
  simp only [block_eq]

theorem row_bound (z : X → ℤ) (C : Set X) :
    (total z C).natAbs ≤ ∑ x ∈ univ.filter (fun x => x ∈ C), (z x).natAbs := by
  have k (s : Finset X) : (∑ x ∈ s, z x).natAbs ≤ ∑ x ∈ s, (z x).natAbs := by
    induction s using Finset.induction_on with
    | empty => simp
    | @insert x u n t =>
      rw [sum_insert n,sum_insert n]
      exact (Int.natAbs_add_le _ _).trans (Nat.add_le_add_left t _)
  rw [total,← sum_filter]
  exact k _

theorem measured_le (F : I → Setoid X) (z : X → ℤ) : measured F z ≤ volume z := by
  rw [by_rows F]
  exact sum_le_sum fun _ _ => row_bound _ _

theorem SeparateOn.visible (t : SeparateOn F (occupied z)) : measured F z = volume z := by
  rw [by_rows F]
  apply sum_congr rfl
  intro C k
  obtain ⟨o,_,rfl⟩ := mem_image.mp k
  rw [sum_filter]
  by_cases e : ∃ x ∈ occupied z, x ∈ block F Set.univ o
  · obtain ⟨x,a,b⟩ := e
    have r (y) (c : y ∈ occupied z) (g : y ∈ block F Set.univ o) : x = y :=
      t x a y c fun i => (F _).trans ((F _).symm (b i (Set.mem_univ _))) (g i (Set.mem_univ _))
    rw [total_isolated b r,sum_eq_single x]
    · rw [if_pos b]
    · intro y _ n
      split
      next g => rw [show z y = 0 from by_contra fun c => n (r y c g).symm]; rfl
      rfl
    exact fun l => (l (mem_univ _)).elim
  have b : total z (block F Set.univ o) = 0 := by
    apply sum_eq_zero
    intro x _
    split
    next g => exact by_contra fun n => e ⟨x,n,g⟩
    rfl
  rw [b]
  symm
  apply sum_eq_zero
  intro x _
  split
  next g => rw [show z x = 0 from by_contra fun n => e ⟨x,n,g⟩]; rfl
  rfl

theorem representative (F : I → Setoid X) (z : X → ℤ) :
    ∃ v, Equivalent F z v ∧ SeparateOn F (occupied v) ∧ occupied v ⊆ occupied z ∧
      volume v = measured F z := by
  suffices ∀ n : ℕ, ∀ u : X → ℤ, (occupied u).ncard < n →
      ∃ v, Equivalent F u v ∧ SeparateOn F (occupied v) ∧ occupied v ⊆ occupied u ∧
        volume v = measured F u from this _ z (Nat.lt_succ_self _)
  intro n
  induction n with
  | zero => exact fun _ r => (Nat.not_lt_zero _ r).elim
  | succ n ih =>
    intro u m
    by_cases k : SeparateOn F (occupied u)
    · exact ⟨u,.refl _ _,k,Set.Subset.rfl,k.visible.symm⟩
    unfold SeparateOn at k
    obtain ⟨x,a,y,b,t,l⟩ : ∃ x ∈ occupied u, ∃ y ∈ occupied u, (∀ i, F i x y) ∧ x ≠ y :=
      by_contra fun w => k (fun x a y b h => by_contra fun n => w ⟨x,a,y,b,h,n⟩)
    have h := merge_totals l u t
    have v := merge_fewer l a b
    obtain ⟨w,e,q,d,s⟩ := ih _ ((Set.ncard_lt_ncard v).trans_le (Nat.le_of_lt_succ m))
    exact ⟨w,h.trans e,q,d.trans v.1,s.trans h.measured_eq.symm⟩

theorem measured_gap (l : Quiet F z d) (p : Detects F z B) :
    3*2^d ≤ 2*measured F z ∨
      ∃ v A, Equivalent F z v ∧ A ⊆ B ∧ A.ncard = d ∧ Tight F v A ∧
        measured F z = 2^d ∧ ∀ x ∈ occupied v, (v x).natAbs = 1 := by
  obtain ⟨v,e,k,_,m⟩ := representative F z
  by_cases s : small v d
  · obtain ⟨A,u,g,t,r,w⟩ := any_order (e.quiet l) s k ((e.detects _).mp p)
    exact .inr ⟨v,A,e,u,g,t,m.symm.trans r,w⟩
  exact .inl (by rw [← m]; exact le_of_not_gt s)


#print axioms Equivalent.measured_eq
#print axioms by_rows
#print axioms row_bound
#print axioms measured_le
#print axioms SeparateOn.visible
#print axioms representative
#print axioms measured_gap

end Gap

end Contrast

end GaloisForLFunctions.HTGeometry.Distinctions
