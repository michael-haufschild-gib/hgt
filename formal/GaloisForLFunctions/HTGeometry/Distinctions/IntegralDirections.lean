import GaloisForLFunctions.HTGeometry.Distinctions.BalanceEquations

/-!
# A finite list of integral directions

Start with coordinate units and include the lifts of the same
construction for every possible elimination. Every nonzero positive
solution contains the support of a nonzero signed integral solution
from this list. Depth is bounded by the size of the support.
-/

open scoped Classical
noncomputable section

namespace GaloisForLFunctions.HTGeometry.Distinctions

namespace Contrast

open Records Laws

namespace Balance

open Finset

variable {J K R : Type*} [Fintype J] [AddCommGroup R] {A : K → J → ℤ}
  {x z : J → R} {y : J → ℤ} {i j : J} {k : K}

variable [Fintype K]

def trials (A : K → J → ℤ) : ℕ → Finset (J → ℤ)
  | 0 => ∅
  | n+1 => (univ.image fun i => spike i (1 : ℤ)) ∪
      univ.biUnion (fun k => univ.biUnion (fun i =>
        (trials (strike A k i) n).image (restore A k i)))

theorem unit_trial (A : K → J → ℤ) (i : J) (n : ℕ) :
    spike i (1 : ℤ) ∈ trials A (n+1) := by
  rw [trials]
  exact mem_union.mpr (Or.inl (mem_image.mpr ⟨i,mem_univ _,rfl⟩))

theorem lift_trial {n : ℕ} (q : y ∈ trials (strike A k i) n) :
    restore A k i y ∈ trials A (n+1) := by
  rw [trials]
  exact mem_union.mpr (Or.inr (mem_biUnion.mpr ⟨k,mem_univ _,mem_biUnion.mpr
    ⟨i,mem_univ _,mem_image.mpr ⟨_,q,rfl⟩⟩⟩))

omit [Fintype J] in
theorem used_erase (x : J → R) (i : J) :
    used (eraseAt x i) = used x \ {i} := by
  ext j
  by_cases t : i = j
  · subst j; simp [used,eraseAt]
  simp [used,eraseAt,t,Ne.symm t]

omit [Fintype K] in
theorem restore_support (p : x i ≠ 0) (q : used y ⊆ used (eraseAt x i)) :
    used (restore A k i y) ⊆ used x := by
  rw [used_erase] at q
  intro j n
  by_cases t : i = j
  · exact t ▸ p
  refine (q (show j ∈ used y from ?_)).1
  intro e
  apply n
  rw [restore,Pi.sub_apply,Pi.smul_apply,spike,if_neg t,e,smul_zero,sub_zero]

omit [Fintype K] in
theorem survives (p : A k i ≠ 0) (q : used y ⊆ used (eraseAt x i))
    (u : (used y).Nonempty) : (used (restore A k i y)).Nonempty := by
  obtain ⟨j,a⟩ := u
  rw [used_erase] at q
  have t : i ≠ j := Ne.symm (q a).2
  refine ⟨j,?_⟩
  change restore A k i y j ≠ 0
  rw [restore,Pi.sub_apply,Pi.smul_apply,spike,if_neg t,sub_zero,zsmul_eq_mul,Int.cast_id]
  exact mul_ne_zero p a

variable [LinearOrder R] [IsOrderedAddMonoid R]

omit [Fintype K] in
theorem remains (s : Balanced A x) (h : 0 < x i) (p : A k i ≠ 0) :
    (used (eraseAt x i)).Nonempty := by
  by_contra n
  have e : x = spike i (x i) := by
    funext j
    by_cases t : i = j
    · subst j; rw [spike,if_pos rfl]
    rw [spike,if_neg t]
    exact by_contra fun q => n ⟨j,show eraseAt x i j ≠ 0 from by rw [eraseAt,if_neg t]; exact q⟩
  have g := s k
  rw [e,test_spike] at g
  rcases lt_or_gt_of_ne p with l|l
  · have m := zsmul_pos h (neg_pos.mpr l)
    rw [neg_zsmul,g,neg_zero] at m
    exact lt_irrefl _ m
  exact (zsmul_pos h l).ne' g

theorem signed_trial {n : ℕ} (s : Balanced A x) (p : ∀ i, 0 ≤ x i)
    (u : (used x).Nonempty) (m : (used x).ncard ≤ n) :
    ∃ y ∈ trials A n, Balanced A y ∧ (used y).Nonempty ∧ used y ⊆ used x := by
  induction n generalizing A x with
  | zero => exact (((Set.ncard_pos).mpr u).not_ge m).elim
  | succ n ih =>
    obtain ⟨i,h⟩ := u
    by_cases d : ∃ k, A k i ≠ 0
    · obtain ⟨k,e⟩ := d
      have a : used (eraseAt x i) ⊂ used x := by
        rw [used_erase]
        exact ⟨fun _ t => t.1,fun g => (g h).2 rfl⟩
      have b : ∀ j, 0 ≤ eraseAt x i j := fun j => by
        unfold eraseAt
        split
        · exact le_rfl
        exact p j
      have l := remains s (lt_of_le_of_ne (p i) (Ne.symm h)) e
      have c := Nat.le_of_lt_succ (lt_of_lt_of_le (Set.ncard_lt_ncard a) m)
      obtain ⟨y,q,t,v,g⟩ := ih (s.strike_out k i) b l c
      exact ⟨_,lift_trial q,t.restore,survives e g v,restore_support h g⟩
    have z (k : K) : A k i = 0 := by_contra fun e => d ⟨k,e⟩
    refine ⟨_,unit_trial A i n,fun k => by rw [test_spike,z,zero_smul],⟨i,?_⟩,?_⟩
    · change spike i (1 : ℤ) i ≠ 0
      rw [spike,if_pos rfl]; exact one_ne_zero
    intro j b
    have e : i = j := by_contra fun t => b (if_neg t)
    exact e ▸ h

#print axioms unit_trial
#print axioms lift_trial
#print axioms restore_support
#print axioms survives
#print axioms remains
#print axioms signed_trial

end Balance

end Contrast

end GaloisForLFunctions.HTGeometry.Distinctions
