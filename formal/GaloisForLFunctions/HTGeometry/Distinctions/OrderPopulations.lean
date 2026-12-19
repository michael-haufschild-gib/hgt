import GaloisForLFunctions.HTGeometry.Distinctions.LabelErasure

/-!
# Population is visible in the order alone

The number of atomic losses detected by an unnamed question
is its valency. It determines the smaller answer population
uniquely. The weight of a sum sees the distance up to reflection.
-/

open scoped Classical
noncomputable section

namespace GaloisForLFunctions.HTGeometry.Distinctions

namespace Motion

open Finset
open scoped Matrix

open Records Observations

variable {X : Type*} [Fintype X] [DecidableEq X] {k i j : ℕ}

def weight (p : Bit X) := (plot p.obs).ncard

omit [DecidableEq X] in
theorem weight_cut (S : Set X) : weight (Bit.cut S) = valency (Fintype.card X) S.ncard := by
  change (plot (questionOf S)).ncard = _
  rw [plot_apart (OrderIso.refl _)]
  change (apart _ (questionOf S)).ncard = _
  rw [apart_question,cut_size,Set.ncard_compl,Nat.card_eq_fintype_card]
  rfl

omit [DecidableEq X] in
theorem weight_state (s : State X k) : weight (forget s) = valency (Fintype.card X) k := by
  rw [forget,weight_cut,Set.ncard_coe_finset,s.property]

theorem collision {n : ℕ} (a : i ≤ n) (b : j ≤ n) :
    valency n i = valency n j ↔ i = j ∨ i+j = n := by
  have t (x : ℕ) (p : x ≤ n) : (valency n x : ℤ) = (x : ℤ) * (n - x) := by
    rw [valency,Nat.cast_mul,Nat.cast_sub p]
  have h : ((valency n i : ℤ) - valency n j) = (i-j : ℤ) * ((n : ℤ) - i - j) := by
    rw [t i a,t j b]; ring
  have g : valency n i = valency n j ↔ ((valency n i : ℤ) - valency n j) = 0 := by
    rw [sub_eq_zero,Nat.cast_inj]
  rw [g,h,mul_eq_zero]
  omega

omit [DecidableEq X] in
theorem smaller_side (p : Bit X) :
    ∃ k, 2*k ≤ Fintype.card X ∧ ∃ s : State X k, forget s = p := by
  obtain ⟨S,rfl⟩ := p.covers
  have m := Set.ncard_add_ncard_compl S
  rw [Nat.card_eq_fintype_card] at m
  have aux (T : Set X) (l : 2*T.ncard ≤ Fintype.card X) (e : Bit.cut T = Bit.cut S) :
      ∃ k, 2*k ≤ Fintype.card X ∧ ∃ s : State X k, forget s = Bit.cut S := by
    have c : T.toFinset.card = T.ncard := by
      rw [← Set.ncard_coe_finset,Set.coe_toFinset]
    refine ⟨_,l,⟨_,c⟩,?_⟩
    change Bit.cut (T.toFinset : Set X) = _
    rw [Set.coe_toFinset,e]
  by_cases g : S.ncard ≤ Sᶜ.ncard
  · exact aux S (by omega) rfl
  exact aux Sᶜ (by omega) ((Bit.cut_eq _ _).mpr (.inr rfl))

omit [DecidableEq X] in
theorem sector (p : Bit X) (m : 2*k ≤ Fintype.card X) :
    weight p = valency (Fintype.card X) k ↔ ∃ s : State X k, forget s = p := by
  constructor
  · intro h
    obtain ⟨j,l,s,rfl⟩ := smaller_side p
    rw [weight_state,collision (by omega) (by omega)] at h
    have e : j = k := by omega
    subst j
    exact ⟨s,rfl⟩
  rintro ⟨s,rfl⟩
  exact weight_state s

omit [DecidableEq X] in
theorem unique_sector (p : Bit X) :
    ∃! k, 2*k ≤ Fintype.card X ∧ weight p = valency (Fintype.card X) k := by
  obtain ⟨k,l,s,rfl⟩ := smaller_side p
  refine ⟨k,⟨l,weight_state s⟩,?_⟩
  rintro j ⟨m,h⟩
  rw [weight_state,collision (by omega) (by omega)] at h
  omega

theorem sum_size (s t : State X k) :
    weight (forget s + forget t) = valency (Fintype.card X) (2*gap s t) := by
  have u : toggle (s.val : Set X) t.val = changed (answer s) (answer t) := by
    ext x
    rw [mem_toggle]
    change _ ↔ (x ∈ t.val) ≠ (x ∈ s.val)
    rw [ne_eq,eq_iff_iff,iff_comm (a := x ∈ t.val)]
    exact Iff.rfl
  rw [forget,forget,Bit.add_cut,weight_cut,u,size]

theorem distance_collision (s t u v : State X k) :
    weight (forget s + forget t) = weight (forget u + forget v) ↔
      gap s t = gap u v ∨ 2 * (gap s t + gap u v) = Fintype.card X := by
  have a := gap_le s t
  have b := gap_le u v
  have c := gap_bound s t
  have d := gap_bound u v
  rw [sum_size,sum_size,collision (by omega) (by omega)]
  omega

#print axioms weight_cut
#print axioms collision
#print axioms smaller_side
#print axioms sector
#print axioms unique_sector
#print axioms sum_size
#print axioms distance_collision

end Motion

end GaloisForLFunctions.HTGeometry.Distinctions
