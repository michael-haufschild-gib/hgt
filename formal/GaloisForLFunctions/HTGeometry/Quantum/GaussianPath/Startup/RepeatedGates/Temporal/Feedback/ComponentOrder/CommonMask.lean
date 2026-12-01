import GaloisForLFunctions.HTGeometry.Quantum.GaussianPath.Startup.RepeatedGates.Temporal.Feedback.ComponentOrder.Certificates
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Finset.Powerset
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-! # One common assignment satisfies a positive fraction of bounded certificates -/

open Finset
namespace GaloisForLFunctions.HTGeometry.RepeatedGates.Temporal.Feedback.ComponentOrder
noncomputable section

private def mask (A : Finset ℕ) (i : ℕ) := decide (i∈A)

private theorem cylinder_size {n k : ℕ} {P : (ℕ→Bool) → Prop} (h : Forces n k P)
    [DecidablePred (fun A : Finset ℕ => P (mask A))] :
    2^n≤2^k*(((range n).powerset.filter (fun A => P (mask A))).card) := by
  classical
  obtain ⟨F,hF,a,hk,hforce⟩ := h
  let G := range n \ F
  let T := F.filter (fun i => a i=true)
  let f (A : Finset ℕ) := A∪T
  have hGT : Disjoint G T := (sdiff_disjoint : Disjoint (range n \ F) F).mono_right (filter_subset ..)
  have hrecover (A) (hA : A∈G.powerset) : f A ∩ G=A := by
    ext i
    constructor
    · intro hi
      obtain ⟨h₁,h₂⟩ := mem_inter.mp hi
      exact (mem_union.mp h₁).resolve_right (disjoint_left.mp hGT h₂)
    · exact fun hi => mem_inter.mpr ⟨mem_union_left _ hi,mem_powerset.mp hA hi⟩
  have himg : (G.powerset.image f).card=G.powerset.card :=
    card_image_of_injOn (fun A hA B hB he => (hrecover A hA).symm.trans ((congrArg (· ∩ G) he).trans (hrecover B hB)))
  have hsub : G.powerset.image f⊆(range n).powerset.filter fun A => P (mask A) := by
    intro B hB
    obtain ⟨A,hA,rfl⟩ := mem_image.mp hB
    have hs : A⊆G := mem_powerset.mp hA
    refine mem_filter.mpr ⟨mem_powerset.mpr (union_subset (hs.trans sdiff_subset) ((filter_subset ..).trans hF)),hforce _ ?_⟩
    intro i hi
    have hnot : i∉A := fun hA => (mem_sdiff.mp (hs hA)).2 hi
    simp only [mask,f,T,mem_union,mem_filter,hnot,false_or,hi,true_and]
    cases a i <;> rfl
  have hcount := card_le_card hsub
  rw [himg,card_powerset] at hcount
  have hsize : G.card+F.card=n := (card_sdiff_add_card_eq_card hF).trans (card_range n)
  calc
    2^n = 2^F.card*2^G.card := by rw [←Nat.pow_add,Nat.add_comm,hsize]
    _ ≤ _ := Nat.mul_le_mul (Nat.pow_le_pow_right (by decide) hk) hcount

/-- Double counting partial assignments produces one order satisfying
at least one test in two to the power of the maximum bit count. -/
theorem common_certificate_mask {J : Type*} (S : Finset J) (P : J → (ℕ→Bool) → Prop)
    {n k : ℕ} (h : ∀ j∈S, Forces n k (P j)) :
    ∃ b : ℕ→Bool, ∃ A⊆S, (∀ j∈A, P j b) ∧ S.card≤2^k*A.card := by
  classical
  let D := (range n).powerset
  let A (B : Finset ℕ) := S.filter fun j => P j (mask B)
  let F (j : J) := D.filter fun B => P j (mask B)
  have hn : D.Nonempty := ⟨∅,mem_powerset.mpr (empty_subset _)⟩
  obtain ⟨B,hB,hmax⟩ := D.exists_max_image (fun B => (A B).card) hn
  refine ⟨mask B,A B,filter_subset ..,fun j hj => (mem_filter.mp hj).2,?_⟩
  have hsum : ∑ j∈S, (F j).card=∑ T∈D, (A T).card := by
    simp only [F,A,card_filter]
    rw [sum_comm]
  have hbound : S.card*2^n≤2^k*(D.card*(A B).card) := calc
    _ = ∑ _j∈S, 2^n := by simp
    _ ≤ ∑ j∈S, 2^k*(F j).card := sum_le_sum (fun j hj => cylinder_size (h j hj))
    _ = 2^k*(∑ T∈D, (A T).card) := by rw [←mul_sum,hsum]
    _ ≤ _ := Nat.mul_le_mul_left _ ((sum_le_sum (fun j hj => hmax j hj)).trans_eq (by simp))
  have hcard : D.card=2^n := by simp [D]
  rw [hcard] at hbound
  have hpos : 0<(2:ℕ)^n := Nat.pow_pos (by decide)
  exact Nat.le_of_mul_le_mul_right (hbound.trans_eq (by ac_rfl)) hpos

#print axioms common_certificate_mask
end
end GaloisForLFunctions.HTGeometry.RepeatedGates.Temporal.Feedback.ComponentOrder
