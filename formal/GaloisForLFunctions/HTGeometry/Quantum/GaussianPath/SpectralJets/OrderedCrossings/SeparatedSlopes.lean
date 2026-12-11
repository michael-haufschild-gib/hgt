import GaloisForLFunctions.HTGeometry.Quantum.GaussianPath.SpectralJets.OrderedCrossings.IntegerFields
import Mathlib.Data.Fintype.Powerset

/-! # Distinct crossing times for all nonconstant Ising configurations -/

open Finset
namespace GaloisForLFunctions.HTGeometry.SpectralJets.OrderedCrossings
noncomputable section

/-- Positive bounded integer fields separate subset sums even after division
by an arbitrary prescribed positive integer attached to each subset. -/
theorem separated_fields (n : ℕ) (b : Finset (Fin (n+1))→ℕ) (hb : ∀ S, 0<b S) :
    ∃ h : Fin (n+1)→ℕ, (∀ i, 0<h i ∧ h i≤(2^(n+1))^2) ∧
      ∀ S T : Finset (Fin (n+1)), S≠T → b T*(∑ i∈S,h i) ≠ b S*(∑ i∈T,h i) := by
  classical
  let J := {p : Finset (Fin (n+1))×Finset (Fin (n+1)) // p.1≠p.2}
  let M := Fintype.card J+1
  let A (j : J) (i : Fin (n+1)) : ℤ :=
    (if i∈j.val.1 then (b j.val.2:ℤ) else 0)-(if i∈j.val.2 then (b j.val.1:ℤ) else 0)
  have hA (j : J) : ∃ i, A j i≠0 := by
    by_contra! hz
    apply j.property
    ext i
    have hh := hz i
    by_cases h₁ : i∈j.val.1 <;> by_cases h₂ : i∈j.val.2
    · exact iff_of_true h₁ h₂
    · simp only [A,if_pos h₁,if_neg h₂,sub_zero,Int.natCast_eq_zero] at hh
      exact (Nat.ne_of_gt (hb _) hh).elim
    · simp only [A,if_neg h₁,if_pos h₂,zero_sub,neg_eq_zero,Int.natCast_eq_zero] at hh
      exact (Nat.ne_of_gt (hb _) hh).elim
    · exact iff_of_false h₁ h₂
  obtain ⟨v,hv⟩ := avoiding_grid (M:=M) A hA (Nat.lt_succ_self _)
  let h (i : Fin (n+1)) := (v i).val
  have sep (S T : Finset (Fin (n+1))) (hST : S≠T) : b T*(∑ i∈S,h i) ≠ b S*(∑ i∈T,h i) := by
    let j : J := ⟨(S,T),hST⟩
    intro he
    apply hv j
    have hsum (U : Finset (Fin (n+1))) (y : ℤ) :
        ∑ i,(if i∈U then y else 0)*(h i:ℤ)=y*∑ i∈U,(h i:ℤ) := by
      simp only [ite_mul,zero_mul,Finset.sum_ite_mem,univ_inter,mul_sum]
    change ∑ i,((if i∈S then (b T:ℤ) else 0)-(if i∈T then (b S:ℤ) else 0))*(h i:ℤ)=0
    simp only [sub_mul,sum_sub_distrib,hsum,sub_eq_zero]
    exact_mod_cast he
  refine ⟨h,fun i => ⟨?_,?_⟩,sep⟩
  · have his := sep {i} ∅ (singleton_ne_empty _)
    apply Nat.pos_of_ne_zero
    intro hz
    exact his (by simp [hz])
  · have hu : Fintype.card J≤(2^(n+1))^2 := by
      have hle := Fintype.card_subtype_le (fun p : Finset (Fin (n+1))×Finset (Fin (n+1)) => p.1≠p.2)
      simpa only [J,Fintype.card_prod,Fintype.card_finset,Fintype.card_fin,sq] using hle
    exact (Nat.le_of_lt_succ (v i).isLt).trans hu

#print axioms separated_fields
end
end GaloisForLFunctions.HTGeometry.SpectralJets.OrderedCrossings
