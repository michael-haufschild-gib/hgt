import GaloisForLFunctions.HTGeometry.Distinctions.Physics.Packing.PairEnergies
import Mathlib.Tactic.FieldSimp

/-!
# A power of two for each occupied pair

A pair alone reads its own coefficient. At an integral multiple
of π the exponent of two in the multiplier selects a configuration
whose phase changes sign.
-/

noncomputable section

namespace GaloisForLFunctions.HTGeometry.Distinctions.Physics.Packing

open Finset Real

variable {n : ℕ}

/-- Any enumeration of all pairs works. Fix one for each register. -/
def pairEnumeration (n : ℕ) :
    Fin (n.choose 2) ≃ ↥((univ : Finset (Fin n)).powersetCard 2) :=
  (Fintype.equivFinOfCardEq (by rw [Fintype.card_coe,card_powersetCard,
    card_univ,Fintype.card_fin])).symm

def pairAt (n : ℕ) (j : Fin (n.choose 2)) := (pairEnumeration n j).val

theorem pairAt_two (n : ℕ) (j : Fin (n.choose 2)) : (pairAt n j).card = 2 :=
  (mem_powersetCard.mp (pairEnumeration n j).property).2

def dyadicWeight {m : ℕ} (j : Fin m) := (1/2 : ℝ)^j.val

def dyadicEnergy (n : ℕ) := pairEnergy (pairAt n) dyadicWeight

private theorem dyadic_value (j : Fin (n.choose 2)) :
    ∃ x, dyadicEnergy n x = (1/2 : ℝ)^j.val := by
  let x (i : Fin n) := decide (i ∈ pairAt n j)
  have r : active x = pairAt n j := by ext i; simp [x]
  refine ⟨x,?_⟩
  rw [dyadicEnergy,pairEnergy,r,sum_eq_single j]
  · rw [if_pos (Subset.refl _)]
    rfl
  · intro i _ ne
    apply if_neg
    intro h
    have e := eq_of_subset_of_card_le h (by rw [pairAt_two,pairAt_two])
    exact ne ((pairEnumeration n).injective (Subtype.ext e))
  · exact fun no => (no (mem_univ _)).elim

theorem dyadic_bound (n : ℕ) (x : Fin n → Bool) : |dyadicEnergy n x| ≤ 2 := by
  apply (pair_bound (pairAt n) (fun i => show 0 ≤ dyadicWeight i by
    unfold dyadicWeight; positivity) x).trans
  change (∑ i : Fin (n.choose 2), (1/2 : ℝ)^i.val) ≤ 2
  rw [Fin.sum_univ_eq_sum_range (fun j => (1/2 : ℝ)^j)]
  have a := geom_sum_mul_neg (1/2 : ℝ) (n.choose 2)
  linarith only [a,show 0 ≤ (1/2 : ℝ)^(n.choose 2) by positivity]

theorem dyadic_clock (n : ℕ) (k : ℕ) (h : 0 < k) (u : k < 2^(n.choose 2)) :
    ∃ x, cos (k*π*dyadicEnergy n x) ≤ 0 := by
  obtain ⟨j,v,odd,e⟩ := Nat.exists_eq_two_pow_mul_odd h.ne'
  have b : j < n.choose 2 := by
    by_contra! c
    exact (Nat.not_dvd_of_pos_of_lt h u) ((Nat.pow_dvd_pow 2 c).trans ⟨v,e⟩)
  obtain ⟨x,r⟩ := dyadic_value (n := n) ⟨j,b⟩
  refine ⟨x,?_⟩
  obtain ⟨w,t⟩ := odd.exists_bit1
  have val : k*π*dyadicEnergy n x = π+w*(2*π) := by
    rw [r,e,t]
    push_cast
    rw [div_pow,one_pow]
    field_simp
    ring
  rw [val,cos_add_nat_mul_two_pi,cos_pi]
  norm_num

theorem dyadic_period (n : ℕ) (x : Fin n → Bool) (t : ℝ) :
    phase (dyadicEnergy n x) (t+(2:ℝ)^(n.choose 2)*π) = phase (dyadicEnergy n x) t := by
  apply pair_period (pairAt n)
  intro j
  obtain ⟨q,h⟩ := Nat.pow_dvd_pow 2 (show j.val+1 ≤ n.choose 2 from j.isLt)
  have e : (2:ℝ)^(n.choose 2) = (2:ℝ)^(j.val+1)*q := by exact_mod_cast h
  refine ⟨q,?_⟩
  rw [e,pow_succ,dyadicWeight,div_pow,one_pow]
  field_simp

#print axioms dyadic_bound
#print axioms dyadic_clock
#print axioms dyadic_period

end GaloisForLFunctions.HTGeometry.Distinctions.Physics.Packing
