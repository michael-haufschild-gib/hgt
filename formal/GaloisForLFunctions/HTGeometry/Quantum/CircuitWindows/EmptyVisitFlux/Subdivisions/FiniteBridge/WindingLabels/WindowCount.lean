import GaloisForLFunctions.HTGeometry.Quantum.CircuitWindows.EmptyVisitFlux.Subdivisions.FiniteBridge.WindingLabels.OrderedWords
import GaloisForLFunctions.HTGeometry.Quantum.CircuitWindows.EmptyVisitFlux.Subdivisions.FiniteBridge.WindingLabels.Lifts

/-! # How many winding-parity labels can occur in a finite physical interval? -/

open Finset Set
open scoped Classical
namespace GaloisForLFunctions.HTGeometry.EmptyVisitFlux.Subdivisions.WindingLabels
noncomputable section

/-- Labels seen at any date in the interval, even without a circuit constraint. -/
def windowLabels {d : ℕ} (w : Fin d → ℝ) (a L : ℝ) : Finset (Fin d → Bool) :=
  univ.filter fun x => ∃ t ∈ Icc a (a+L), t ∈ cell w x

private theorem eq_of_ordered_sums {d : ℕ} {n m : Fin d → ℤ} (hle : n ≤ m)
    (hs : ∑ j, n j = ∑ j, m j) : n=m := by
  funext j
  apply le_antisymm (hle j)
  by_contra! hj
  exact (Finset.sum_lt_sum (fun i _ => hle i) ⟨j,mem_univ _,hj⟩).ne hs

private theorem bool_eq_of_true_iff {a b : Bool} (h : a=true ↔ b=true) : a=b := by
  cases a <;> cases b <;> simp_all

/-- The sum of the signed winding integers, after all axes have been
oriented positively, separates every distinct label in one record. -/
theorem windowLabels_card {d : ℕ} (w : Fin d → ℝ) (hw : RationallyIndependentFrequency w)
    (a L : ℝ) :
    (windowLabels w a L).card ≤ ⌈L*∑ j, turnSpeed w j⌉₊ + d + 2 := by
  classical
  let S := windowLabels w a L
  let v := turnSpeed w
  let W := ∑ j, v j
  let lo : ℤ := ⌊a*W-(d:ℝ)/2⌋
  have hall (x : S) : ∃ t ∈ Icc a (a+L), ∃ n : Fin d → ℤ, ∀ j,
      |t*v j-(n j:ℝ)|≤1/2 ∧ (x.val j=true ↔ Odd (n j)) := by
    obtain ⟨t,ht,hx⟩ := (Finset.mem_filter.mp x.property).2
    exact ⟨t,ht,lifts_of_mem w x hx⟩
  choose t ht n hn using hall
  let total (x : S) := ∑ j, n x j
  have hW : 0≤W := Finset.sum_nonneg fun j _ => (turnSpeed_pos hw j).le
  have limits (x : S) : lo ≤ total x ∧ ((total x-lo:ℤ):ℝ) ≤ L*W+d+1 := by
    have hlow : ∑ j, (t x*v j-1/2) ≤ ∑ j, (n x j:ℝ) :=
      Finset.sum_le_sum fun j _ => by linarith only [(abs_le.mp (hn x j).1).2]
    have hhigh : ∑ j, (n x j:ℝ) ≤ ∑ j, (t x*v j+1/2) :=
      Finset.sum_le_sum fun j _ => by linarith only [(abs_le.mp (hn x j).1).1]
    simp only [Finset.sum_sub_distrib,Finset.sum_add_distrib,←Finset.mul_sum,
      Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul] at hlow hhigh
    have hf := Int.floor_le (a*W-(d:ℝ)/2)
    have hf' := Int.lt_floor_add_one (a*W-(d:ℝ)/2)
    change (lo:ℝ) ≤ _ at hf
    change _ < (lo:ℝ)+1 at hf'
    have hleft := mul_le_mul_of_nonneg_right (ht x).1 hW
    have hright := mul_le_mul_of_nonneg_right (ht x).2 hW
    change a*W ≤ t x*W at hleft
    change t x*W ≤ (a+L)*W at hright
    change t x*W-(d:ℝ)*(1/2) ≤ _ at hlow
    change _ ≤ t x*W+(d:ℝ)*(1/2) at hhigh
    have hcast : ((total x:ℤ):ℝ)=∑ j, (n x j:ℝ) := Int.cast_sum ..
    rw [←hcast] at hlow hhigh
    constructor
    · exact_mod_cast (show (lo:ℝ)≤(total x:ℝ) by linarith only [hf,hleft,hlow])
    · push_cast
      linarith only [hf',hright,hhigh]
  let N := ⌈L*W⌉₊ + d + 2
  let tag (x : S) : Fin N := ⟨(total x-lo).toNat,by
    have ⟨hl,hu⟩ := limits x
    have hc := Nat.le_ceil (L*W)
    have hz : total x-lo ≤ (⌈L*W⌉₊:ℤ)+d+1 := by
      exact_mod_cast (show ((total x-lo:ℤ):ℝ) ≤ (⌈L*W⌉₊:ℝ)+d+1 by linarith only [hu,hc])
    dsimp only [N]
    omega⟩
  have hinj : Function.Injective tag := by
    intro x y he
    have hx := (limits x).1
    have hy := (limits y).1
    have hh := congrArg Fin.val he
    change (total x-lo).toNat=(total y-lo).toNat at hh
    have hsum : total x=total y := by omega
    have horder := ordered_lifts (turnSpeed_independent hw) (turnSpeed_pos hw)
      (fun j => (hn x j).1) (fun j => (hn y j).1)
    have hword : n x=n y := horder.elim (fun h => eq_of_ordered_sums h hsum)
      (fun h => (eq_of_ordered_sums h hsum.symm).symm)
    apply Subtype.ext
    funext j
    have hp := (hn x j).2
    rw [hword] at hp
    exact bool_eq_of_true_iff (hp.trans (hn y j).2.symm)
  simpa only [Fintype.card_coe,Fintype.card_fin] using Fintype.card_le_of_injective tag hinj

#print axioms windowLabels_card
end
end GaloisForLFunctions.HTGeometry.EmptyVisitFlux.Subdivisions.WindingLabels
