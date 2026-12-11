import GaloisForLFunctions.HTGeometry.Quantum.GaussianPath.SpectralJets.OrderedCrossings.RankSweep
import GaloisForLFunctions.HTGeometry.Quantum.GaussianPath.SpectralJets.OrderedCrossings.IntegerLines

/-! # A uniformly isolated doublet at each rank of an integer line family -/

open Finset
namespace GaloisForLFunctions.HTGeometry.SpectralJets.OrderedCrossings
noncomputable section

private theorem rational_spacing {A B : ℤ} {c d K : ℕ} (hc : 0<c) (hd : 0<d)
    (hcK : c≤K) (hdK : d≤K) (hne : (A:ℝ)/c≠(B:ℝ)/d) :
    1/(K:ℝ)^2 ≤ |(A:ℝ)/c-(B:ℝ)/d| := by
  have hc' : 0<(c:ℝ) := Nat.cast_pos.mpr hc
  have hd' : 0<(d:ℝ) := Nat.cast_pos.mpr hd
  have hN : A*d-B*c≠0 := by
    intro hz
    apply hne
    exact (div_eq_div_iff hc'.ne' hd'.ne').mpr (by exact_mod_cast sub_eq_zero.mp hz)
  have hnm : (1:ℝ)≤|((A*d-B*c:ℤ):ℝ)| := by exact_mod_cast Int.one_le_abs hN
  rw [div_sub_div _ _ hc'.ne' hd'.ne',abs_div,abs_of_pos (mul_pos hc' hd')]
  apply (one_div_le_one_div_of_le (mul_pos hc' hd') (by rw [sq]; exact_mod_cast Nat.mul_le_mul hcK hdK)).trans
  exact div_le_div_of_nonneg_right (by simpa only [Int.cast_sub,Int.cast_mul,Int.cast_natCast,mul_comm (B:ℝ)] using hnm) (mul_pos hc' hd').le

/-- A stationary zero doublet can occupy every consecutive pair of ranks.
At each chosen sweep value all other gaps and all distances to the doublet are
at least 1/(2K²), where K bounds the positive integer slopes. -/
theorem isolated_ranks {J : Type*} [Fintype J] [Nonempty J] (A : J→ℤ) (B : J→ℕ)
    {K : ℕ} (hB : ∀ i, 0<B i ∧ B i≤K) (hin : Function.Injective (fun i => -(A i:ℝ)/(B i)))
    (l : ℕ) (hl : l≤Fintype.card J) :
    let δ := 1/(2*(K:ℝ)^2)
    ∃ t j, |t-(-(A j:ℝ)/(B j))|=δ ∧ (univ.filter (fun i => (A i:ℝ)+(B i:ℝ)*t<0)).card=l ∧
      (∀ i, δ≤|(A i:ℝ)+(B i:ℝ)*t|) ∧ ∀ i k, i≠k → δ≤|((A i:ℝ)+(B i:ℝ)*t)-((A k:ℝ)+(B k:ℝ)*t)| := by
  classical
  intro δ
  let τ (i : J) := -(A i:ℝ)/(B i)
  have hK : 0<(K:ℝ) := Nat.cast_pos.mpr ((hB (Classical.arbitrary J)).1.trans_le (hB _).2)
  have hδ : 0<δ := by dsimp [δ]; positivity
  have hsep (i j : J) (hne : i≠j) : 2*δ≤|τ i-τ j| := by
    have hh := rational_spacing (A:= -A i) (B:= -A j) (hB i).1 (hB j).1 (hB i).2 (hB j).2
      (by simpa only [Int.cast_neg] using hin.ne hne)
    rw [show 2*δ=1/(K:ℝ)^2 by dsimp only [δ]; field_simp]
    simpa only [τ,Int.cast_neg] using hh
  obtain ⟨j,t,hshift,hcount⟩ := sweep_ranks τ hδ hsep l hl
  have hb' (i) : 0<(B i:ℝ) := Nat.cast_pos.mpr (hB i).1
  have hlt (i : J) : (A i:ℝ)+(B i:ℝ)*t<0 ↔ t<τ i := by
    dsimp only [τ]
    rw [lt_div_iff₀ (hb' i),mul_comm t]; constructor <;> intro h <;> linarith only [h]
  refine ⟨t,j,hshift,by simpa only [hlt] using hcount,?_,?_⟩
  · intro i
    have hh := line_separation (hB j).1 (hB j).2 (-A j) (A i) (B i) (Or.inr (by exact_mod_cast (hB i).1.ne'))
      (by simpa only [Int.cast_natCast,abs_of_pos (hb' i)] using Nat.cast_le (α:=ℝ).mpr (hB i).2) (t-τ j) hshift
    rw [hshift,Int.cast_neg,Int.cast_natCast,show -(A j:ℝ)/(B j)+(t-τ j)=t by dsimp only [τ]; ring] at hh
    exact hh
  · intro i k hik
    have hne : A i-A k≠0 ∨ (B i:ℤ)-B k≠0 := by
      by_contra! hn
      apply hik
      apply hin
      dsimp only
      rw [sub_eq_zero.mp hn.1,show B i=B k by exact_mod_cast sub_eq_zero.mp hn.2]
    have hbound : |((B i:ℤ)-B k:ℝ)|≤K := by
      apply abs_le.mpr
      constructor <;> push_cast <;> linarith only [Nat.cast_le (α:=ℝ).mpr (hB i).2,Nat.cast_le (α:=ℝ).mpr (hB k).2,(hb' i).le,(hb' k).le]
    have hh := line_separation (hB j).1 (hB j).2 (-A j) (A i-A k) ((B i:ℤ)-B k) hne
      (by simpa only [Int.cast_sub,Int.cast_natCast] using hbound) (t-τ j) hshift
    rw [hshift,Int.cast_neg,Int.cast_sub,Int.cast_sub,Int.cast_natCast,Int.cast_natCast,
      show -(A j:ℝ)/(B j)+(t-τ j)=t by dsimp only [τ]; ring] at hh
    convert hh using 2
    ring

#print axioms isolated_ranks
end
end GaloisForLFunctions.HTGeometry.SpectralJets.OrderedCrossings
