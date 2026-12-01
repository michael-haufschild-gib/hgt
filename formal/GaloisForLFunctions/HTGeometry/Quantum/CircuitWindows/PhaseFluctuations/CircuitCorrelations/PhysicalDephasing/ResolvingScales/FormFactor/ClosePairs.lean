import GaloisForLFunctions.HTGeometry.Quantum.CircuitWindows.PhaseFluctuations.CircuitCorrelations.PhysicalDephasing.ResolvingScales.GapProfile
import GaloisForLFunctions.HTGeometry.QuantitativeMonomialWallCrossingLaw

/-! # The number of unresolved levels from the squared sinc kernel -/

open Finset
namespace GaloisForLFunctions.HTGeometry.PhaseFluctuations.CircuitCorrelations.PhysicalDephasing
open private discard_exists from GaloisForLFunctions.HTGeometry.Quantum.CircuitWindows.PhaseFluctuations.CircuitCorrelations.PhysicalDephasing.ResolvingScales.GapProfile
noncomputable section
variable {I : Type*} [Fintype I] [DecidableEq I] [Nonempty I]

/-- Off-diagonal mass of the ordinary two-date spectral form factor. -/
def formExcess (E : I → ℝ) (T : ℝ) :=
  ∑ i, ∑ j, if i=j then 0 else Real.sinc (T*(E i-E j))^2

private theorem sinc_floor {x : ℝ} (h : |x|≤1) : (25/36:ℝ)≤Real.sinc x^2 := by
  have hh := abs_real_sinc_sub_one_le_sq_div_six x
  have hs := pow_le_pow_left₀ (abs_nonneg x) h 2
  rw [sq_abs,one_pow] at hs
  have ht : 5/6≤Real.sinc x := by linarith only [neg_abs_le (Real.sinc x-1),hh,hs]
  exact (by norm_num : (25/36:ℝ)=(5/6)^2).trans_le (pow_le_pow_left₀ (by norm_num) ht 2)

/-- Charging one backward close pair per discarded index counts each
unordered pair at most once. Every such pair contributes at least 25/36
to the squared sinc kernel. -/
theorem unresolved_le_form_excess (E : I → ℝ) {T : ℝ} (hT : 0<T) :
    (unresolvedCount E T⁻¹:ℝ) ≤ (18/25)*formExcess E T := by
  classical
  let n := Fintype.equivFin I
  let S := univ.filter fun i => ∃ j, n j < n i ∧ |E i-E j| < T⁻¹
  let k (i j : I) := Real.sinc (T*(E i-E j))^2
  let w (i j : I) := if n j < n i then k i j else 0
  have hsym i j : k i j=k j i := by
    simp only [k,show T*(E i-E j)=-(T*(E j-E i)) by ring,Real.sinc_neg]
  have hsep (i) (hi : i∉S) (j) (hj : j∉S) (hne : i≠j) : T⁻¹≤|E i-E j| := by
    by_contra! h
    rcases lt_or_gt_of_ne (n.injective.ne hne) with hij|hij
    · exact hj (mem_filter.mpr ⟨mem_univ _,i,hij,(abs_sub_comm _ _).le.trans_lt h⟩)
    · exact hi (mem_filter.mpr ⟨mem_univ _,j,hij,h⟩)
  have hcount : unresolvedCount E T⁻¹≤S.card :=
    Nat.find_min' (discard_exists E T⁻¹) ⟨S,rfl,hsep⟩
  have hpos i j : 0≤w i j := by dsimp only [w]; split <;> positivity
  have hrow (i : I) (hi : i∈S) : (25/36:ℝ)≤∑ j, w i j := by
    obtain ⟨j,hn,hg⟩ := (mem_filter.mp hi).2
    have hgap : |T*(E i-E j)|≤1 := by
      rw [abs_mul,abs_of_pos hT]
      exact (mul_le_mul_of_nonneg_left hg.le hT.le).trans_eq (mul_inv_cancel₀ hT.ne')
    exact (show 25/36≤w i j by simpa only [w,if_pos hn,k] using sinc_floor hgap).trans
      (single_le_sum (fun j _ => hpos i j) (mem_univ j))
  have hsum : (S.card:ℝ)*(25/36)≤∑ i, ∑ j, w i j := by
    calc
      _ = ∑ _i ∈ S, (25/36:ℝ) := by simp [nsmul_eq_mul]
      _ ≤ ∑ i ∈ S, ∑ j, w i j := sum_le_sum hrow
      _ ≤ _ := sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun i _ _ => sum_nonneg (fun j _ => hpos i j))
  have hpair (i j : I) : w i j+w j i=if i=j then 0 else k i j := by
    by_cases hij : i=j
    · subst j; simp [w]
    rw [if_neg hij]
    rcases lt_or_gt_of_ne (n.injective.ne hij) with h|h
    · simpa only [w,if_neg h.not_gt,if_pos h,zero_add] using hsym j i
    · simp only [w,if_pos h,if_neg h.not_gt,add_zero]
  have hd : formExcess E T=(∑ i, ∑ j, w i j)+(∑ i, ∑ j, w i j) := by
    change (∑ i, ∑ j, if i=j then 0 else k i j)=_
    simp_rw [←hpair]
    rw [show (∑ i, ∑ j, (w i j+w j i))=(∑ i, ∑ j, w i j)+(∑ i, ∑ j, w j i) by simp only [sum_add_distrib]]
    rw [sum_comm (f:=fun i j => w j i)]
  rw [hd]
  have hr : (unresolvedCount E T⁻¹:ℝ)≤S.card := by exact_mod_cast hcount
  linarith only [hr,hsum]

#print axioms unresolved_le_form_excess
end
end GaloisForLFunctions.HTGeometry.PhaseFluctuations.CircuitCorrelations.PhysicalDephasing
