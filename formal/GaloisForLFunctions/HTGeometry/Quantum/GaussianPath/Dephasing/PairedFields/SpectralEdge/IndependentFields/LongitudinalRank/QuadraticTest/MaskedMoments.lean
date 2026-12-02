import GaloisForLFunctions.HTGeometry.Quantum.GaussianPath.Dephasing.PairedFields.SpectralEdge.IndependentFields.LongitudinalRank.QuadraticTest.MinorBound

/-! # Retiming and deletion in a normalized spectral moment table -/

open Finset
namespace GaloisForLFunctions.HTGeometry.Dephasing.PairedFields.LongitudinalRank.QuadraticTest
noncomputable section
variable {I : Type*} [Fintype I] [DecidableEq I]

/-- The divisor counts all levels, including those removed from the sum. -/
def moments (x f : I→ℝ) (S : Finset I) (i : Fin 3) : ℝ :=
  (∑ j∈S, x j^i.val*f j)/(Fintype.card I:ℝ)

omit [Fintype I] [DecidableEq I] in
private theorem weight_le (x : I→ℝ) (hx : ∀ j, |x j|≤1) (j : I) (i : Fin 3) :
    |x j^i.val|≤1 := by
  rw [abs_pow]
  exact pow_le_one₀ (abs_nonneg _) (hx j)

omit [DecidableEq I] in
private theorem moment_bound (x f : I→ℝ) (hx : ∀ j, |x j|≤1) (S : Finset I) (i : Fin 3) :
    |moments x f S i| ≤ (∑ j∈S, |f j|)/(Fintype.card I:ℝ) := by
  rw [moments,abs_div,abs_of_nonneg (Nat.cast_nonneg (Fintype.card I) : (0:ℝ)≤_)]
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
  apply (Finset.abs_sum_le_sum_abs ..).trans (sum_le_sum fun j _ => ?_)
  rw [abs_mul]
  exact (mul_le_mul_of_nonneg_right (weight_le x hx j i) (abs_nonneg _)).trans_eq (one_mul _)

omit [DecidableEq I] in
private theorem bounded (x f : I→ℝ) (hx : ∀ j, |x j|≤1) (hf : ∀ j, |f j|≤1) (S : Finset I) (i : Fin 3) :
    |moments x f S i|≤(S.card:ℝ)/(Fintype.card I:ℝ) := by
  apply (moment_bound x f hx S i).trans
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
  simpa only [sum_const,nsmul_eq_mul,mul_one] using sum_le_sum (s:=S) fun j _ => hf j

private theorem removed (x f : I→ℝ) (S : Finset I) (i : Fin 3) :
    moments x f univ i-moments x f Sᶜ i=moments x f S i := by
  unfold moments
  rw [←sub_div,←sum_add_sum_compl S,add_sub_cancel_right]

/-- The untrimmed three-moment determinant charges at most 18 times
the deleted fraction and 6 times the mean residual on surviving levels.
Both scalar and clock coefficients may be chosen after the deletion. -/
theorem masked_moment_test [Nonempty I] (x z : I→ℝ) (hx : ∀ j, |x j|≤1)
    (hz : ∀ j, |z j|≤1) (S : Finset I) (b c : ℝ) :
    |minor (moments x 1 univ) (moments x x univ) (moments x z univ)| ≤
      18*((S.card:ℝ)/(Fintype.card I:ℝ))+
      6*((∑ j∈Sᶜ, |z j-b-c*x j|)/(Fintype.card I:ℝ)) := by
  let m (T : Finset I) := minor (moments x 1 T) (moments x x T) (moments x z T)
  have hD : (0:ℝ)<Fintype.card I := Nat.cast_pos.mpr Fintype.card_pos
  have hone (j : I) : |(1 : I→ℝ) j|≤1 := by simp
  have hbounded (f : I→ℝ) (hf : ∀ j, |f j|≤1) (T : Finset I) (i : Fin 3) :
      |moments x f T i|≤1 := (bounded x f hx hf T i).trans ((div_le_one hD).mpr (by exact_mod_cast T.card_le_univ))
  have hdiff (f : I→ℝ) (hf : ∀ j, |f j|≤1) (i : Fin 3) :
      |moments x f univ i-moments x f Sᶜ i|≤(S.card:ℝ)/(Fintype.card I:ℝ) := by
    rw [removed]
    exact bounded x f hx hf S i
  have hδ := minor_stability (hbounded 1 hone Sᶜ) (hbounded x hx univ) (hbounded x hx Sᶜ)
    (hbounded z hz univ) (hdiff 1 hone) (hdiff x hx) (hdiff z hz)
  have hlin (i : Fin 3) : moments x z Sᶜ i-b*moments x 1 Sᶜ i-c*moments x x Sᶜ i =
      moments x (fun j => z j-b-c*x j) Sᶜ i := by
    unfold moments
    rw [←mul_div_assoc,←mul_div_assoc,←sub_div,←sub_div,mul_sum,mul_sum,←sum_sub_distrib,←sum_sub_distrib]
    apply congrArg (·/(Fintype.card I:ℝ))
    apply sum_congr rfl
    intro j _
    simp only [Pi.one_apply,mul_one]
    ring
  have hres := minor_residual (hbounded 1 hone Sᶜ) (hbounded x hx Sᶜ) b c (c:=moments x z Sᶜ)
    (fun i => (congrArg abs (hlin i)).le.trans (moment_bound x _ hx Sᶜ i))
  change |m univ|≤_
  calc
    |m univ| = |(m univ-m Sᶜ)+m Sᶜ| := by rw [sub_add_cancel]
    _ ≤ _ := (abs_add_le ..).trans (add_le_add hδ hres)

#print axioms masked_moment_test
end
end GaloisForLFunctions.HTGeometry.Dephasing.PairedFields.LongitudinalRank.QuadraticTest
