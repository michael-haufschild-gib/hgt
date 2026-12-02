import GaloisForLFunctions.HTGeometry.Quantum.GaussianPath.Dephasing.PairedFields.SpectralEdge.IndependentFields.LongitudinalRank.QuadraticTest.FiniteDisplacements.TraceChords

/-! # Stability of the three-row response test along an energy chord -/

open Finset Matrix
namespace GaloisForLFunctions.HTGeometry.Dephasing.PairedFields.LongitudinalRank.QuadraticTest.FiniteDisplacements
open ClockAdjustment FirstGate.ResponseWeights
open private table_entry from GaloisForLFunctions.HTGeometry.Quantum.GaussianPath.Dephasing.PairedFields.SpectralEdge.IndependentFields.LongitudinalRank.QuadraticTest.SpectralTable
noncomputable section

private theorem abs_total {I : Type*} [Fintype I] (f : I→ℝ) {B : ℝ} (hf : ∀ j, |f j|≤B) :
    |∑ j, f j|≤(Fintype.card I:ℝ)*B := by
  apply (Finset.abs_sum_le_sum_abs ..).trans
  simpa only [sum_const,card_univ,nsmul_eq_mul] using sum_le_sum (s:=univ) (fun j _ => hf j)

/-- Each scaled moment of the finite response differs from the diagonal
Pauli moment by at most twice the relative field displacement. -/
theorem chord_table_error {n : ℕ} (h : Coeff n) (q : PathLabel n) {d R : ℝ}
    (hd : d≠0) (hdR : |d|≤R) (hR : 0<R) (hE : ∀ j, |energy h j|≤R)
    (hz : ∀ j, |chord h q d j|≤1) (i : Fin 3) :
    let x := fun j => energy h j/R
    let z := chord h q d
    let f := localMean (WithLp.toLp 2 h) q
    |moments x z univ i-moments x f univ i| ≤ 2*|d|/R := by
  intro x z f
  let E := energy h
  let D := (2:ℝ)^(n+2)
  have hD : 0<D := pow_pos (by norm_num) _
  have hcard : (Fintype.card (Fin (n+2)→Bool):ℝ)=D := by simp [D]
  obtain ⟨h₀,h₁,h₂⟩ := chord_moments h q hd
  change (∑ j, z j)=0 at h₀
  change (∑ j, E j*z j)-D*h q=d/2*(D-∑ j, z j^2) at h₁
  change (∑ j, E j^2*z j)-squareTrace h q = -d*(∑ j, E j*z j^2)-d^2/3*(∑ j, z j^3) at h₂
  have hz₂ (j) : |z j^2|≤1 := by rw [abs_pow]; exact pow_le_one₀ (abs_nonneg _) (hz j)
  have hz₃ (j) : |z j^3|≤1 := by rw [abs_pow]; exact pow_le_one₀ (abs_nonneg _) (hz j)
  have hsq := abs_total _ hz₂
  have hcu := abs_total _ hz₃
  have hmix := abs_total (fun j => E j*z j^2) (B:=R) (fun j => by
    rw [abs_mul]
    exact (mul_le_mul (hE _) (hz₂ _) (abs_nonneg _) hR.le).trans_eq (mul_one _))
  simp only [hcard,mul_one] at hsq hcu hmix
  have hu : |(∑ j, E j*z j)-D*h q| ≤ |d| * D := by
    rw [h₁,abs_mul,abs_div,abs_of_pos (by norm_num : (0:ℝ)<2)]
    have hh := (abs_sub D (∑ j, z j^2)).trans (add_le_add (abs_of_pos hD).le hsq)
    exact (mul_le_mul_of_nonneg_left hh (by positivity)).trans_eq (by ring)
  have hv : |(∑ j, E j^2*z j)-squareTrace h q| ≤ 2 * |d| * (D*R) := by
    rw [h₂]
    apply (abs_sub ..).trans
    simp only [abs_mul,abs_neg,abs_div,abs_pow,abs_of_pos (by norm_num : (0:ℝ)<3)]
    have hfirst := mul_le_mul_of_nonneg_left hmix (abs_nonneg d)
    have hsecond := mul_le_mul_of_nonneg_left hcu (by positivity : 0≤|d|^2/3)
    nlinarith only [hfirst,hsecond,mul_le_mul_of_nonneg_left hdR (mul_nonneg (abs_nonneg d) hD.le),
      mul_nonneg (mul_nonneg (abs_nonneg d) hD.le) hR.le]
  rw [table_entry,table_entry,←sub_div,←sub_div,abs_div,abs_div,hcard,abs_of_pos hD,abs_of_pos (pow_pos hR _)]
  apply (div_le_iff₀ hD).mpr
  apply (div_le_iff₀ (pow_pos hR _)).mpr
  have hf₀ : (∑ j, f j)=0 := localMean_sum _ _
  have hf₁ : (∑ j, E j*f j)=D*h q := localMean_energy_sum _ q
  have hf₂ : (∑ j, E j^2*f j)=squareTrace h q := (squareTrace_eq_energy_sum h q).symm
  fin_cases i
  · simp only [pow_zero,one_mul,h₀,hf₀,sub_zero,abs_zero,mul_one]
    positivity
  · change |(∑ j, E j^1*z j)-(∑ j, E j^1*f j)|≤_*R^1
    simp only [pow_one,hf₁]
    apply hu.trans
    field_simp [hR.ne']
    nlinarith only [mul_nonneg (abs_nonneg d) hD.le]
  · change |(∑ j, E j^2*z j)-(∑ j, E j^2*f j)|≤_*R^2
    rw [hf₂]
    exact hv.trans_eq (by field_simp [hR.ne'])

#print axioms chord_table_error
end
end GaloisForLFunctions.HTGeometry.Dephasing.PairedFields.LongitudinalRank.QuadraticTest.FiniteDisplacements
