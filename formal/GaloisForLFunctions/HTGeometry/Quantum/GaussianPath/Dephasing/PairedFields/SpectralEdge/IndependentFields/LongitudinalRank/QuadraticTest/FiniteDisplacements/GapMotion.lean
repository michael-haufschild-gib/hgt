import GaloisForLFunctions.HTGeometry.Quantum.GaussianPath.Dephasing.PairedFields.SpectralEdge.IndependentFields.LongitudinalRank.QuadraticTest.FiniteDisplacements.GaussianChords
import GaloisForLFunctions.HTGeometry.Quantum.GaussianPath.Dephasing.PairedFields.SpectralEdge.IndependentFields.LongitudinalRank.QuadraticTest.FiniteDisplacements.TrimmedWidth

/-! # Unwrapped energy gaps under arbitrary changes of observation date -/

open Finset Matrix MeasureTheory Filter
open scoped Matrix.Norms.L2Operator
namespace GaloisForLFunctions.HTGeometry.Dephasing.PairedFields.LongitudinalRank.QuadraticTest.FiniteDisplacements
noncomputable section

/-- Every sufficiently resolved field shift moves some surviving unwrapped
gap by more than the prescribed angle, however the second date is chosen. -/
theorem gaussian_unwrapped_gap_motion :
    ∀ᵐ ω ∂pathPauliDisorderLaw, ∀ᶠ n : ℕ in atTop,
      let K : ℝ := (n+2:ℕ)
      let D := (2:ℝ)^(n+2)
      let h : Coeff n := fun i => pathPauliDisorderShell ω n i
      ∀ (v : Fin (n+2)) (d : ℝ), d≠0 → |d|≤1/K^16 →
        let E := energy h
        let F := energy (shift h (.inl (v,2)) d)
        ∀ (t t' L : ℝ), 0≤L → 8*(L+1)*K^17 < |d*t| →
          ∀ T : Finset (Fin (n+2)→Bool), (T.card:ℝ)≤D/K^17 →
            ∃ i∈Tᶜ, ∃ j∈Tᶜ, L < |t'*(F i-F j)-t*(E i-E j)| := by
  classical
  filter_upwards [gaussian_trimmed_chords,gaussian_trimmed_width] with ω h₁ h₂
  filter_upwards [h₁,h₂] with n hh hwide
  intro K D h v d hd hds E F t t' L hL hscale T hT
  let q : PathLabel n := .inl (v,2)
  let z := chord h q d
  have hK : 2≤K := by dsimp only [K]; exact_mod_cast (show 2≤n+2 by omega)
  have hK₁ := (by norm_num : (1:ℝ)≤2).trans hK
  have hpow : 1≤K^17 := one_le_pow₀ hK₁
  have hD : 0<D := pow_pos (by norm_num) _
  have hd₄ : |d|≤1/4 := hds.trans (one_div_le_one_div_of_le (by norm_num)
    ((by norm_num : (4:ℝ)≤2^16).trans (pow_le_pow_left₀ zero_le_two hK 16)))
  have hz (i) : |z i|≤1 := chord_bound h q hd i
  have he (i) : F i=E i+d*z i := by
    dsimp only [z,chord,E,F,q]
    field_simp [hd]
    ring
  obtain ⟨⟨j,hj⟩,hs⟩ := hwide T hT
  by_contra! hlow
  have bound (i) (hi : i∈Tᶜ) := hlow i hi j hj
  rw [abs_mul] at hscale
  by_cases ht : |t'|≤|t|/2
  · obtain ⟨i,hi,hgap⟩ := hs j
    change 1 ≤ |E i-E j| at hgap
    have hidentity : (t-t')*(E i-E j)=t'*d*(z i-z j)-(t'*(F i-F j)-t*(E i-E j)) := by
      rw [he i,he j]; ring
    have hlag : |t-t'|≤|t'|/2+L := by
      calc
        _ ≤ |(t-t')*(E i-E j)| := by
          rw [abs_mul]; simpa only [mul_one] using mul_le_mul_of_nonneg_left hgap (abs_nonneg (t-t'))
        _ ≤ _ := by
          rw [hidentity]
          apply (abs_sub ..).trans
          rw [abs_mul,abs_mul]
          have hz₂ := (abs_sub (z i) (z j)).trans (add_le_add (hz i) (hz j))
          have hb := mul_le_mul (mul_le_mul_of_nonneg_left hd₄ (abs_nonneg t')) hz₂
            (abs_nonneg _) (by positivity)
          exact add_le_add (hb.trans_eq (by ring)) (bound i hi)
    have htri := abs_add_le (t-t') t'
    rw [sub_add_cancel] at htri
    have habs : |t|≤4*L := by linarith only [ht,htri,hlag]
    have hupper := mul_le_mul hd₄ habs (abs_nonneg _) (by norm_num)
    have hbottom := mul_le_mul_of_nonneg_left hpow (by positivity : 0≤8*(L+1))
    linarith only [hupper,hscale,hbottom,hL]
  · have hth : 0 < |d*t'| := by
      rw [abs_mul]
      exact mul_pos (abs_pos.mpr hd) ((div_nonneg (abs_nonneg t) zero_le_two).trans_lt (lt_of_not_ge ht))
    have hden := abs_pos.mp hth
    let b := (t'*F j-t*E j)/(d*t')
    let c := (t-t')/(d*t')
    have hsmall (i) (hi : i∈Tᶜ) : |z i-b-c*E i|≤L/|d*t'| := by
      apply (le_div_iff₀ hth).mpr
      rw [mul_comm,←abs_mul]
      have hid : d*t'*(z i-b-c*E i)=t'*(F i-F j)-t*(E i-E j) := by
        rw [he i]
        dsimp only [b,c]
        field_simp [hd,(mul_ne_zero_iff.mp hden).2]
        ring
      rw [hid]
      exact bound i hi
    have hf := (hh v d hd hds T hT b c).trans (sum_le_sum hsmall)
    rw [sum_const,nsmul_eq_mul] at hf
    have hc : (Tᶜ.card:ℝ)≤D := by
      have h := Tᶜ.card_le_univ
      simp only [Fintype.card_fun,Fintype.card_bool,Fintype.card_fin] at h
      dsimp only [D]
      exact_mod_cast h
    have hupper := hf.trans (mul_le_mul_of_nonneg_right hc (div_nonneg hL hth.le))
    have hcut : L/|d*t'|<1/K^17 := by
      apply (div_lt_div_iff₀ hth (zero_lt_one.trans_le hpow)).mpr
      rw [one_mul,abs_mul]
      have h := mul_lt_mul_of_pos_left (lt_of_not_ge ht) (abs_pos.mpr hd)
      nlinarith only [hscale,h,mul_nonneg hL (zero_le_one.trans hpow),hpow]
    exact ((mul_lt_mul_of_pos_left hcut hD).trans_eq (mul_one_div ..)).not_ge hupper

#print axioms gaussian_unwrapped_gap_motion
end
end GaloisForLFunctions.HTGeometry.Dephasing.PairedFields.LongitudinalRank.QuadraticTest.FiniteDisplacements
