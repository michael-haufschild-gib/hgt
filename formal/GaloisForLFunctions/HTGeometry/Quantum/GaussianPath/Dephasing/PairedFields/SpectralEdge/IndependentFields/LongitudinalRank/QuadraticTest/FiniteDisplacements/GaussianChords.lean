import GaloisForLFunctions.HTGeometry.Quantum.GaussianPath.Dephasing.PairedFields.SpectralEdge.IndependentFields.LongitudinalRank.QuadraticTest.FiniteDisplacements.DeletionPrice
import GaloisForLFunctions.HTGeometry.Quantum.GaussianPath.Dephasing.PairedFields.SpectralEdge.IndependentFields.LongitudinalRank.QuadraticTest.PhysicalResponse

/-! # Field-displacement bounds uniform over every site and every small shift -/

open Matrix Finset Filter MeasureTheory
open scoped Matrix.Norms.L2Operator
namespace GaloisForLFunctions.HTGeometry.Dephasing.PairedFields.LongitudinalRank.QuadraticTest.FiniteDisplacements
open ClockAdjustment
open private energy_bound from GaloisForLFunctions.HTGeometry.Quantum.GaussianPath.Dephasing.PairedFields.SpectralEdge.IndependentFields.LongitudinalRank.QuadraticTest.PhysicalResponse
noncomputable section

/-- Recomputing the whole ordered spectrum after shifting any onsite Z
field preserves the trimmed inverse-power response across all level gaps. -/
theorem gaussian_trimmed_chords :
    ∀ᵐ ω ∂pathPauliDisorderLaw, ∀ᶠ n : ℕ in atTop,
      let K : ℝ := (n+2:ℕ)
      let D := (2:ℝ)^(n+2)
      let h : Coeff n := fun i => pathPauliDisorderShell ω n i
      ∀ (v : Fin (n+2)) (d : ℝ), d≠0 → |d|≤1/K^16 →
        ∀ T : Finset (Fin (n+2)→Bool), (T.card:ℝ)≤D/K^17 →
          ∀ b c : ℝ, D/K^17 ≤ ∑ j∈Tᶜ, |chord h (.inl (v,2)) d j-b-c*energy h j| := by
  obtain ⟨C,hC,hbound⟩ := gaussian_ae_pathHamiltonian_linear_norm_bound
  have htop : Tendsto (fun n : ℕ => ((n+2:ℕ):ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 2)
  filter_upwards [frozen_site_tests,hbound] with ω hw hh
  filter_upwards [hw,hh,htop.eventually (eventually_ge_atTop (12*C^3+24*C^4+1/C))] with n hn hH hl
  intro K D h v d hd hdsmall T hT b c
  let q : PathLabel n := .inl (v,2)
  let L := ∑ j∈Tᶜ, |chord h q d j-b-c*energy h j|
  change D/K^17≤L
  have hK : 0<K := Nat.cast_pos.mpr (by omega)
  have hK₁ : 1≤K := by dsimp only [K]; exact_mod_cast (show 1≤n+2 by omega)
  have hD : 0<D := pow_pos (by norm_num) _
  have hR := mul_pos hC hK
  have hcap : 12*C^3+24*C^4≤K := by linarith only [hl,one_div_pos.mpr hC]
  have hCK : 1≤C*K := by
    rw [mul_comm]
    apply (div_le_iff₀ hC).mp
    linarith only [hl,pow_pos hC 3,pow_pos hC 4]
  have hstep : |d|≤C*K := (hdsmall.trans ((div_le_one (pow_pos hK _)).mpr (one_le_pow₀ hK₁))).trans hCK
  have hE (j) : |energy h j|≤C*K := (energy_bound (generator h).2.isHermitian j).trans hH
  have hb := chord_deletion_price h q hd hstep hR hE T b c
  change |fieldTest h q|≤12*D*(C*K)^3*|d|+(C*K)^4*(18*(T.card:ℝ)+6*L) at hb
  by_contra! hlow
  have hlower : 2*D/K^12≤|fieldTest h q| := hn v
  have hupper := hlower.trans (hb.trans (add_le_add
    (mul_le_mul_of_nonneg_left hdsmall (by positivity))
    (mul_le_mul_of_nonneg_left (add_le_add (mul_le_mul_of_nonneg_left hT (by norm_num))
      (mul_le_mul_of_nonneg_left hlow.le (by norm_num))) (pow_nonneg hR.le 4))))
  have he : 12*D*(C*K)^3*(1/K^16)+(C*K)^4*(18*(D/K^17)+6*(D/K^17)) =
      (D/K^12)*((12*C^3+24*C^4)/K) := by field_simp [hK.ne']; ring
  rw [he] at hupper
  have hratio := (div_le_one hK).mpr hcap
  have hf := hupper.trans ((mul_le_mul_of_nonneg_left hratio (div_nonneg hD.le (pow_nonneg hK.le 12))).trans_eq (mul_one _))
  rw [mul_div_assoc,two_mul] at hf
  exact (lt_add_of_pos_left _ (div_pos hD (pow_pos hK 12))).not_ge hf

#print axioms gaussian_trimmed_chords
end
end GaloisForLFunctions.HTGeometry.Dephasing.PairedFields.LongitudinalRank.QuadraticTest.FiniteDisplacements
