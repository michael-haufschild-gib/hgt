import GaloisForLFunctions.HTGeometry.Quantum.GaussianPath.SpectralJets.MomentResponse.Witness
import GaloisForLFunctions.HTGeometry.Quantum.GaussianPath.SpectralJets.IsospectralFrames.GaussianRank
import GaloisForLFunctions.HTGeometry.Quantum.GaussianPath.NoncontextualDynamics

/-! # Simultaneous determinant and spectral radius bounds -/

open Matrix Filter MeasureTheory ProbabilityTheory
open scoped Matrix.Norms.L2Operator ENNReal
namespace GaloisForLFunctions.HTGeometry.SpectralJets.MomentResponse
noncomputable section
open IsospectralFrames

def large (n : ℕ) (x : Coordinates (n+2) → ℝ) : Prop :=
  (1/((n+2:ℕ):ℝ)^4)^((n+2)^2) ≤ ‖(response n x).det‖

/-- One exceptional probability for the entire set of K derivatives. -/
theorem failure (n : ℕ) :
    (Measure.pi fun _ : Coordinates (n+2) => gaussianReal 0 1)
      {x | ¬large n x} ≤ ENNReal.ofReal (2*(1/((n+2:ℕ):ℝ)^2)) := by
  let K : ℝ := (n+2:ℕ)
  have hK : 1 ≤ K := by unfold K; exact_mod_cast (show 1 ≤ n+2 by omega)
  have hk := zero_lt_one.trans_le hK
  have hr : 1/K^4 ≤ 1 := div_le_self zero_le_one (one_le_pow₀ hK)
  simp only [large,not_le]
  apply (response_tail n (by positivity) hr).trans
  apply ENNReal.ofReal_le_ofReal
  rw [Nat.cast_pow]
  change 2*K^2*(1/K^4) ≤ 2*(1/K^2)
  exact le_of_eq (by field_simp)

/-- Polynomial loss per moment degree on one infinite draw. -/
theorem gaussian_large :
    ∀ᵐ ω ∂pathPauliDisorderLaw, ∀ᶠ k : ℕ in atTop, large (k+1) (sample k ω) := by
  let F k := sample k ⁻¹' {x | ¬large (k+1) x}
  have hm (k : ℕ) : pathPauliDisorderLaw (F k) ≤ ENNReal.ofReal (2*(1/((k+3:ℕ):ℝ)^2)) := by
    have hp := gaussian_pauli_prefix_coordinates_law (k+1)
    apply (Measure.le_map_apply hp.measurable.aemeasurable _).trans
    rw [hp.map_eq]
    exact failure (k+1)
  have hs := (summable_nat_add_iff 3).mpr (Real.summable_one_div_nat_pow.mpr (by norm_num : 1<2))
  have h : ∀ᵐ ω ∂pathPauliDisorderLaw, ∀ᶠ k in atTop, ω ∉ F k := by
    apply ae_eventually_notMem
    exact ne_top_of_le_ne_top (hs.mul_left 2).tsum_ofReal_ne_top (ENNReal.tsum_le_tsum hm)
  filter_upwards [h] with ω hw
  filter_upwards [hw] with k hk
  exact not_not.mp hk

theorem gaussian_size :
    ∀ᵐ ω ∂pathPauliDisorderLaw, ∀ᶠ k : ℕ in atTop,
      ‖pathHamiltonian (pathPauliDisorderShell ω (k+1))‖ ≤ ((k+3:ℕ):ℝ)^2 := by
  obtain ⟨C,_,hC⟩ := gaussian_ae_pathHamiltonian_linear_norm_bound
  obtain ⟨N,hN⟩ := exists_nat_gt C
  filter_upwards [hC] with ω hw
  filter_upwards [(tendsto_add_atTop_nat 1).eventually hw,eventually_ge_atTop N] with k hk hn
  rw [pow_two]
  exact hk.trans (mul_le_mul_of_nonneg_right
    (hN.le.trans (Nat.cast_le.mpr (by omega : N ≤ k+3))) (Nat.cast_nonneg _))

#print axioms gaussian_large
#print axioms gaussian_size
end
end GaloisForLFunctions.HTGeometry.SpectralJets.MomentResponse
