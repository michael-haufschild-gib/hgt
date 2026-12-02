import GaloisForLFunctions.HTGeometry.Quantum.GaussianPath.Startup.FirstAscent.EnergyMesh.GaussianCover
import GaloisForLFunctions.HTGeometry.Quantum.GaussianPath.Startup.BlockDilations.AdaptiveCuts.PhysicalHorizon

/-! # Unwrapped angular width at every scalar lag within the superlinear exclusion horizon -/

open Finset MeasureTheory Filter Real Set
open scoped Topology Matrix.Norms.L2Operator
namespace GaloisForLFunctions.HTGeometry.Dephasing.PairedFields.LongitudinalRank.QuadraticTest.FiniteDisplacements
open FirstAscent.EnergyMesh FirstAscent.ThermodynamicEdges BlockDilations.AdaptiveCuts
noncomputable section

/-- At every scalar fit of error one quarter within the superlinear
horizon, the entire unwrapped energy span is at most 4 arcsin(1/8). -/
theorem gaussian_unwrapped_scalar_lags :
    ∃ δ>0, ∀ᵐ ω ∂pathPauliDisorderLaw, ∀ᶠ n : ℕ in atTop,
      let K : ℝ := (n+2:ℕ)
      let H := shellOperator (pathPauliDisorderShell ω n)
      ∀ t∈Icc 0 (δ*K^(65/64:ℝ)),
        HasProjectiveCircuitApproximation (n+2) (1/4) 0 (unitaryEvolution H.val t) →
          t*circuitHamiltonianSpectralWidth H ≤ 4*arcsin (1/8) := by
  obtain ⟨c,hc,A,hA,δ,hδ,hs⟩ := gaussian_superlinear_from_startup
  obtain ⟨B,hB,hm⟩ := gaussian_energy_cover
  have hmesh := ((normalized_mesh hB).const_mul A).eventually_lt_const (by simp : A*0<1)
  refine ⟨δ,hδ,?_⟩
  filter_upwards [hs,hm] with ω hω hcover
  filter_upwards [hω,hcover,hmesh] with n hn hcov hm
  intro K H t ht hfit
  let q := 42*sqrt (log (B*K))
  have hK : 0<K := by dsimp only [K]; positivity
  have hsmall : K*t < A := by
    by_contra! h
    have hp := hn t (by rwa [abs_of_nonneg ht.1]) (by simpa only [abs_of_nonneg ht.1] using ht.2) 0 hfit
    exact (mul_pos hc hK).le.not_gt (by simpa only [Nat.cast_zero] using hp)
  have hq : 0≤q := by dsimp only [q]; positivity
  have hproduct : t*q<1 := by
    have hl := mul_le_mul_of_nonneg_right (le_of_lt hsmall) (div_nonneg hq hK.le)
    rw [show K*t*(q/K)=t*q by field_simp] at hl
    exact hl.trans_lt hm
  have ha := (zeroGateApproximation_iff_enclosingArc H t ⟨1/4,by norm_num,by norm_num⟩).mp hfit
  change orbitSpectralEnclosingArcLength H t ≤ 4*arcsin ((1/4)/2) at ha
  rw [show (1/4:ℝ)/2=1/8 by norm_num] at ha
  have hb := (physical_arc_bounds H hcov ht.1).1.trans ha
  have hangle : arcsin (1/8)<π/6 := (arcsin_lt_iff_lt_sin (by constructor <;> norm_num)
    (show π/6∈Icc (-(π/2)) (π/2) from ⟨by linarith only [pi_pos],by linarith only [pi_pos]⟩)).mpr
      (by rw [sin_pi_div_six]; norm_num)
  exact (min_le_iff.mp hb).resolve_right (by linarith only [hangle,hproduct,pi_gt_three])

#print axioms gaussian_unwrapped_scalar_lags
end
end GaloisForLFunctions.HTGeometry.Dephasing.PairedFields.LongitudinalRank.QuadraticTest.FiniteDisplacements
