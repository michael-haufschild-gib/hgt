import GaloisForLFunctions.HTGeometry.Quantum.GaussianPath.SpectralGapMass.Bulk.SparseProbes.PowerTrace
import GaloisForLFunctions.HTGeometry.Quantum.GaussianPath.SpectralGapMass.Bulk.SparseProbes.FrozenLaw

/-! # Fourier modes of the circuit residual on the initial ascent -/

open Matrix MeasureTheory Filter
open scoped Matrix.Norms.L2Operator Topology
namespace GaloisForLFunctions.HTGeometry.SpectralGapMass.Bulk.SparseProbes.RankWindows
noncomputable section

/-- Difference between the relative spectral moment and the product of
the circuit and physical spectral moments. -/
def residualMoment {n : ℕ} (u : PathShell n) (C : TwoQubitCircuit (n+2)) (t : ℝ) (p : ℕ) :=
  let U := unitaryEvolution (pathHamiltonian u) t
  let W := C.eval.valᴴ
  regTrace ((W*U)^p)-regTrace (W^p)*regTrace (U^p)

/-- A mode of order p pays p to the fourth power in the covariance bound.
The estimate is simultaneous in the times, modes and physical circuits. -/
theorem gaussian_residual_power_price :
    ∃ B > (0:ℝ), ∀ᵐ ω ∂pathPauliDisorderLaw, ∀ᶠ n : ℕ in atTop,
      ∀ (C : TwoQubitCircuit (n+2)) (t : ℝ) (p : ℕ),
      ‖residualMoment (pathPauliDisorderShell ω n) C t p‖^4 ≤
        B*((n+2:ℕ)*t^2)^2*((p:ℝ)^4*((C.gateCount:ℝ)/(n+2:ℕ))) := by
  obtain ⟨A,hA,h⟩ := LocalPatches.gaussian_power_mass 4
  refine ⟨672*A,by positivity,?_⟩
  filter_upwards [h] with ω hw
  filter_upwards [hw] with n hn
  intro C t p
  let u := pathPauliDisorderShell ω n
  let g := 2* |t| *Real.sqrt (∑ l ∈ C.touchedSites.biUnion pathIncidentLabels, (u l)^2)
  have hpow : ‖residualMoment u C t p‖≤(p:ℝ)*g := by
    apply (supported_power_covariance C.touchedSites u t p C.eval.valᴴ
      (Unitary.star_mem C.eval.2) C.isSiteSupported_touchedSites.conjTranspose).trans_eq
    dsimp only [g]
    ring
  have hi := circuit_incident_fourth u t C
  have hg := hi.trans (mul_le_mul_of_nonneg_left hn (by positivity))
  calc
    _ ≤ ((p:ℝ)*g)^4 := pow_le_pow_left₀ (norm_nonneg _) hpow 4
    _ = (p:ℝ)^4*g^4 := mul_pow ..
    _ ≤ _ := mul_le_mul_of_nonneg_left hg (pow_nonneg (Nat.cast_nonneg _) _)
    _ = _ := by field_simp [show ((n+2:ℕ):ℝ)≠0 by positivity]

/-- At bounded squared-time scale, any sequence of modes with
p⁴ times gate density vanishing has asymptotically factorized traces. -/
theorem gaussian_sparse_residual_modes :
    ∀ᵐ ω ∂pathPauliDisorderLaw, ∀ (C : (n : ℕ)→TwoQubitCircuit (n+2)) (t : ℕ→ℝ) (p : ℕ→ℕ) (B : ℝ),
      (∀ᶠ n in atTop, (n+2:ℕ)*(t n)^2≤B) →
      Tendsto (fun n => (p n:ℝ)^4*(((C n).gateCount:ℝ)/(n+2:ℕ))) atTop (𝓝 0) →
      Tendsto (fun n => residualMoment (pathPauliDisorderShell ω n) (C n) (t n) (p n)) atTop (𝓝 0) := by
  obtain ⟨A,hA,h⟩ := gaussian_residual_power_price
  filter_upwards [h] with ω hw
  intro C t p B ht hc
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  let M := A*(|B|+1)^2
  have hM : 0<M := by dsimp only [M]; positivity
  filter_upwards [hw,ht,hc.eventually_lt_const (div_pos (pow_pos hε 4) hM)] with n hn htime hcost
  rw [dist_zero_right]
  apply lt_of_not_ge
  intro bad
  have hb := htime.trans ((le_abs_self B).trans (le_add_of_nonneg_right zero_le_one))
  have hsq := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hb 2) hA.le
  have hbound := (hn (C n) (t n) (p n)).trans (mul_le_mul_of_nonneg_right hsq (by positivity))
  have hlo := (pow_le_pow_left₀ hε.le bad 4).trans hbound
  have hhi := (lt_div_iff₀ hM).mp hcost
  change ε^4 ≤ M*_ at hlo
  exact hlo.not_gt (by simpa only [mul_comm M] using hhi)

#print axioms gaussian_sparse_residual_modes
end
end GaloisForLFunctions.HTGeometry.SpectralGapMass.Bulk.SparseProbes.RankWindows
