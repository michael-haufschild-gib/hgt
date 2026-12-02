import GaloisForLFunctions.HTGeometry.Quantum.GaussianPath.SpectralGapMass.Bulk.SparseProbes.RankWindows.SpectralLaw
import GaloisForLFunctions.HTGeometry.Quantum.GaussianPath.SpectralGapMass.Bulk.SparseProbes.RankWindows.UniformModes
import GaloisForLFunctions.HTGeometry.Quantum.CircuitWindows.AngularError.Products

/-! # Haar eigenphases after arbitrary sublinear circuits at bounded dates -/

open Matrix Filter MeasureTheory
open scoped Matrix.Norms.L2Operator Topology
namespace GaloisForLFunctions.HTGeometry.SpectralGapMass.Bulk.SparseProbes.RankWindows
open private phase_unitary from GaloisForLFunctions.HTGeometry.Quantum.CircuitWindows.AngularError.Products
noncomputable section
private abbrev Reg (N : ℕ) := Matrix (Fin N→Bool) (Fin N→Bool) ℂ

/-- Relative spectrum after removing the circuit and an arbitrary global phase. -/
def relativeUnitary {n : ℕ} (u : PathShell n) (C : TwoQubitCircuit (n+2)) (t : ℝ)
    (z : ℂ) (hz : ‖z‖=1) : unitary (Reg (n+2)) :=
  ⟨star (z • C.eval.val)*unitaryEvolution (pathHamiltonian u) t,
    mul_mem (Unitary.star_mem (phase_unitary C.eval.2 hz))
      (unitaryEvolution_mem_unitary (isSelfAdjoint_pathHamiltonian u) t)⟩

private theorem relative_norm {n : ℕ} (u : PathShell n) (C : TwoQubitCircuit (n+2)) (t : ℝ)
    (z : ℂ) (hz : ‖z‖=1) (p : ℕ) :
    ‖regTrace ((relativeUnitary u C t z hz).val^p)‖ =
      ‖regTrace ((C.eval.valᴴ*unitaryEvolution (pathHamiltonian u) t)^p)‖ := by
  simp only [relativeUnitary,star_smul,Matrix.smul_mul,smul_pow,regTrace,Matrix.trace_smul,
    norm_div,norm_smul,norm_pow,norm_star,hz,one_pow,one_mul,Matrix.star_eq_conjTranspose]

/-- Almost surely every bounded sequence of dates with Kt² diverging gives
uniformly distributed relative phases, for every disorder-dependent choice
of sublinear circuit and global phase. -/
theorem gaussian_relative_haar :
    ∀ᵐ ω ∂pathPauliDisorderLaw, ∀ (C : (n : ℕ)→TwoQubitCircuit (n+2)) (t : ℕ→ℝ)
      (z : ℕ→ℂ) (hz : ∀ n, ‖z n‖=1) (T : ℝ),
      (∀ᶠ n in atTop, |t n|≤T) → Tendsto (fun n => (n+2:ℕ)*(t n)^2) atTop atTop →
      Tendsto (fun n => ((C n).gateCount:ℝ)/(n+2:ℕ)) atTop (𝓝 0) →
      Tendsto (fun n => spectralLaw (relativeUnitary (pathPauliDisorderShell ω n) (C n) (t n) (z n) (hz n)))
        atTop (𝓝 PhysicalTimes.uniformAngles) := by
  choose A c _ hc h using fun p k : ℕ => gaussian_bounded_relative_mode (p+1) (Nat.succ_pos _)
    (T:=(k:ℝ)+1) (by positivity : 0<1/((k:ℝ)+1))
  filter_upwards [ae_all_iff.mpr (fun p => ae_all_iff.mpr (h p))] with ω hw
  intro C t z hz T ht hlate hcost
  apply PhysicalTimes.haar_of_positive_moments
  intro p
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  obtain ⟨k,hk⟩ := exists_nat_gt (max T (1/ε))
  have hT := (le_max_left T (1/ε)).trans_lt (hk.trans (lt_add_one _))
  have he := (le_max_right T (1/ε)).trans_lt (hk.trans (lt_add_one _))
  have hε' : 1/((k:ℝ)+1)<ε := (div_lt_iff₀ (by positivity)).mpr
    (by simpa only [mul_comm ε] using (div_lt_iff₀ hε).mp he)
  filter_upwards [hw p k,ht,hlate.eventually_ge_atTop (A p k),
    hcost.eventually_lt_const (hc p k)] with n hn htn ha hC
  rw [dist_zero_right,spectral_moment,relative_norm]
  exact (hn (t n) ha (htn.trans hT.le) (C n) ((div_le_iff₀ (by positivity)).mp hC.le)).trans hε'

#print axioms gaussian_relative_haar
end
end GaloisForLFunctions.HTGeometry.SpectralGapMass.Bulk.SparseProbes.RankWindows
