import GaloisForLFunctions.HTGeometry.Quantum.CircuitWindows.PhaseFluctuations.CircuitCorrelations.PhysicalDephasing.QuantileMaximum
import GaloisForLFunctions.HTGeometry.Quantum.GaussianPath.LocalSimulation.Precision.BinaryCompiler

/-! # A uniform spectral-spacing bound on the physical plateau maximum -/

open Matrix Filter MeasureTheory
open scoped Matrix.Norms.L2Operator
namespace GaloisForLFunctions.HTGeometry.PhaseFluctuations.CircuitCorrelations.PhysicalDephasing
noncomputable section
private abbrev Reg (K : ℕ) := Matrix (Fin K → Bool) (Fin K → Bool) ℂ

private theorem volume_bits_exist (K : ℕ) (T : ℝ) :
    ∃ d : ℕ, K≤d ∧ (2:ℝ)^17*((K:ℝ)*(1+T)) ≤ (2:ℝ)^d := by
  obtain ⟨N,hN⟩ := exists_nat_gt ((2:ℝ)^17*((K:ℝ)*(1+T)))
  refine ⟨max N K,le_max_right ..,hN.le.trans ?_⟩
  exact_mod_cast ((le_max_left N K).trans (Nat.lt_two_pow_self (n:=max N K)).le)

/-- Minimum binary simulation scale covering the spacetime volume
at seventeen bits of projective precision. -/
def volumeBits (K : ℕ) (T : ℝ) := Nat.find (volume_bits_exist K T)

/-- A fixed-error local simulation on the original register through time T. -/
def windowGateBound (K : ℕ) (T : ℝ) :=
  ⌊(K:ℝ)*(1+T)*(2:ℝ)^(5*(volumeBits K T).sqrt+17)⌋₊

/-- The measured quantile and the energy spacing profile alone bound the
recurrent maximum. The same inequality holds at every positive scale on
one draw, so the scale may be chosen after observing the spectrum. -/
theorem gaussian_maximum_from_spacing_profile :
    ∀ᵐ ω ∂pathPauliDisorderLaw, ∀ᶠ k : ℕ in atTop, let K := k+3
      let H : selfAdjoint (Reg K) := ⟨pathHamiltonian (pathPauliDisorderShell ω (k+1)),isSelfAdjoint_pathHamiltonian _⟩
      let V := hermitianEigenbasisUnitary H.2.isHermitian
      let e := (qubitConfigFin K).trans (prefixPhaseEnergyEquiv k)
      let hK : 2≤K := by dsimp [K]; omega
      let s := phaseQuantile hK e V
      ∃ m > nearHilbertContinuousCircuitBudget K, IsRecurrentOrbitCircuitMaximumAt H (1/10) m ∧
        ∀ g > (0:ℝ), let r := unresolvedCount H.2.isHermitian.eigenvalues g
          let b := r*(35*2^K)+windowGateBound K (resolvingWindow g)
          m ≤ roundedBudget K (b+(s+s)+b) := by
  classical
  filter_upwards [gaussian_recurrent_maximum_profile,LocalPatches.gaussian_binary_precision_compiler] with ω hmax hsim
  filter_upwards [hmax,(tendsto_add_atTop_nat 1).eventually hsim] with k hk hs
  intro K H V e hK s
  obtain ⟨m,hlo,hm,hbudget⟩ := hk
  refine ⟨m,hlo,hm,?_⟩
  intro g hg r b
  let T := resolvingWindow g
  let d := volumeBits K T
  obtain ⟨hKd,hvol⟩ := Nat.find_spec (volume_bits_exist K T)
  have hb : driftCost hK H T ≤ windowGateBound K T := by
    unfold driftCost
    apply Nat.find_min'
    intro t ht
    have hsize : (K:ℝ)*(1+|t|)≤K*(1+T) :=
      mul_le_mul_of_nonneg_left (add_le_add le_rfl ht) (Nat.cast_nonneg K)
    have hv := (mul_le_mul_of_nonneg_left hsize (show 0≤(2:ℝ)^17 by positivity)).trans hvol
    obtain ⟨j,hf,hj⟩ := hs t 17 d hKd hv
    apply LocalPatches.approx_enlarge hf (by norm_num)
    exact Nat.le_floor (hj.trans (mul_le_mul_of_nonneg_right hsize (by positivity)))
  apply (hbudget g hg).trans
  unfold profileBudget roundedBudget
  change _ ≤ 4*(K+1)*10000^3*(((b+(s+s)+b)+(b+(s+s)+b))+2*K+1)+(b+(s+s)+b)
  dsimp only [b]
  gcongr

#print axioms gaussian_maximum_from_spacing_profile
end
end GaloisForLFunctions.HTGeometry.PhaseFluctuations.CircuitCorrelations.PhysicalDephasing
