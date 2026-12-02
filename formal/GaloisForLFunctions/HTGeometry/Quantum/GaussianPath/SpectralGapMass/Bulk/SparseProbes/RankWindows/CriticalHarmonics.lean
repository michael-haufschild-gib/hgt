import GaloisForLFunctions.HTGeometry.Quantum.GaussianPath.SpectralGapMass.Bulk.SparseProbes.RankWindows.PowerPrice
import GaloisForLFunctions.HTGeometry.Quantum.GaussianPath.SpectralGapMass.Bulk.SparseProbes.CriticalFit
import GaloisForLFunctions.HTGeometry.FiniteHorizonCStarPerturbationLaw

/-! # Gaussian attenuation of every sparse circuit harmonic at inverse-root time -/

open Matrix MeasureTheory Filter
open scoped Matrix.Norms.L2Operator Topology
namespace GaloisForLFunctions.HTGeometry.SpectralGapMass.Bulk.SparseProbes.RankWindows
noncomputable section
local instance {n : ℕ} : CStarAlgebra (Matrix (Fin n→Bool) (Fin n→Bool) ℂ) := {}

/-- At Kt² tending to x, a sparse circuit's pth harmonic is attenuated
by exp(−6p²x), uniformly over disorder-adaptive circuit and date schedules. -/
theorem gaussian_critical_residual_harmonics :
    ∀ᵐ ω ∂pathPauliDisorderLaw, ∀ (C : (n : ℕ)→TwoQubitCircuit (n+2)) (t : ℕ→ℝ) (x : ℝ),
      Tendsto (fun n => (n+2:ℕ)*(t n)^2) atTop (𝓝 x) →
      Tendsto (fun n => ((C n).gateCount:ℝ)/(n+2:ℕ)) atTop (𝓝 0) →
      ∀ p : ℕ, Tendsto (fun n =>
        let W := (C n).eval.valᴴ
        let U := unitaryEvolution (pathHamiltonian (pathPauliDisorderShell ω n)) (t n)
        regTrace ((W*U)^p)-regTrace (W^p)*(Real.exp (-6*((p:ℝ)^2*x)):ℂ)) atTop (𝓝 0) := by
  filter_upwards [gaussian_sparse_residual_modes,gaussian_spectral_profile] with ω hres hspec
  intro C t x ht hc p
  let u (n : ℕ) := pathPauliDisorderShell ω n
  let U (n : ℕ) := unitaryEvolution (pathHamiltonian (u n)) (t n)
  let W (n : ℕ) := (C n).eval.valᴴ
  let v : ℂ := Real.exp (-6*((p:ℝ)^2*x))
  have hm := hres C t (fun _ => p) (x+1) ((ht.eventually_lt_const (lt_add_one _)).mono fun _ h => h.le)
    (by simpa only [mul_zero] using hc.const_mul ((p:ℝ)^4))
  have hp : Tendsto (fun n => (n+2:ℕ)*((p:ℝ)*t n)^2) atTop (𝓝 ((p:ℝ)^2*x)) := by
    convert ht.const_mul ((p:ℝ)^2) using 1
    funext n
    ring
  have hu : Tendsto (fun n => regTrace ((U n)^p)) atTop (𝓝 v) := by
    apply (hspec (fun n => (p:ℝ)*t n) ((p:ℝ)^2*x) hp).congr
    intro n
    dsimp only [U]
    rw [←regTrace_evolution]
    congr 1
    exact (exp_real_smul_pow _ _ _).symm
  have hdiff : Tendsto (fun n => regTrace ((U n)^p)-v) atTop (𝓝 0) := by
    simpa only [sub_self] using hu.sub_const v
  have herr : Tendsto (fun n => regTrace ((W n)^p)*(regTrace ((U n)^p)-v)) atTop (𝓝 0) := by
    apply tendsto_zero_iff_norm_tendsto_zero.mpr
    apply squeeze_zero (fun n => norm_nonneg _) _ (tendsto_zero_iff_norm_tendsto_zero.mp hdiff)
    intro n
    rw [norm_mul]
    exact mul_le_of_le_one_left (norm_nonneg _) (norm_regTrace_le_one (pow_mem (Unitary.star_mem (C n).eval.2) _))
  have hh := hm.add herr
  rw [zero_add] at hh
  apply hh.congr
  intro n
  change (regTrace ((W n*U n)^p)-regTrace ((W n)^p)*regTrace ((U n)^p))+
    regTrace ((W n)^p)*(regTrace ((U n)^p)-v)=_
  ring

#print axioms gaussian_critical_residual_harmonics
end
end GaloisForLFunctions.HTGeometry.SpectralGapMass.Bulk.SparseProbes.RankWindows
