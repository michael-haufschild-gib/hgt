import GaloisForLFunctions.HTGeometry.Quantum.GaussianPath.LocalLogarithms.Recovery
import GaloisForLFunctions.HTGeometry.Quantum.GaussianPath.RampCeiling.BlockCircuits

/-! # The physical time subdivision is the only static local root -/
open Matrix MeasureTheory
open scoped Matrix.Norms.L2Operator
namespace GaloisForLFunctions.HTGeometry.LocalLogarithms
noncomputable section

private theorem shell_powers {n : ℕ} (v : PathShell n) (q : ℕ) :
    unitaryEvolution (pathHamiltonian ((q:ℝ) • v)) 1 =
      unitaryEvolution (pathHamiltonian v) 1^q := by
  change unitaryEvolution (pathHamiltonianLM n ((q:ℝ) • v)) 1=_
  rw [map_smul,unitaryEvolution_smul_one]
  change unitaryEvolution (pathHamiltonian v) (q:ℝ)=_
  simpa only [mul_one] using RampCeiling.unitaryEvolution_nat_mul (pathHamiltonian v) q 1

/-- For any root order, observed date and free global phase, the only
path generator producing a root has exactly the physical subdivision
of every integrated coupling, including at a spectral collision. -/
theorem gaussian_unique_local_root :
    ∀ᵐ ω ∂pathPauliDisorderLaw, ∀ k : ℕ, 2 ≤ k →
      let u := pathPauliDisorderShell ω (k+1)
      ∀ q : ℕ, 0<q → ∀ t : ℝ, t≠0 → ∀ v : PathShell (k+1),
        (∃ z : ℂ, ‖z‖=1 ∧ unitaryEvolution (pathHamiltonian v) 1^q=
            z • unitaryEvolution (pathHamiltonian u) t) ↔ v=(t/(q:ℝ)) • u := by
  filter_upwards [gaussian_unique_local_logarithm] with ω hω k hk
  intro u q hq t ht v
  have hq' : (q:ℝ)≠0 := (Nat.cast_pos.mpr hq).ne'
  constructor
  · rintro ⟨z,hz,h⟩
    have hv := hω k hk t ht ((q:ℝ) • v) z hz (by rwa [shell_powers])
    have hh := congrArg (fun x : PathShell (k+1) => (q:ℝ)⁻¹ • x) hv
    simpa only [smul_smul,inv_mul_cancel₀ hq',one_smul,div_eq_inv_mul] using hh
  · intro hv
    refine ⟨1,norm_one,?_⟩
    rw [one_smul,←shell_powers,hv,smul_smul,show (q:ℝ)*(t/q)=t by field_simp]
    change unitaryEvolution (pathHamiltonianLM _ (t • u)) 1=_
    rw [map_smul,unitaryEvolution_smul_one]
    rfl

#print axioms gaussian_unique_local_root
end
end GaloisForLFunctions.HTGeometry.LocalLogarithms
