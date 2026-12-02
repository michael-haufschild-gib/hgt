import GaloisForLFunctions.HTGeometry.Quantum.GaussianPath.Dephasing.PairedFields.SpectralEdge.IndependentFields.LongitudinalRank.QuadraticTest.FiniteDisplacements.GapMotion
import GaloisForLFunctions.HTGeometry.Quantum.GaussianPath.Dephasing.PairedFields.SpectralEdge.IndependentFields.LongitudinalRank.QuadraticTest.FiniteDisplacements.AntipodalBarrier.HalfTurns

/-! # An antipodal eigenphase pair along every continuous retiming -/

open Matrix Finset MeasureTheory Filter Real Set Function
open scoped Matrix.Norms.L2Operator
namespace GaloisForLFunctions.HTGeometry.Dephasing.PairedFields.LongitudinalRank.QuadraticTest.FiniteDisplacements
open private shift_difference from GaloisForLFunctions.HTGeometry.Quantum.GaussianPath.Dephasing.PairedFields.SpectralEdge.IndependentFields.LongitudinalRank.QuadraticTest.FiniteDisplacements.DeletionPrice
noncomputable section

theorem shift_zero {n : ℕ} (h : Coeff n) (q : PathLabel n) : shift h q 0=h := by
  rw [shift,add_zero,update_eq_self]

/-- A fixed ordered energy on a unit Pauli pencil is one-Lipschitz
even at a multiple eigenvalue. -/
theorem energy_lipschitz {n : ℕ} (h : Coeff n) (q : PathLabel n) (j) :
    LipschitzWith 1 (fun x : ℝ => energy (shift h q x) j) := by
  apply LipschitzWith.of_dist_le_mul
  intro x y
  simp only [NNReal.coe_one,one_mul,Real.dist_eq]
  let H (a : ℝ) := (generator (shift h q a)).val
  have he : H x-H y=((x-y:ℝ):ℂ) • finitePauliMatrix (pathWord q) := by
    rw [show H x-H y=(H x-(generator h).val)-(H y-(generator h).val) by abel,
      shift_difference,shift_difference,Complex.ofReal_sub,sub_smul]
  have hh := ordered_displacement (generator (shift h q x)).2.isHermitian (generator (shift h q y)).2.isHermitian j
  change |energy (shift h q x) j-energy (shift h q y) j|≤‖H x-H y‖ at hh
  rwa [he,norm_smul,norm_finitePauliMatrix,mul_one,Complex.norm_real,Real.norm_eq_abs] at hh

/-- Along any continuous date correction through the field interval,
two surviving levels become exactly antipodal. At that setting the best
scalar approximation has operator error at least √2. -/
theorem gaussian_antipodal_barrier :
    ∀ᵐ ω ∂pathPauliDisorderLaw, ∀ᶠ n : ℕ in atTop,
      let K : ℝ := (n+2:ℕ)
      let D := (2:ℝ)^(n+2)
      let h : Coeff n := fun i => pathPauliDisorderShell ω n i
      ∀ (v : Fin (n+2)) (d : ℝ), d≠0 → |d|≤1/K^16 →
        let q : PathLabel n := .inl (v,2)
        ∀ τ : ℝ→ℝ, ContinuousOn τ (uIcc 0 d) → 8*(2*π+1)*K^17 < |d*τ 0| →
          ∀ T : Finset (Fin (n+2)→Bool), (T.card:ℝ)≤D/K^17 →
            ∃ x∈uIcc 0 d, ∃ i∈Tᶜ, ∃ j∈Tᶜ, ∃ k : ℤ,
              let H := generator (shift h q x)
              τ x*(-energy (shift h q x) i/(2*π))-τ x*(-energy (shift h q x) j/(2*π))=(k:ℝ)+1/2 ∧
              sqrt 2≤orbitCircuitDistance H 0 (τ x) := by
  filter_upwards [gaussian_unwrapped_gap_motion] with ω hω
  filter_upwards [hω] with n hn
  intro K D h v d hd hsmall q τ hτ hscale T hT
  obtain ⟨i,hi,j,hj,hm⟩ := hn v d hd hsmall (τ 0) (τ d) (2*π) two_pi_pos.le hscale T hT
  let g (x : ℝ) := τ x*(-energy (shift h q x) i/(2*π))-τ x*(-energy (shift h q x) j/(2*π))
  have hc (l) := (energy_lipschitz h q l).continuous
  have hg : ContinuousOn g (uIcc 0 d) :=
    (hτ.mul (((hc i).neg.div_const _).continuousOn)).sub (hτ.mul (((hc j).neg.div_const _).continuousOn))
  have he : g d-g 0= -(τ d*(energy (shift h q d) i-energy (shift h q d) j)-
      τ 0*(energy h i-energy h j))/(2*π) := by
    dsimp only [g]
    rw [shift_zero]
    ring
  have hmove : 1 < |g d-g 0| := by
    rw [he,abs_div,abs_neg,abs_of_pos two_pi_pos,lt_div_iff₀ two_pi_pos,one_mul]
    exact hm
  obtain ⟨x,hx,k,hk⟩ := crosses_half_turn g hg hmove
  exact ⟨x,hx,i,hi,j,hj,k,hk,half_turn_scalar_floor _ i j (τ x) k hk⟩

#print axioms gaussian_antipodal_barrier
end
end GaloisForLFunctions.HTGeometry.Dephasing.PairedFields.LongitudinalRank.QuadraticTest.FiniteDisplacements
