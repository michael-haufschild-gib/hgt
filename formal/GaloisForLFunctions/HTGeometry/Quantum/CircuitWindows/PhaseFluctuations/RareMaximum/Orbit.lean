import GaloisForLFunctions.HTGeometry.Quantum.CircuitWindows.PhaseFluctuations.RareMaximum.Basis
import GaloisForLFunctions.HTGeometry.Quantum.CircuitWindows.PhaseBoundary.SpectralTargets.NullBoundary
import GaloisForLFunctions.HTGeometry.Quantum.CircuitWindows.PhaseBoundary.UniformWindows
import GaloisForLFunctions.HTGeometry.Quantum.CircuitWindows.OrbitMaximumAtError
import GaloisForLFunctions.HTGeometry.Quantum.GaussianPath.SpectralFilling.PrefixPhaseHorizon
import GaloisForLFunctions.HTGeometry.Quantum.CircuitWindows.SharpOccupation.BudgetOccupation

/-! # A sharp obstruction to a stronger plateau law from energies alone

Conjugate the generator once. All its eigenvalues, all their integer
relations and all scalar return times are preserved. The maximum and
two occupation fractions refer to the same error and the same new
Hamiltonian. The conjugation need not preserve locality. -/

open Matrix MeasureTheory Set Filter Topology
open scoped Matrix.Norms.L2Operator
namespace GaloisForLFunctions.HTGeometry.PhaseFluctuations.RareMaximum
open SharpOccupation PhaseBoundary DiagonalSynthesis.MultiplexedPhases
open private circuit_approx_phase from GaloisForLFunctions.HTGeometry.Quantum.AttainedOrbitCircuitMaximum
open private orbit_maximum_of_budget from GaloisForLFunctions.HTGeometry.Quantum.CircuitWindows.OrbitMaximumAtError
noncomputable section
variable {K d : ℕ}

def changeFrame (H : selfAdjoint (Op K)) (W : unitaryGroup (Lab K) ℂ) :
    selfAdjoint (Op K) :=
  ⟨(W:Op K)*H.val*star (W:Op K),by
    change star ((W:Op K)*H.val*star (W:Op K)) = _
    rw [star_mul,star_star,star_mul,H.2.star_eq,mul_assoc]⟩

theorem frame_evolution (H : selfAdjoint (Op K)) (W : unitaryGroup (Lab K) ℂ)
    (t : ℝ) : unitaryEvolution (changeFrame H W).val t =
      (W:Op K)*unitaryEvolution H.val t*star (W:Op K) := by
  have hw : IsUnit (W:Op K) := ⟨⟨_,star (W:Op K),(Unitary.mem_iff.mp W.2).2,
    (Unitary.mem_iff.mp W.2).1⟩,rfl⟩
  simpa only [changeFrame,inv_eq_star_of_mem_unitary W.2] using unitaryEvolution_conj (W:Op K) H.val hw t

private theorem spectral_frame (e : Lab K ≃ Fin (d+1)) (W V : unitaryGroup (Lab K) ℂ)
    (x : UnitAddTorus (Fin d)) :
    (W:Op K) * projectiveSpectralMatrix e V x * star (W:Op K) =
      projectiveSpectralMatrix e (W*V) x := by
  let D := diagonal (fun i => fourier 1 (RHTower.zeroAnchoredPhase d x (e i)))
  change (W:Op K)*((V:Op K)*D*star (V:Op K))*star (W:Op K) =
    ((W:Op K)*(V:Op K))*D*star ((W:Op K)*(V:Op K))
  simp only [star_mul,mul_assoc]

private theorem orbit_reading (e : Lab K ≃ Fin (d+1)) (H : selfAdjoint (Op K))
    (W : unitaryGroup (Lab K) ℂ) (s : ℕ) (ε t : ℝ) :
    HasProjectiveCircuitApproximation K ε s (unitaryEvolution (changeFrame H W).val t) ↔
      RHTower.projectivePhysicalPhaseFlow (fun i => H.2.isHermitian.eigenvalues (e.symm i)) t ∈
      projectiveContinuousCircuitCaptureTarget e (W*hermitianEigenbasisUnitary H.2.isHermitian) s ε := by
  rw [frame_evolution,unitaryEvolution_eq_anchorPhase_smul_projectiveSpectralMatrix e H.2.isHermitian,
    Matrix.mul_smul,Matrix.smul_mul,spectral_frame]
  exact (circuit_approx_phase K s ε _ (by simp [Complex.norm_exp])).trans
    (mem_projectiveContinuousCircuitCaptureTarget_iff ..).symm

/-- A single limiting fraction works for every choice of observation origins. -/
def occupies (H : selfAdjoint (Op K)) (s : ℕ) (p : ℝ) : Prop :=
  ∀ a : ℝ → ℝ, Tendsto (fun T => visitFraction H s (1/10) (a T) (a T+T)) atTop (𝓝 p)

/-- A phase outside the cheap set must occur on some open time
interval, since the target is closed and the orbit dense. -/
theorem rare_orbit (hK : 128 ≤ K) (e : Lab K ≃ Fin (d+1)) (H : selfAdjoint (Op K))
    (hi : MaximallyProjectiveEnergy (fun i => H.2.isHermitian.eigenvalues (e.symm i))) :
    ∃ W : unitaryGroup (Lab K) ℂ, let J := changeFrame H W
      (∃ m : ℕ, (2^K)^2 < 2^46*K^3*m ∧ IsRecurrentOrbitCircuitMaximumAt J (1/10) m) ∧
      (∃ p : ℝ, 1-1/(2:ℝ)^K ≤ p ∧ occupies J (2^K*3) p) ∧
      (∃ p : ℝ, p ≤ 1/(2:ℝ)^(2*2^K) ∧ occupies J (nearHilbertContinuousCircuitBudget K) p) := by
  obtain ⟨V,hV⟩ := rare_basis hK
  obtain ⟨⟨z,hz⟩,hp,hq⟩ := hV e
  let B := hermitianEigenbasisUnitary H.2.isHermitian
  let W := V*B⁻¹
  let J := changeFrame H W
  let E := fun i => H.2.isHermitian.eigenvalues (e.symm i)
  let f := RHTower.zeroProjectiveFrequency E
  let A (s : ℕ) := projectiveContinuousCircuitCaptureTarget e V s (1/10)
  have he : W*hermitianEigenbasisUnitary H.2.isHermitian = V := by
    change V*B⁻¹*B=V
    rw [mul_assoc,inv_mul_cancel,mul_one]
  have hx (s : ℕ) (t : ℝ) : HasProjectiveCircuitApproximation K (1/10) s
      (unitaryEvolution J.val t) ↔ RHTower.projectivePhysicalPhaseFlow E t ∈ A s := by
    unfold J A
    rw [orbit_reading e,he]
  have hoc (s : ℕ) : occupies J s (volume.real (A s)) := by
    intro a
    have hset : finiteClockPhasePoint f ⁻¹' A s = visitSet J s (1/10) := by
      ext t
      exact (hx s t).symm
    have h := uniform_phase_fraction f
      (RHTower.maximallyProjectiveEnergy_zeroProjectiveFrequency_independent E hi)
      (A s) (isClosed_projectiveContinuousCircuitCaptureTarget e V s _).measurableSet
      (spectral_target_null e V E hi s _) a
    simpa only [hset,visitFraction,add_sub_cancel_left] using h
  refine ⟨W,?_,⟨_,hp,hoc _⟩,⟨_,hq,hoc _⟩⟩
  obtain ⟨m,hm⟩ := orbit_maximum_of_budget J (η:=1/10)
    ⟨35*(2^K)^2,fun t => (quadratic_evolution_gate_cap (by omega) J t).approx (by norm_num)⟩
  refine ⟨m,quadratic_scale hK ?_,hm⟩
  by_contra! h
  let Φ := RHTower.projectivePhysicalPhaseFlowHom E
  have hsub : range Φ ⊆ A (price K) := by
    rintro _ ⟨t,rfl⟩
    obtain ⟨c,hc,C,hC,hfit⟩ := hm.1 t
    exact (hx _ t).mp ⟨c,hc,C,hC.trans h,hfit⟩
  exact hz (closure_minimal hsub (isClosed_projectiveContinuousCircuitCaptureTarget ..)
    (RHTower.denseRange_projectivePhysicalPhaseFlowHom E hi z))

/-- Even all the energies of a typical Gaussian chain permit a change of
basis with quadratic maximum and linear typical cost in Hilbert dimension,
up to polynomial factors in the qubit count. -/
theorem gaussian_isospectral :
    ∀ᵐ ω ∂pathPauliDisorderLaw, ∀ᶠ k : ℕ in atTop, let K := k+3
      let H : selfAdjoint (Op K) := ⟨pathHamiltonian (pathPauliDisorderShell ω (k+1)),
        isSelfAdjoint_pathHamiltonian _⟩
      ∃ W : unitaryGroup (Lab K) ℂ, let J := changeFrame H W
        (∃ m : ℕ, (2^K)^2 < 2^46*K^3*m ∧ IsRecurrentOrbitCircuitMaximumAt J (1/10) m) ∧
        (∃ p : ℝ, 1-1/(2:ℝ)^K ≤ p ∧ occupies J (2^K*3) p) ∧
        (∃ p : ℝ, p ≤ 1/(2:ℝ)^(2*2^K) ∧ occupies J (nearHilbertContinuousCircuitBudget K) p) := by
  filter_upwards [gaussian_path_all_prefixes_maximally_projective] with ω hw
  filter_upwards [eventually_ge_atTop 128] with k hk K H
  let e := (qubitConfigFin K).trans (prefixPhaseEnergyEquiv k)
  exact rare_orbit (by unfold K; omega) e H (maximallyProjectiveEnergy_equiv e.symm (hw k))

#print axioms frame_evolution
#print axioms gaussian_isospectral
end
end GaloisForLFunctions.HTGeometry.PhaseFluctuations.RareMaximum
