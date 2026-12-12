import GaloisForLFunctions.HTGeometry.Quantum.GaussianPath.ControlCost.Threshold
import GaloisForLFunctions.HTGeometry.Quantum.CircuitSynthesis.PauliAction.Circuits
import GaloisForLFunctions.HTGeometry.Quantum.GaussianPath.SpectralJets.PrunedSpectrum.Deadline
import GaloisForLFunctions.HTGeometry.Quantum.GaussianPath.LocalSimulation.CrossingWidth

/-! # Control cost throughout a robust crossing

The first physical crossing excludes all cheaper controls on
both sides. The same interval excludes arbitrary circuits of
small total chord length, regardless of their gate count. -/

open MeasureTheory Filter Set
open scoped Matrix.Norms.L2Operator Topology
namespace GaloisForLFunctions.HTGeometry.PauliAction
noncomputable section
open SharpOccupation SpectralJets.PrunedSpectrum
open LocalPatches ReturnExcursions.Iterated
open SpectralJets.BoundaryField.NestedPrefixes.SingleObservation
open private iterated_crossing_zero_eq_prefixCrossing from
  GaloisForLFunctions.HTGeometry.Quantum.GaussianPath.SpectralJets.BoundaryField.NestedPrefixes.SingleObservation.CircuitWindows.ExplicitFejerResultantWaitLaws

private theorem margin_small {K : ℕ} (h : 6 ≤ K) : 1/(2:ℝ)^(2*K) ≤ 1/4096 := by
  rw [show (4096:ℝ)=2^12 by norm_num]
  exact one_div_le_one_div_of_le (by norm_num) (pow_le_pow_right₀ (by norm_num) (by omega))

theorem gaussian_crossing :
    ∀ᵐ ω ∂pathPauliDisorderLaw, ∀ᶠ k : ℕ in atTop,
      let K := k+3
      let H : selfAdjoint (Reg K) :=
        ⟨pathHamiltonian (pathPauliDisorderShell ω (k+1)),isSelfAdjoint_pathHamiltonian _⟩
      let P := nearHilbertContinuousCircuitBudget K
      let σ := prefixCrossing k ω
      IsLeast {v : ℝ | 0 ≤ v ∧ 9/80 ≤ orbitCircuitDistance H P v} σ ∧
      σ ≤ (1/2:ℝ)^(2^K:ℕ)*window K ∧
      ∀ t : ℝ, |σ-t| ≤ localCrossingWidth K →
        (¬Affordable (unitaryEvolution H.val t) (threshold K) (1/10)) ∧
        ∀ (C : TwoQubitCircuit K) (z : ℂ), ‖z‖=1 →
          ‖unitaryEvolution H.val t-z • C.eval.val‖ ≤ 1/10 →
            threshold K < 8*Real.pi*effort C := by
  filter_upwards [gaussian_crossing_deadline,gaussian_local_travel_at_error] with ω hc hw
  filter_upwards [hc,hw,(tendsto_add_atTop_nat 3).eventually (scale_sublinear 50),
    eventually_ge_atTop 3] with k hcross htravel hs h₃
  intro K H P σ
  have hk : 6 ≤ K := by dsimp only [K]; omega
  have hP : P ≤ 2^K/(32*(K+1)) := Nat.div_le_div_left
    (by omega : 32*(K+1) ≤ 64*(K+1)) (by omega)
  have heq : crossing H P 0 = σ := iterated_crossing_zero_eq_prefixCrossing ω k
  have hh := hcross P hP 0
  change IsLeast {v : ℝ | 0 ≤ v ∧ 9/80 ≤ orbitCircuitDistance H P v} (crossing H P 0) ∧
    crossing H P 0-0 ≤ (1/2:ℝ)^(2^K:ℕ)*window K at hh
  rw [heq,sub_zero] at hh
  refine ⟨hh.1,hh.2,?_⟩
  intro t ht
  have hn : ¬Affordable (unitaryEvolution H.val t) (threshold K) (1/10) := by
    intro ha
    have hf := threshold_simulation (by omega : 2 ≤ K) hs (threshold_pos K).le le_rfl le_rfl ha
    exact ht.not_gt (htravel _ (by linarith only [margin_small hk]) σ t hh.1.1.2
      _ (half_budget K) hf)
  exact ⟨hn,fun _ _ hz h => lt_of_not_ge fun h' => hn (affordable_of_effort hz h h')⟩

theorem gaussian_occupation :
    ∀ᵐ ω ∂pathPauliDisorderLaw, ∀ᶠ k : ℕ in atTop,
      let K := k+3
      let H := pathHamiltonian (pathPauliDisorderShell ω (k+1))
      ∀ u T : ℝ, window K ≤ T →
        volume.real ({t | Affordable (unitaryEvolution H t) (threshold K) (1/10)} ∩
          Icc u (u+T)) ≤ (1/2:ℝ)^(2^K:ℕ)*T := by
  filter_upwards [gaussian_early_occupation] with ω hw
  filter_upwards [hw,(tendsto_add_atTop_nat 3).eventually (scale_sublinear 50),
    eventually_ge_atTop 3] with k hocc hs h₃
  intro K H u T ht
  have hk : 6 ≤ K := by dsimp only [K]; omega
  have hq : quota K ≤ 2^K/(32*(K+1)) := (half_budget K).trans
    ((Nat.div_le_self _ _).trans (Nat.div_le_div_left (by omega) (by omega)))
  apply le_trans _ (hocc _ hq _ le_rfl u T ht)
  apply measureReal_mono _ (measure_ne_top_of_subset inter_subset_right measure_Icc_lt_top.ne)
  exact inter_subset_inter_left _ fun _ ha => threshold_simulation (by omega : 2 ≤ K) hs
    (threshold_pos K).le le_rfl (by linarith only [margin_small hk]) ha

#print axioms gaussian_crossing
#print axioms gaussian_occupation

end
end GaloisForLFunctions.HTGeometry.PauliAction
