import GaloisForLFunctions.HTGeometry.Quantum.GaussianPath.SpectralJets.BoundaryField.NestedPrefixes.SingleObservation.CircuitWindows.Grid
import GaloisForLFunctions.HTGeometry.Quantum.GaussianPath.SpectralJets.BoundaryField.NestedPrefixes.SingleObservation.CircuitWindows.PrecisionDates
import GaloisForLFunctions.HTGeometry.Quantum.GaussianPath.Dephasing.GappedSpin.CentralCut.FreeAxis.DisjointSectors
import GaloisForLFunctions.HTGeometry.Quantum.CircuitWindows.MaximumOccupation

/-! # Earliest high-confidence forecast after the original first dip -/

open Filter Set MeasureTheory Real
open scoped Matrix.Norms.L2Operator ENNReal
namespace GaloisForLFunctions.HTGeometry.SpectralJets.BoundaryField.NestedPrefixes.SingleObservation
open Dephasing.GappedSpin.CentralCut.FreeAxis PrescribedTimes PrescribedTimes.ShortWindows PrecisionReturns
noncomputable section

/-- Starting at the first physical return, a cutoff covers every later
measurable forecast which leaves just the terminal field unrevealed. -/
def confidentDipCutoff (k s n : ℕ) : Prop :=
  1≤n ∧ ∀ t : PathPauliDisorder→ℝ, Measurable t → (∀ ω, (n:ℝ)≤t ω) →
    pathPauliDisorderLaw (gridHit k (prefixDip k s (1/10)) t) ≤
      ENNReal.ofReal (4*(1/2:ℝ)^(2^(k+3):ℕ))

/-- On the nearly conserved spin sector every actual half-budget return
starts a cheap interval. The same sector works for every return budget. -/
private theorem return_grid_hit {k B s : ℕ} {T : ℝ}
    (ω : PathPauliDisorder) (hB : 2*B≤nearHilbertContinuousCircuitBudget (k+3))
    (hs : s≤nearHilbertContinuousCircuitBudget (k+3)/2)
    (hfit : HasProjectiveCircuitApproximation (k+3) (1/100) B
      (unitaryEvolution (pathHamiltonian (pathPauliDisorderShell ω (k+1))) T)) :
    ω∈gridHit k (prefixDip k s (1/10)) (fun _ => T) := by
  let K := k+3
  let P := nearHilbertContinuousCircuitBudget K
  let H := prefixGenerator (k+1) (prefixPoint k ω)
  have hgen : H.val=pathHamiltonian (pathPauliDisorderShell ω (k+1)) := numberedGenerator_shell _
  have hv := (firstVisit_isLeast H (prefixCrossing k ω) s (by norm_num : (0:ℝ)<1/10)).1.2
  rw [←hgen] at hfit
  obtain ⟨z,hz,W,hW,he⟩ := affordable_add_time H hv hfit
  have hsize : P≤2^K/(32*(K+1)) := by
    change 2^K/(64*(K+1))≤2^K/(32*(K+1))
    exact Nat.div_le_div_left (by omega) (by positivity)
  refine ⟨0,z,hz,W,hW.trans ((show s+B≤P by change 2*B≤P at hB; change s≤P/2 at hs; omega).trans hsize),?_⟩
  change ‖unitaryEvolution _ (prefixDip k s (1/10) ω+(T+(↑(0 : ℕ):ℝ)))-_‖≤_
  rw [Nat.cast_zero,add_zero,←hgen]
  exact he.trans (by norm_num)

/-- The least high-confidence delay exists for each original first return.
Its logarithm must already be of order Hilbert dimension, even though the
selection has access to every coefficient except one. -/
theorem gaussian_least_dip_forecast_cutoff :
    ∃ C> (0:ℝ), ∀ᶠ k : ℕ in atTop, ∀ s≤nearHilbertContinuousCircuitBudget (k+3)/2,
      ∃ n : ℕ, IsLeast {j | confidentDipCutoff k s j} n ∧
        ((2:ℝ)^(k+3)-2)*log 2-C*(k+3:ℕ)^2≤6*log (n:ℝ) := by
  classical
  obtain ⟨C,hC,hsector⟩ := positive_sixth_power_sector
  refine ⟨C,hC,?_⟩
  filter_upwards [uniform_exterior_threshold,hsector] with k hlate hbox s hs
  obtain ⟨T,ht⟩ := hlate (prefixDip k s (1/10)) (measurable_prefixDip _ _ (by norm_num))
  have hex : ∃ j, confidentDipCutoff k s j :=
    ⟨max 1 T,le_max_left ..,fun t hm hh => ht t hm (fun ω => (Nat.cast_le.mpr (le_max_right 1 T)).trans (hh ω))⟩
  let n := Nat.find hex
  have hn : confidentDipCutoff k s n := Nat.find_spec hex
  refine ⟨n,⟨hn,fun j hj => Nat.find_min' hex hj⟩,?_⟩
  have hn₁ : 1≤(n:ℝ) := by exact_mod_cast hn.1
  obtain ⟨B,E,hB,_,hprob,hprop⟩ := hbox n hn₁
  have hsub : E⊆gridHit k (prefixDip k s (1/10)) (fun _ => (n:ℝ)) := fun ω hω =>
    return_grid_hit ω hB hs ((hprop ω hω).2.2 n (le_of_eq (abs_of_nonneg (Nat.cast_nonneg n))))
  have hb := (measure_mono hsub).trans (hn.2 (fun _ => n) measurable_const (fun _ => le_rfl))
  have hn₀ : 0<(n:ℝ) := zero_lt_one.trans_le hn₁
  have hm : pathPauliDisorderLaw.real E≤4*(1/2:ℝ)^(2^(k+3):ℕ) :=
    (ENNReal.toReal_mono ENNReal.ofReal_ne_top hb).trans_eq (ENNReal.toReal_ofReal (by positivity))
  have hl := log_le_log (exp_pos _) (hprob.trans (mul_le_mul_of_nonneg_left hm (by positivity)))
  rw [log_exp,log_mul (pow_ne_zero _ hn₀.ne') (by positivity),
    log_mul (by norm_num) (by positivity),log_pow,log_pow,show (4:ℝ)=2^2 by norm_num,
    log_pow,one_div,log_inv] at hl
  push_cast at hl ⊢
  linarith only [hl]

#print axioms gaussian_least_dip_forecast_cutoff
end
end GaloisForLFunctions.HTGeometry.SpectralJets.BoundaryField.NestedPrefixes.SingleObservation
