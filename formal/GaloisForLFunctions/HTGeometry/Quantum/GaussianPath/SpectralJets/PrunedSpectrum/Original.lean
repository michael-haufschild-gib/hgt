import GaloisForLFunctions.HTGeometry.Quantum.GaussianPath.SpectralJets.PrunedSpectrum.Deadline
import GaloisForLFunctions.HTGeometry.Quantum.GaussianPath.LocalSimulation.CrossingWidth
import Mathlib.Analysis.Real.Pi.Bounds

/-! # A near-linear exponent in Hilbert dimension for the original first return -/

open Filter MeasureTheory Set
open scoped Matrix.Norms.L2Operator
namespace GaloisForLFunctions.HTGeometry.SpectralJets.PrunedSpectrum
noncomputable section
open BoundaryField.NestedPrefixes.SingleObservation ReturnExcursions.Iterated
open PrecisionReturns LocalPatches
open private iterated_crossing_zero_eq_prefixCrossing from
  GaloisForLFunctions.HTGeometry.Quantum.GaussianPath.SpectralJets.BoundaryField.NestedPrefixes.SingleObservation.CircuitWindows.ExplicitFejerResultantWaitLaws

private theorem scalar_deadline {K : ℕ} (H : selfAdjoint (SharpOccupation.Register K))
    (s : ℕ) {σ : ℝ} (hσ : 0 ≤ σ) :
    firstVisit H σ s (1/10) ≤ (σ+1)*(64:ℝ)^(2^K-1) := by
  have hd : 0 < (2:ℕ)^K := Nat.two_pow_pos _
  let e : (Fin K → Bool) ≃ Fin ((2^K-1)+1) := (Fintype.equivFin _).trans
    (finCongr (by simp only [Fintype.card_fun,Fintype.card_bool,Fintype.card_fin]; omega))
  obtain ⟨t,ht,z,hz,C,hC,he⟩ := projective_operator_zero_gate_return_after e H σ 63
  rw [abs_of_nonneg hσ] at ht
  have hw : 2*Real.pi/((63:ℕ)+1:ℝ) ≤ 1/10 := by
    norm_num
    linarith only [Real.pi_lt_d2]
  have hv := firstVisit_isLeast H σ s (by norm_num : (0:ℝ)<1/10)
  apply (hv.2 ⟨by linarith only [ht.1],z,hz,C,hC.trans (Nat.zero_le s),he.trans hw⟩).trans
  simpa only [Nat.cast_ofNat,show (63:ℝ)+1=64 by norm_num] using ht.2

private theorem absorb_period {K : ℕ} (hK : 1 ≤ K) {σ : ℝ}
    (hσ : σ ≤ (1/2:ℝ)^(2^K)*window K) :
    (σ+1)*(64:ℝ)^(2^K-1) ≤ 32^(2^K)*window K := by
  let D : ℕ := 2^K
  have hd : 1 ≤ D := Nat.two_pow_pos _
  have hbase : 1 ≤ (1/2:ℝ)^D*window K := by
    rw [one_div,inv_pow,inv_mul_eq_div,one_le_div (by positivity)]
    apply pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2)
    exact Nat.le_mul_of_pos_left D (Nat.mul_pos (by norm_num) (Nat.one_le_pow _ _ hK))
  have hσ' : σ+1 ≤ 64*((1/2:ℝ)^D*window K) := by
    change σ ≤ (1/2:ℝ)^D*window K at hσ
    linarith only [hσ,hbase]
  apply (mul_le_mul_of_nonneg_right hσ' (by positivity : 0 ≤ (64:ℝ)^(D-1))).trans_eq
  rw [mul_right_comm,←pow_succ',Nat.sub_add_cancel hd,←mul_assoc,←mul_pow,
    show (64:ℝ)*(1/2)=32 by norm_num]

/-- On the original excursion the first affordable date at any budget
is at most 32^D times the common record length. The smaller budgets
simultaneously retain the local-simulation lower bound on elapsed time. -/
theorem gaussian_original_deadline :
    ∀ᵐ ω ∂pathPauliDisorderLaw, ∀ᶠ k : ℕ in atTop,
      let K := k+3
      let D : ℕ := 2^K
      let H : selfAdjoint (SharpOccupation.Register K) :=
        ⟨pathHamiltonian (pathPauliDisorderShell ω (k+1)),isSelfAdjoint_pathHamiltonian _⟩
      let P := nearHilbertContinuousCircuitBudget K
      let σ := prefixCrossing k ω
      localCrossingWidth K < σ ∧ σ ≤ (1/2:ℝ)^D*window K ∧
        orbitCircuitDistance H P σ = 9/80 ∧
        (∀ t ∈ Ico 0 σ, orbitCircuitDistance H P t < 9/80) ∧
        ∀ s : ℕ, let v := firstVisit H σ s (1/10)
          v ≤ 32^D*window K ∧ (s ≤ P/2 → localCrossingWidth K < v-σ) := by
  filter_upwards [gaussian_crossing_deadline,gaussian_first_crossing_local_width] with ω hc hw
  filter_upwards [hc,hw] with k hk hl
  intro K D H P σ
  have hP : P ≤ D/(32*(K+1)) :=
    Nat.div_le_div_left (by omega : 32*(K+1) ≤ 64*(K+1)) (by omega)
  have heq : crossing H P 0 = σ := iterated_crossing_zero_eq_prefixCrossing ω k
  have hh := hk P hP 0
  change IsLeast {v : ℝ | 0 ≤ v ∧ 9/80 ≤ orbitCircuitDistance H P v} (crossing H P 0) ∧
    crossing H P 0 - 0 ≤ (1/2:ℝ)^D*window K at hh
  rw [heq,sub_zero] at hh
  obtain ⟨b,hb,he,hpre,hw⟩ := hl
  have hb0 : 0 < b := (show 0 < localCrossingWidth K by unfold localCrossingWidth; positivity).trans hb
  have hσ : b = σ := by
    refine le_antisymm (le_of_not_gt fun h => ?_) (hh.1.2 ⟨hb0.le,he.ge⟩)
    exact hh.1.1.2.not_gt (hpre σ ⟨hh.1.1.1,h⟩)
  rw [← hσ] at hh ⊢
  refine ⟨hb,hh.2,he,hpre,fun s => ⟨(scalar_deadline H s hb0.le).trans
    (absorb_period (by dsimp only [K]; omega) hh.2),?_⟩⟩
  intro hs
  obtain ⟨v,hv,hfirst⟩ := hw s hs
  have hv' : firstVisit H b s (1/10) = v :=
    (firstVisit_isLeast H b s (by norm_num : (0:ℝ)<1/10)).unique hfirst
  change localCrossingWidth K < firstVisit H b s (1/10) - b
  rw [hv']
  linarith only [hv]

#print axioms gaussian_original_deadline
end
end GaloisForLFunctions.HTGeometry.SpectralJets.PrunedSpectrum
