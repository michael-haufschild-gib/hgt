import GaloisForLFunctions.HTGeometry.Quantum.GaussianPath.ReturnExcursions.ExteriorCharacters.DenseResonances.PositiveMass.LocalResponses.Class
import GaloisForLFunctions.HTGeometry.Quantum.GaussianPath.ReturnExcursions.ExteriorCharacters.DenseResonances.PositiveMass.LocalResponses.Cell
import GaloisForLFunctions.HTGeometry.Quantum.GaussianPath.ReturnExcursions.ExteriorCharacters.DenseResonances.PositiveMass.Laboratory
import GaloisForLFunctions.HTGeometry.Quantum.GaussianPath.ReturnExcursions.ExteriorCharacters.Supports.PrincipalWeights.Physical
import GaloisForLFunctions.HTGeometry.Quantum.GaussianPath.ReturnExcursions.ExteriorCharacters.MatchedCharges.LocalResponses.Resolution.GridPrice
import GaloisForLFunctions.HTGeometry.Quantum.GaussianPath.ReturnExcursions.ExteriorCharacters.MatchedCharges.LocalResponses.Resolution
import GaloisForLFunctions.HTGeometry.Quantum.GaussianPath.ReturnExcursions.ExteriorCharacters.MatchedCharges.LocalResponses.Observables
import GaloisForLFunctions.HTGeometry.Quantum.GaussianPath.NoncontextualDynamics
import GaloisForLFunctions.HTGeometry.AveragedCentralizerProjectionFloor

/-! # Inverse-window resonances inside one physical Pauli response class -/

open Filter MeasureTheory Finset Matrix
open scoped Matrix.Norms.L2Operator
namespace GaloisForLFunctions.HTGeometry.ReturnExcursions.ExteriorCharacters.DenseResonances.PositiveMass.LocalResponses
open ElapsedWindow AngularWindings.PhysicalTubes PhaseBoundary.FiniteCertificates.BudgetComparisons
open MatchedCharges.LocalResponses FirstGate.ResponseWeights
noncomputable section

/-- At the full first-wait horizon, one family fixed by the Hamiltonian
has unbounded normalized positive mass at all origins for every visited
circuit. Every pair in it agrees on all local Pauli responses. -/
theorem gaussian_one_response_class :
    ∀ᵐ ω ∂pathPauliDisorderLaw, ∀ M : ℝ, 0≤M → ∀ᶠ k : ℕ in atTop,
      let K := k+3
      let D := 2^K
      let h := pathPauliDisorderShell ω (k+1)
      let H := generator h
      let w := (11/10:ℝ)^D+clearanceTime H
      let b := (2:ℕ)^(bits K)
      let U := responseFamily (localMean h) (local_bound h) (D/2) b
      let E := H.2.isHermitian.eigenvalues
      let B : ℝ := D.choose (D/2)
      (∀ S∈U, ∀ T∈U, ∀ l, |(b:ℝ)*((∑ i ∈ S, localMean h l i)-(∑ i ∈ T, localMean h l i))|≤1) ∧
      ∀ (a : ℝ) (C : TwoQubitCircuit K) (v : ℝ), v∈laboratoryDates H C.eval (1/10) →
        M*B^2*(9/10)^D < positiveWindow U (midpointMinor H C.eval (a+w/2))
          (fun S => ∑ i ∈ S, E i) (D/4) w := by
  obtain ⟨C,hC,hω⟩ := gaussian_ae_pathHamiltonian_linear_norm_bound
  obtain ⟨J,hJ⟩ := eventually_atTop.mp fine_grid_price
  filter_upwards [hω] with ω hw
  intro M hM
  obtain ⟨N,hN⟩ := eventually_atTop.mp (cell_band C M hM)
  obtain ⟨L,hL⟩ := eventually_atTop.mp hw
  filter_upwards [eventually_ge_atTop J,eventually_ge_atTop N,eventually_ge_atTop L] with k hk hN' hL'
  intro K D h H w b U E B
  let n := 2^(k+1)
  have hkn : k+1≤n := Nat.lt_two_pow_self.le
  have hd : D=4*n := by dsimp only [D,K,n]; rw [show k+3=(k+1)+2 by omega,pow_add]; ring
  have hq : D/2=2*n := by omega
  have hr : D/4=n := by omega
  have hdim : Fintype.card (Fin K → Bool)=4*n := by
    simpa only [Fintype.card_fun,Fintype.card_bool,Fintype.card_fin] using hd
  obtain ⟨hU,hnum,hmatch⟩ := (large_charge_class (localMean h) (local_bound h) (D/2) b).choose_spec
  refine ⟨hmatch,?_⟩
  intro a W v hv
  have hH := hL (k+1) (by omega)
  change ‖H.val‖≤C*(K:ℝ) at hH
  have hK : (K:ℝ)≤4*(n:ℝ) := by exact_mod_cast (show K≤4*n by dsimp only [K]; omega)
  have hδ : clearanceTime H≤1 := by
    unfold clearanceTime
    apply (div_le_one (by positivity)).mpr
    linarith only [norm_nonneg H.val]
  have hw₁ : w≤2*(11/10:ℝ)^(4*n) := by
    have hone : 1≤(11/10:ℝ)^D := one_le_pow₀ (by norm_num)
    dsimp only [w]; rw [←hd]; linarith only [hδ,hone]
  have hl : Fintype.card (PathLabel (k+1))≤12*K := by
    simp only [PathLabel,Fintype.card_sum,Fintype.card_prod,Fintype.card_fin,K]
    omega
  have hprice := hJ K (by dsimp only [K]; omega) _ hl (D/2) (Nat.div_le_self ..)
  change (((2*b*(D/2)+1)^_:ℕ):ℝ)≤(451/450:ℝ)^D at hprice
  change ((univ : Finset (Fin K → Bool)).powersetCard (D/2)).card≤U.card*_ at hnum
  rw [card_powersetCard,card_univ,hdim,hq] at hnum
  rw [hq,hd] at hprice
  have hsize : ((4*n).choose (2*n):ℝ)≤(U.card:ℝ)*(451/450)^(4*n) := by
    calc
      _ ≤ ((U.card*((2*b*(2*n)+1)^Fintype.card (PathLabel (k+1))):ℕ):ℝ) := by exact_mod_cast hnum
      _ ≤ _ := by
        rw [Nat.cast_mul]
        exact mul_le_mul_of_nonneg_left hprice (Nat.cast_nonneg _)
  change U⊆(univ : Finset (Fin K → Bool)).powersetCard (D/2) at hU
  rw [hq] at hU
  have hh := hN n (by omega) (I:=Fin K → Bool) hdim E ‖H.val‖ w (norm_nonneg _)
    (hH.trans (mul_le_mul_of_nonneg_left hK hC.le)) (abs_eigenvalue_le_l2_opNorm H.2.isHermitian)
    (show 0≤w by dsimp [w,clearanceTime]; positivity) hw₁ U hU hsize
    (midpointMinor H W.eval (a+w/2)) (by
      intro S hS
      rw [midpoint_norm]
      have hcard := (mem_powersetCard.mp (hU hS)).2
      have hp := laboratory_principal_weight H W.eval hv (by norm_num) S
      rw [show (1:ℝ)-(1/10)^2/2=199/200 by norm_num,hcard] at hp
      let V := H.2.isHermitian.eigenvectorUnitary
      exact ⟨hp,principal_weight_le (V⁻¹*W.eval*V)⁻¹ S⟩)
  dsimp only [B]
  rw [hq,hr,hd]
  exact hh

#print axioms gaussian_one_response_class
end
end GaloisForLFunctions.HTGeometry.ReturnExcursions.ExteriorCharacters.DenseResonances.PositiveMass.LocalResponses
