import GaloisForLFunctions.HTGeometry.Quantum.GaussianPath.ReturnExcursions.ExteriorCharacters.ElapsedWindow.CrossingContrast.Laboratory
import GaloisForLFunctions.HTGeometry.Quantum.GaussianPath.ReturnExcursions.ExteriorCharacters.ElapsedWindow.CrossingContrast.Scale
import GaloisForLFunctions.HTGeometry.Quantum.GaussianPath.ReturnExcursions.CrossingWitnesses.FrozenChain
import GaloisForLFunctions.HTGeometry.Quantum.GaussianPath.NoncontextualDynamics

/-! # Destructive coherence forced by the first affordable return -/

open Set Filter Matrix MeasureTheory
open scoped Matrix.Norms.L2Operator
namespace GaloisForLFunctions.HTGeometry.ReturnExcursions.ExteriorCharacters.ElapsedWindow.CrossingContrast
open AngularWindings.PhysicalTubes PrecisionReturns PhaseBoundary.FiniteCertificates.BudgetComparisons CrossingWitnesses
noncomputable section
private abbrev Reg (K : ℕ) := Matrix (Fin K → Bool) (Fin K → Bool) ℂ

/-- An early first visit to any budget up to the crossing budget forces
net forward contrast from real and imaginary coherence at the crossing. Exactly resonant
differences have coefficient zero. The additional margin pays for all
pairs of subsets at Hamming distance at most D/4. -/
theorem gaussian_contrast_at_first_wait :
    ∀ᵐ ω ∂pathPauliDisorderLaw, ∀ᶠ k : ℕ in atTop,
      let K := k+3
      let D := 2^K
      let q := D/2
      let B : ℝ := D.choose q
      let T := (11/10:ℝ)^D
      let H := generator (pathPauliDisorderShell ω (k+1))
      let P := nearHilbertContinuousCircuitBudget K
      let σ := Iterated.crossing H P 0
      ∀ s : ℕ, s ≤ P → let v := firstVisit H σ s (1/10)
        T < v-σ ∨ ∃ C : TwoQubitCircuit K, C.gateCount ≤ s ∧ v ∈ laboratoryDates H C.eval (1/10) ∧
          ∃ L : Reg K →L[ℂ] ℂ, ‖L‖≤1 ∧ L (unitaryEvolution H.val σ)=0 ∧
            2*(B^2*(9/10)^D)+2*B*(2^(D/4)*(3/2)^D) ≤
              forwardContrast (coefficient H C.eval L σ (q:=q)) (frequency H.2.isHermitian.eigenvalues)
                (T+witnessTime H) := by
  obtain ⟨C,hC,hwidth⟩ := gaussian_ae_pathHamiltonian_linear_norm_bound
  obtain ⟨N,hN⟩ := eventually_atTop.mp (contrast_price C)
  filter_upwards [hwidth,gaussian_zero_at_crossing] with ω hω hread
  obtain ⟨M,hM⟩ := eventually_atTop.mp hω
  filter_upwards [eventually_ge_atTop M,eventually_ge_atTop N,hread] with k hk hk' hr
  intro K D q B T H P σ s hs v
  by_cases hlate : T<v-σ
  · exact Or.inl hlate
  obtain ⟨hv,z,hz,A,hA,hfit⟩ := (firstVisit_isLeast H σ s (by norm_num : (0:ℝ)<1/10)).1
  have hab : v∈laboratoryDates H A.eval (1/10) := ⟨z,hz,hfit⟩
  obtain ⟨L,hL,_,_,hzero,hlarge⟩ := hr A (hA.trans hs)
  have hfun (t : ℝ) : energyReading H.2.isHermitian.eigenvalues (weights H.2.isHermitian.eigenvectorUnitary L) t=
      L (unitaryEvolution H.val t) := weights_orbit H L t
  rw [hfun] at hzero
  have hh := hlarge v hab
  rw [hfun] at hh
  refine Or.inr ⟨A,hA,hab,L,hL,hzero,?_⟩
  have hcard : Fintype.card (Fin K → Bool)=D := by simp [D]
  have hw := laboratory_contrast H A.eval L (σ:=σ) (v:=v) (T:=T)
    ⟨hv,by linarith only [le_of_not_gt hlate]⟩ hab hL hzero hh q (hcard ▸ Nat.div_le_self ..)
  let n := 2^(k+1)
  have hkn : k+1≤n := Nat.lt_two_pow_self.le
  have hd : D=4*n := by dsimp only [D,K,n]; rw [show k+3=(k+1)+2 by omega,pow_add]; ring
  have hK : (K:ℝ)≤4*(n:ℝ) := by exact_mod_cast (show K≤4*n by dsimp only [K]; omega)
  have hbound := hM (k+1) (by omega)
  change ‖H.val‖≤C*(K:ℝ) at hbound
  have hp := hN n (by omega) (by dsimp only [n]; positivity) ‖H.val‖ (norm_nonneg _)
    (hbound.trans (mul_le_mul_of_nonneg_left hK hC.le))
  have hm : min q (D-q)=2*n := by dsimp only [q]; omega
  change witnessTime H/(T+witnessTime H)*
    ((((Fintype.card (Fin K → Bool)).choose q:ℝ)*
      (1-(9/80:ℝ)^2/2)^min q (Fintype.card (Fin K → Bool)-q))*(1/200))^2≤_ at hw
  rw [hcard,hm] at hw
  refine le_trans ?_ hw
  dsimp only [B,T,q,witnessTime]
  rw [show D/4=n by omega,show D/2=2*n by omega,hd]
  exact hp

#print axioms gaussian_contrast_at_first_wait
end
end GaloisForLFunctions.HTGeometry.ReturnExcursions.ExteriorCharacters.ElapsedWindow.CrossingContrast
