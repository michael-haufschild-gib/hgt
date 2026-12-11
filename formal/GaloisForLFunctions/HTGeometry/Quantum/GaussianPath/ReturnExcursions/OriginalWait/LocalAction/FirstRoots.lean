import GaloisForLFunctions.HTGeometry.Quantum.GaussianPath.ReturnExcursions.OriginalWait.LocalAction.CircuitRoots
import GaloisForLFunctions.HTGeometry.Quantum.GaussianPath.ReturnExcursions.OriginalWait.LocalAction.OriginalSign
import GaloisForLFunctions.HTGeometry.Quantum.GaussianPath.RampCeiling.BlockCircuits

/-! # Root costs at the first affordable visit of every budget -/
open Matrix Set Filter MeasureTheory
open scoped Classical Matrix.Norms.L2Operator
namespace GaloisForLFunctions.HTGeometry.ReturnExcursions.OriginalWait.LocalAction
open PrecisionReturns
open private constant_sign from GaloisForLFunctions.HTGeometry.Quantum.GaussianPath.ReturnExcursions.OriginalWait.ScalarMidpoint
noncomputable section

private theorem signed_root {K d} (H : selfAdjoint (Reg K)) (e : (Fin K→Bool)≃Fin (d+1))
    (t : ℝ) (x : Fin d→Bool) :
    let V := H.2.isHermitian.eigenvectorUnitary
    (unitaryEvolution H.val (t/2)*anchoredSpectralBooleanReflection e V x)^2=unitaryEvolution H.val t := by
  intro V
  let g := Unitary.conjStarAlgAut ℂ (Reg K) V
  let D := diagonal (fun i => anchorPhase H.2.isHermitian.eigenvalues i (t/2))
  let S := diagonal (anchoredBooleanPacket x ∘ e)
  have hD : g D=unitaryEvolution H.val (t/2) := (unitaryEvolution_spectral H.2.isHermitian _).symm
  have hS : g S=anchoredSpectralBooleanReflection e V x := rfl
  have hs : S^2=1 := by
    rw [sq,show S*S=diagonal fun i => (anchoredBooleanPacket x (e i))^2 by
      rw [show S=diagonal (anchoredBooleanPacket x ∘ e) from rfl,Matrix.diagonal_mul_diagonal]; simp only [Function.comp_apply,pow_two]]
    rw [←Matrix.diagonal_one]
    apply congrArg diagonal
    funext i
    apply Fin.cases (motive:=fun j => (anchoredBooleanPacket x j)^2=(1:ℂ)) (by norm_num [anchoredBooleanPacket])
      (fun j => by cases h : x j <;> norm_num [anchoredBooleanPacket,h]) (e i)
  have hcomm : Commute D S := by
    change Matrix.diagonal _*Matrix.diagonal _=Matrix.diagonal _*Matrix.diagonal _
    rw [Matrix.diagonal_mul_diagonal,Matrix.diagonal_mul_diagonal]
    congr 1
    funext i
    exact mul_comm ..
  rw [←hD,←hS,←map_mul,←map_pow,hcomm.mul_pow,hs,mul_one,map_pow,hD]
  simpa only [Nat.cast_ofNat,show 2*(t/2)=t by ring] using (RampCeiling.unitaryEvolution_nat_mul H.val 2 (t/2)).symm

/-- At an actual first affordable visit from the first robust crossing,
at most one part in 2^(7⌊D/64⌋) of its anchored spectral square roots
can be reached from the half-crossing by the permitted circuit and action. -/
theorem gaussian_first_visit_root_costs :
    ∀ᵐ ω ∂pathPauliDisorderLaw, ∀ᶠ k : ℕ in atTop,
      let K := k+3
      let u := pathPauliDisorderShell ω (k+1)
      let H : selfAdjoint (Reg K) := ⟨pathHamiltonian u,isSelfAdjoint_pathHamiltonian u⟩
      let V := H.2.isHermitian.eigenvectorUnitary
      let P := nearHilbertContinuousCircuitBudget K
      let Q := 2^K/64
      ∃ σ>0, orbitCircuitDistance H P σ=9/80 ∧ (∀ t∈Ico 0 σ, orbitCircuitDistance H P t<9/80) ∧
        ∀ (d : ℕ) (e : (Fin K→Bool)≃Fin (d+1)) (s : ℕ),
          let v := firstVisit H σ s (1/10)
          let W : unitary (Reg K) := ⟨unitaryEvolution H.val (σ/2),unitaryEvolution_mem_unitary H.2 _⟩
          let Y : unitary (Reg K) := ⟨unitaryEvolution H.val (v/2),unitaryEvolution_mem_unitary H.2 _⟩
          let S := accessibleRoots e V Y W ((2:ℝ)^P) P
          (∀ x, (Y.val*anchoredSpectralBooleanReflection e V x)^2=unitaryEvolution H.val v) ∧
            2^(7*Q)*S.card ≤ 2^d ∧ ((fun _ => false)∉S → (2:ℝ)^P<(v-σ)/2*‖u‖) := by
  filter_upwards [gaussian_original_scalar_midpoint_sign] with ω hcross
  filter_upwards [hcross,eventually_ge_atTop 64] with k hk hlarge
  intro K u H V P Q
  obtain ⟨σ,hσ,hlevel,hpre,_⟩ := hk
  refine ⟨σ,hσ,hlevel,hpre,?_⟩
  intro d e s v W Y S
  refine ⟨signed_root H e v,circuit_root_fraction e V Y W (by omega),?_⟩
  intro hn
  apply lt_of_not_ge
  intro hcost
  let t := (v-σ)/2
  have ht : 0≤t := div_nonneg (sub_nonneg.mpr (firstVisit_isLeast H σ s (by norm_num : (0:ℝ)<1/10)).1.1) two_pos.le
  have htime : W.val*unitaryEvolution (pathHamiltonian (t • u)) 1=Y.val := by
    exact half_date_step u σ v
  apply hn
  refine Finset.mem_filter.mpr ⟨Finset.mem_univ _,t • u,?_,TwoQubitCircuit.one K,Nat.zero_le _,1,by simp,?_⟩
  · simpa only [norm_smul,Real.norm_eq_abs,abs_of_nonneg ht] using hcost
  · rw [constant_sign,Matrix.mul_one,TwoQubitCircuit.one_eval,one_smul]
    change ‖Y.val-W.val*(unitaryEvolution (pathHamiltonian (t • u)) 1*1)‖ ≤ 1/10
    rw [mul_one,htime,sub_self,norm_zero]; norm_num

#print axioms gaussian_first_visit_root_costs
end
end GaloisForLFunctions.HTGeometry.ReturnExcursions.OriginalWait.LocalAction
