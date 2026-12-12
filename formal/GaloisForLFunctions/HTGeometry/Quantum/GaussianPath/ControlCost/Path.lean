import GaloisForLFunctions.HTGeometry.Quantum.CircuitSynthesis.PauliAction.Simulation
import GaloisForLFunctions.HTGeometry.Quantum.GaussianPathMicroscopicCircuitOrder
import GaloisForLFunctions.HTGeometry.PathChainLabelIdentification

/-! # Action of the physical evolution

The normalized price of each nearest-neighbour Pauli coefficient
is one. The original constant control thus has action at most
a fixed multiple of K times the duration. -/

open Filter Finset MeasureTheory
open scoped Matrix.Norms.L2Operator
namespace GaloisForLFunctions.HTGeometry.PauliAction
noncomputable section

private theorem path_weight {n : ℕ} (l : PathLabel n) : pauliWeight (pathWord l) ≤ 2 := by
  unfold pauliWeight
  rcases l with ⟨s,q⟩|⟨e,a,b⟩
  · apply le_trans (b := ({s} : Finset (Fin (n+2))).card) _ (by simp)
    apply card_le_card
    intro i hi
    rw [mem_singleton]
    by_contra h
    exact (mem_filter.mp hi).2 (by rw [pathWord,onsiteWord,if_neg h])
  · apply le_trans (b := ({e.castSucc,e.succ} : Finset (Fin (n+2))).card) _
      ((card_insert_le _ _).trans (by simp))
    apply card_le_card
    intro i hi
    rw [mem_insert,mem_singleton]
    by_contra! h
    exact (mem_filter.mp hi).2 (by rw [pathWord,couplingWord,if_neg h.1,if_neg h.2])

theorem path_mass {n : ℕ} {r : ℝ} (hr : 1 ≤ r) (u : PathShell n) :
    mass r (pathHamiltonian u) ≤ (∑ l : PathLabel n, |u l|)*r^2 := by
  rw [pathHamiltonian_eq_sum,Finset.sum_mul]
  apply (mass_sum hr ..).trans
  refine sum_le_sum fun l _ => ?_
  rw [mass_smul,mass_word,Complex.norm_real,Real.norm_eq_abs]
  exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hr (path_weight l)) (abs_nonneg _)

theorem gaussian_drive :
    ∃ B : ℝ, 0 < B ∧ ∀ᵐ ω ∂pathPauliDisorderLaw, ∀ᶠ k : ℕ in atTop,
      let K := k+3
      let H := pathHamiltonian (pathPauliDisorderShell ω (k+1))
      ∀ t : ℝ, Affordable (unitaryEvolution H t) (B*(K:ℝ)*|t|) 0 := by
  obtain ⟨_,b,_,hb,h⟩ := gaussian_path_eventual_coefficient_mass
  refine ⟨12+b,by positivity,?_⟩
  filter_upwards [h] with ω hw
  filter_upwards [(tendsto_add_atTop_nat 1).eventually hw] with k hk
  intro K H t η hη
  let u := pathPauliDisorderShell ω (k+1)
  let G : selfAdjoint (Reg K) := ⟨H,isSelfAdjoint_pathHamiltonian u⟩
  refine ⟨_,_,1,Drive.pulse (r:=penalty K) G t,?_,norm_one,?_⟩
  · have hh := (path_mass (penalty_ge K) u).trans
      (mul_le_mul_of_nonneg_right (path_pauli_coefficient_mass_le u b hk.2) (sq_nonneg _))
    apply (mul_le_mul_of_nonneg_left hh (abs_nonneg t)).trans_eq
    change |t| * ((12+b)*(K:ℝ)*penalty K^2) = _
    ring
  · change ‖unitaryEvolution H t - (1:ℂ) • unitaryEvolution H t‖ ≤ _
    rw [one_smul,sub_self,norm_zero,zero_add]
    exact hη.le

#print axioms gaussian_drive

end
end GaloisForLFunctions.HTGeometry.PauliAction
