import GaloisForLFunctions.HTGeometry.Quantum.GaussianPath.UntouchedSites.ErrorLaw.SignSymmetry

/-! # The disorder-averaged evolution is a Pauli channel

Write the evolution of the Gaussian chain in Pauli words,
U_t = ∑ c_W W. Since the coefficients on distinct words are uncorrelated
over the disorder, the mean of U_t X U_t^* keeps only the diagonal pairs:

  E[U_t X U_t^*] = ∑_W π_t(W) W X W,   π_t(W) = E|c_W|².

The weights π_t form a probability distribution on Pauli words, the error
law of the averaged dynamics at time t. -/

open Matrix Finset MeasureTheory ProbabilityTheory
open scoped Matrix.Norms.L2Operator ComplexConjugate
namespace GaloisForLFunctions.HTGeometry.UntouchedSites.ErrorLaw
noncomputable section

section Words
variable {S : Type*} [Fintype S] [DecidableEq S]

/-- The Pauli coefficient is the normalized trace against the word. -/
theorem pauliCoeff_eq_trace (A : SpinMatrix S) (W : S → Option (Fin 3)) :
    pauliCoeff A W=((2:ℂ)^Fintype.card S)⁻¹*trace (finitePauliMatrix W*A) := by
  have h := trace_star_pauli_mul A W
  rw [show star (finitePauliMatrix W)=finitePauliMatrix W from finitePauliMatrix_isHermitian W] at h
  rw [h,inv_mul_cancel_left₀ (pow_ne_zero _ two_ne_zero)]

theorem norm_pauliCoeff_le_one {U : SpinMatrix S} (hU : U ∈ unitary (SpinMatrix S))
    (W : S → Option (Fin 3)) : ‖pauliCoeff U W‖ ≤ 1 := by
  have h1 : ‖pauliCoeff U W‖^2 ≤ 1 := by
    rw [←sum_normSq_pauliCoeff_unitary hU]
    exact Finset.single_le_sum (f:=fun W => ‖pauliCoeff U W‖^2) (fun _ _ => by positivity)
      (Finset.mem_univ W)
  exact (sq_le_one_iff₀ (norm_nonneg _)).mp h1

/-- Conjugation by a Pauli combination, expanded over pairs of words. -/
theorem pauliCombination_conj (a : (S → Option (Fin 3)) → ℂ) (X : SpinMatrix S) :
    (∑ W, a W • finitePauliMatrix W)*X*star (∑ W, a W • finitePauliMatrix W) =
      ∑ W, ∑ W', (a W*conj (a W')) • (finitePauliMatrix W*X*finitePauliMatrix W') := by
  rw [star_sum,Finset.sum_mul,Finset.sum_mul]
  refine sum_congr rfl fun W _ => ?_
  rw [Finset.mul_sum]
  refine sum_congr rfl fun W' _ => ?_
  rw [star_smul,
    show star (finitePauliMatrix W')=finitePauliMatrix W' from finitePauliMatrix_isHermitian W',
    Matrix.smul_mul,Matrix.smul_mul,Matrix.mul_smul,smul_smul]
  rfl
end Words

variable {n : ℕ}

theorem continuous_chainEvolution (t : ℝ) :
    Continuous fun x : PathLabel n → ℝ => chainEvolution x t := by
  letI : NormedAlgebra ℚ (SpinMatrix (Fin (n+2))) := NormedAlgebra.restrictScalars ℚ ℂ _
  have hH : Continuous fun x : PathLabel n → ℝ => pathHamiltonian (WithLp.toLp 2 x) := by
    simp only [pathHamiltonian_eq_sum]
    refine continuous_finsetSum _ fun l _ => ?_
    exact (Complex.continuous_ofReal.comp (continuous_apply l)).smul continuous_const
  unfold chainEvolution unitaryEvolution
  have h1 : Continuous fun x : PathLabel n → ℝ =>
      t • ((-Complex.I) • pathHamiltonian (WithLp.toLp 2 x)) :=
    (hH.const_smul (-Complex.I)).const_smul t
  exact NormedSpace.exp_continuous.comp h1

theorem continuous_pauliCoeff_chain (t : ℝ) (W : Fin (n+2) → Option (Fin 3)) :
    Continuous fun x : PathLabel n → ℝ => pauliCoeff (chainEvolution x t) W := by
  simp only [pauliCoeff_eq_trace]
  exact continuous_const.mul
    (continuous_const.matrix_mul (continuous_chainEvolution t)).matrix_trace

theorem integrable_coeff_mul (t : ℝ) (W W' : Fin (n+2) → Option (Fin 3)) :
    Integrable (fun x => pauliCoeff (chainEvolution x t) W*
      conj (pauliCoeff (chainEvolution x t) W')) (couplingLaw n) := by
  refine Integrable.of_bound ((continuous_pauliCoeff_chain t W).mul
    (Complex.continuous_conj.comp (continuous_pauliCoeff_chain t W'))).aestronglyMeasurable 1
    (ae_of_all _ fun x => ?_)
  rw [norm_mul,RCLike.norm_conj]
  exact mul_le_one₀ (norm_pauliCoeff_le_one (chainEvolution_mem_unitary x t) W) (norm_nonneg _)
    (norm_pauliCoeff_le_one (chainEvolution_mem_unitary x t) W')

theorem integrable_normSq_coeff (t : ℝ) (W : Fin (n+2) → Option (Fin 3)) :
    Integrable (fun x => ‖pauliCoeff (chainEvolution x t) W‖^2) (couplingLaw n) := by
  refine Integrable.of_bound ((continuous_pauliCoeff_chain t W).norm.pow 2).aestronglyMeasurable 1
    (ae_of_all _ fun x => ?_)
  rw [Real.norm_eq_abs,abs_of_nonneg (by positivity)]
  exact pow_le_one₀ (norm_nonneg _) (norm_pauliCoeff_le_one (chainEvolution_mem_unitary x t) W)

/-- Error law of the averaged dynamics: the disorder mean of the squared
Pauli coefficient of the evolution on a word. -/
def errorLaw (n : ℕ) (t : ℝ) (W : Fin (n+2) → Option (Fin 3)) : ℝ :=
  ∫ x, ‖pauliCoeff (chainEvolution x t) W‖^2 ∂couplingLaw n

theorem errorLaw_nonneg (t : ℝ) (W : Fin (n+2) → Option (Fin 3)) : 0 ≤ errorLaw n t W :=
  integral_nonneg fun _ => by positivity

/-- The error law is a probability distribution on Pauli words. -/
theorem sum_errorLaw (t : ℝ) : ∑ W, errorLaw n t W=1 := by
  unfold errorLaw
  rw [←integral_finsetSum _ fun W _ => integrable_normSq_coeff t W]
  simp only [sum_normSq_pauliCoeff_unitary (chainEvolution_mem_unitary _ t),integral_const,
    probReal_univ,smul_eq_mul,mul_one]

/-- Second moments of the Pauli coefficients: diagonal, with the error law. -/
theorem integral_coeff_mul_conj (t : ℝ) (W W' : Fin (n+2) → Option (Fin 3)) :
    ∫ x, pauliCoeff (chainEvolution x t) W*conj (pauliCoeff (chainEvolution x t) W')
      ∂couplingLaw n=if W=W' then (errorLaw n t W:ℂ) else 0 := by
  split_ifs with h
  · subst h
    unfold errorLaw
    rw [←integral_complex_ofReal]
    refine integral_congr_ae (ae_of_all _ fun x => ?_)
    change pauliCoeff (chainEvolution x t) W*conj (pauliCoeff (chainEvolution x t) W) =
      ((‖pauliCoeff (chainEvolution x t) W‖^2:ℝ):ℂ)
    rw [Complex.mul_conj,Complex.normSq_eq_norm_sq]
  · exact integral_pauliCoeff_mul_conj t h

/-- The mean of the conjugation by the evolution is a mixture of Pauli
conjugations with the error law, entry by entry. -/
theorem integral_conj_entry (t : ℝ) (X : SpinMatrix (Fin (n+2))) (i j : Fin (n+2) → Bool) :
    ∫ x, (chainEvolution x t*X*star (chainEvolution x t)) i j ∂couplingLaw n =
      ∑ W, (errorLaw n t W:ℂ)*(finitePauliMatrix W*X*finitePauliMatrix W) i j := by
  have hpt (x : PathLabel n → ℝ) : (chainEvolution x t*X*star (chainEvolution x t)) i j =
      ∑ W, ∑ W', pauliCoeff (chainEvolution x t) W*conj (pauliCoeff (chainEvolution x t) W')*
        (finitePauliMatrix W*X*finitePauliMatrix W') i j := by
    have h := pauliCombination_conj (pauliCoeff (chainEvolution x t)) X
    rw [sum_pauliCoeff_smul] at h
    rw [h]
    simp only [Matrix.sum_apply,Matrix.smul_apply,smul_eq_mul]
  have hint (W W' : Fin (n+2) → Option (Fin 3)) :
      Integrable (fun x => pauliCoeff (chainEvolution x t) W*
        conj (pauliCoeff (chainEvolution x t) W')*
        (finitePauliMatrix W*X*finitePauliMatrix W') i j) (couplingLaw n) :=
    (integrable_coeff_mul t W W').mul_const _
  calc
    _ = ∫ x, ∑ W, ∑ W', pauliCoeff (chainEvolution x t) W*
          conj (pauliCoeff (chainEvolution x t) W')*
          (finitePauliMatrix W*X*finitePauliMatrix W') i j ∂couplingLaw n :=
      integral_congr_ae (ae_of_all _ hpt)
    _ = ∑ W, ∑ W', (∫ x, pauliCoeff (chainEvolution x t) W*
          conj (pauliCoeff (chainEvolution x t) W') ∂couplingLaw n)*
          (finitePauliMatrix W*X*finitePauliMatrix W') i j := by
      rw [integral_finsetSum _ fun W _ => integrable_finsetSum _ fun W' _ => hint W W']
      refine sum_congr rfl fun W _ => ?_
      rw [integral_finsetSum _ fun W' _ => hint W W']
      exact sum_congr rfl fun W' _ => integral_mul_const _ _
    _ = _ := by
      refine sum_congr rfl fun W _ => ?_
      rw [Finset.sum_eq_single W]
      · rw [integral_coeff_mul_conj,if_pos rfl]
      · intro W' _ hne
        rw [integral_coeff_mul_conj,if_neg (Ne.symm hne),zero_mul]
      · intro h
        exact absurd (Finset.mem_univ W) h

#print axioms integral_conj_entry
#print axioms sum_errorLaw
end
end GaloisForLFunctions.HTGeometry.UntouchedSites.ErrorLaw
