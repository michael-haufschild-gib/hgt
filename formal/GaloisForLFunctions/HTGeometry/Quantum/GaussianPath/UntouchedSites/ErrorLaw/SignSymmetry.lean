import GaloisForLFunctions.HTGeometry.Quantum.GaussianPath.UntouchedSites.ErrorLaw.SizeCertificate
import GaloisForLFunctions.HTGeometry.SpectralObservedOrbitDimension
import GaloisForLFunctions.HTGeometry.FinitePauliCharacterProjector
import Mathlib.Probability.Distributions.Gaussian.Real

/-! # Pauli conjugations act on the chain by coupling signs

Conjugating the chain Hamiltonian H(x) = ∑ x_l P_l by a Pauli word Q
multiplies each coupling by the sign with which Q commutes or anticommutes
with P_l, so Q e^{-itH(x)} Q = e^{-itH(x^Q)}. The Pauli coefficient of the
evolution on a word W picks up the sign of W under Q. Independent centred
Gaussian couplings are invariant under these sign changes, and two distinct
words are separated by some Q. Hence the coefficients of the evolution on
distinct words are uncorrelated over the disorder, at every time. -/

open Matrix Finset MeasureTheory ProbabilityTheory
open scoped Matrix.Norms.L2Operator
namespace GaloisForLFunctions.HTGeometry.UntouchedSites.ErrorLaw
noncomputable section

section Words
variable {S : Type*} [Fintype S] [DecidableEq S]

omit [DecidableEq S] in
theorem conjugationSign_eq (Q W : S → Option (Fin 3)) :
    finitePauliConjugationSign Q W=1 ∨ finitePauliConjugationSign Q W= -1 :=
  mul_self_eq_one_iff.mp (finitePauliConjugationSign_sq Q W)

/-- Conjugation by a Pauli word multiplies each Pauli coefficient by a sign. -/
theorem pauliCoeff_conj (Q W : S → Option (Fin 3)) (A : SpinMatrix S) :
    pauliCoeff (finitePauliMatrix Q*A*finitePauliMatrix Q) W =
      finitePauliConjugationSign Q W*pauliCoeff A W := by
  have hW : star (finitePauliMatrix W)=finitePauliMatrix W := finitePauliMatrix_isHermitian W
  have h1 := trace_star_pauli_mul (finitePauliMatrix Q*A*finitePauliMatrix Q) W
  have h2 := trace_star_pauli_mul A W
  rw [hW] at h1 h2
  have htr : trace (finitePauliMatrix W*(finitePauliMatrix Q*A*finitePauliMatrix Q)) =
      finitePauliConjugationSign Q W*trace (finitePauliMatrix W*A) := by
    calc
      _ = trace (finitePauliMatrix W*finitePauliMatrix Q*A*finitePauliMatrix Q) := by
        simp only [Matrix.mul_assoc]
      _ = trace (finitePauliMatrix Q*finitePauliMatrix W*finitePauliMatrix Q*A) := by
        rw [trace_mul_comm]
        simp only [Matrix.mul_assoc]
      _ = _ := by rw [finitePauliMatrix_conj,Matrix.smul_mul,trace_smul,smul_eq_mul]
  rw [htr,h2] at h1
  have h0 : (2:ℂ)^Fintype.card S ≠ 0 := pow_ne_zero _ two_ne_zero
  exact mul_left_cancel₀ h0 (by rw [←h1]; ring)

/-- Two distinct words have opposite signs under some Pauli word. -/
theorem exists_separating_word {W W' : S → Option (Fin 3)} (h : W ≠ W') :
    ∃ Q : S → Option (Fin 3),
      finitePauliConjugationSign Q W*finitePauliConjugationSign Q W'= -1 := by
  by_contra hno
  have hno : ∀ Q : S → Option (Fin 3),
      finitePauliConjugationSign Q W*finitePauliConjugationSign Q W' ≠ -1 := fun Q hQ => hno ⟨Q,hQ⟩
  have hone (Q : S → Option (Fin 3)) :
      finitePauliConjugationSign Q W*finitePauliConjugationSign Q W'=1 := by
    rcases conjugationSign_eq Q W with h1|h1 <;> rcases conjugationSign_eq Q W' with h2|h2
    · rw [h1,h2,mul_one]
    · exact absurd (by rw [h1,h2,one_mul]) (hno Q)
    · exact absurd (by rw [h1,h2,mul_one]) (hno Q)
    · rw [h1,h2,neg_mul_neg,mul_one]
  have hsum := finitePauliConjugationSign_orthogonality W W'
  rw [if_neg h,Finset.sum_congr rfl fun Q _ => hone Q,Finset.sum_const,nsmul_eq_mul,mul_one,
    Finset.card_univ] at hsum
  exact Fintype.card_ne_zero (Nat.cast_eq_zero.mp hsum)
end Words

variable {n : ℕ}

/-- Sign of a chain term under conjugation by the Pauli word Q. -/
def flipSign (Q : Fin (n+2) → Option (Fin 3)) (l : PathLabel n) : ℝ :=
  if finitePauliConjugationSign Q (pathWord l)=1 then 1 else -1

theorem cast_flipSign (Q : Fin (n+2) → Option (Fin 3)) (l : PathLabel n) :
    ((flipSign Q l:ℝ):ℂ)=finitePauliConjugationSign Q (pathWord l) := by
  unfold flipSign
  rcases conjugationSign_eq Q (pathWord l) with h|h
  · rw [if_pos h,h,Complex.ofReal_one]
  · rw [if_neg (by rw [h]; norm_num),h,Complex.ofReal_neg,Complex.ofReal_one]

theorem flipSign_mul_self (Q : Fin (n+2) → Option (Fin 3)) (l : PathLabel n) :
    flipSign Q l*flipSign Q l=1 := by
  unfold flipSign
  split_ifs <;> norm_num

/-- Couplings of the chain conjugated by Q. -/
def flipCoupling (Q : Fin (n+2) → Option (Fin 3)) (x : PathLabel n → ℝ) : PathLabel n → ℝ :=
  fun l => flipSign Q l*x l

/-- Evolution of the chain with couplings x. -/
def chainEvolution (x : PathLabel n → ℝ) (t : ℝ) : SpinMatrix (Fin (n+2)) :=
  unitaryEvolution (pathHamiltonian (WithLp.toLp 2 x)) t

theorem chainEvolution_mem_unitary (x : PathLabel n → ℝ) (t : ℝ) :
    chainEvolution x t ∈ unitary (SpinMatrix (Fin (n+2))) :=
  unitaryEvolution_mem_unitary (isSelfAdjoint_pathHamiltonian _) t

theorem conj_pathHamiltonian (Q : Fin (n+2) → Option (Fin 3)) (x : PathLabel n → ℝ) :
    finitePauliMatrix Q*pathHamiltonian (WithLp.toLp 2 x)*finitePauliMatrix Q =
      pathHamiltonian (WithLp.toLp 2 (flipCoupling Q x)) := by
  rw [pathHamiltonian_eq_sum,pathHamiltonian_eq_sum,Finset.mul_sum,Finset.sum_mul]
  refine sum_congr rfl fun l _ => ?_
  change finitePauliMatrix Q*(((x l:ℝ):ℂ) • finitePauliMatrix (pathWord l))*finitePauliMatrix Q =
    (((flipSign Q l*x l:ℝ)):ℂ) • finitePauliMatrix (pathWord l)
  rw [Matrix.mul_smul,Matrix.smul_mul,finitePauliMatrix_conj,smul_smul,Complex.ofReal_mul,
    cast_flipSign,mul_comm]

/-- Conjugating the evolution by a Pauli word changes the signs of the couplings. -/
theorem conj_chainEvolution (Q : Fin (n+2) → Option (Fin 3)) (x : PathLabel n → ℝ) (t : ℝ) :
    finitePauliMatrix Q*chainEvolution x t*finitePauliMatrix Q =
      chainEvolution (flipCoupling Q x) t := by
  have hsq : finitePauliMatrix Q*finitePauliMatrix Q=1 := finitePauliMatrix_mul_self Q
  have hinv : (finitePauliMatrix Q)⁻¹=finitePauliMatrix Q := Matrix.inv_eq_right_inv hsq
  have hunit : IsUnit (finitePauliMatrix Q) := ⟨⟨_,_,hsq,hsq⟩,rfl⟩
  have h := unitaryEvolution_conj (finitePauliMatrix Q) (pathHamiltonian (WithLp.toLp 2 x)) hunit t
  rw [hinv,conj_pathHamiltonian] at h
  exact h.symm

/-- The Pauli coefficients of the conjugated chain differ by the sign of the word. -/
theorem pauliCoeff_flipCoupling (Q W : Fin (n+2) → Option (Fin 3)) (x : PathLabel n → ℝ) (t : ℝ) :
    pauliCoeff (chainEvolution (flipCoupling Q x) t) W =
      finitePauliConjugationSign Q W*pauliCoeff (chainEvolution x t) W := by
  rw [←conj_chainEvolution,pauliCoeff_conj]

/-- Independent standard Gaussian couplings of the chain. -/
abbrev couplingLaw (n : ℕ) : Measure (PathLabel n → ℝ) := Measure.pi fun _ => gaussianReal 0 1

theorem flipCoupling_involutive (Q : Fin (n+2) → Option (Fin 3)) :
    Function.Involutive (flipCoupling (n:=n) Q) := by
  intro x
  funext l
  change flipSign Q l*(flipSign Q l*x l)=x l
  rw [←mul_assoc,flipSign_mul_self,one_mul]

/-- The Gaussian law is invariant under the sign changes of a Pauli conjugation. -/
theorem measurePreserving_flipCoupling (Q : Fin (n+2) → Option (Fin 3)) :
    MeasurePreserving (flipCoupling Q) (couplingLaw n) (couplingLaw n) := by
  refine measurePreserving_pi _ _ (f:=fun l y => flipSign Q l*y) fun l => ?_
  unfold flipSign
  split_ifs
  · simp only [one_mul]
    exact MeasurePreserving.id _
  · simp only [neg_one_mul]
    refine ⟨measurable_neg,?_⟩
    exact ProbabilityTheory.gaussianReal_map_neg.trans (by rw [neg_zero])

theorem measurable_flipCoupling (Q : Fin (n+2) → Option (Fin 3)) :
    Measurable (flipCoupling (n:=n) Q) := (measurePreserving_flipCoupling Q).measurable

/-- The Gaussian mean of any function is unchanged by a Pauli conjugation. -/
theorem integral_flipCoupling {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G]
    (Q : Fin (n+2) → Option (Fin 3)) (g : (PathLabel n → ℝ) → G) :
    ∫ x, g (flipCoupling Q x) ∂couplingLaw n=∫ x, g x ∂couplingLaw n :=
  (measurePreserving_flipCoupling Q).integral_comp
    (MeasurableEquiv.ofInvolutive _ (flipCoupling_involutive Q)
      (measurable_flipCoupling Q)).measurableEmbedding g

/-- Coefficients of the evolution on distinct Pauli words are uncorrelated
over the disorder. -/
theorem integral_pauliCoeff_mul_conj (t : ℝ) {W W' : Fin (n+2) → Option (Fin 3)} (h : W ≠ W') :
    ∫ x, pauliCoeff (chainEvolution x t) W*
      starRingEnd ℂ (pauliCoeff (chainEvolution x t) W') ∂couplingLaw n=0 := by
  obtain ⟨Q,hQ⟩ := exists_separating_word h
  have hflip := integral_flipCoupling Q fun x => pauliCoeff (chainEvolution x t) W*
    starRingEnd ℂ (pauliCoeff (chainEvolution x t) W')
  have hpt (x : PathLabel n → ℝ) : pauliCoeff (chainEvolution (flipCoupling Q x) t) W*
      starRingEnd ℂ (pauliCoeff (chainEvolution (flipCoupling Q x) t) W') =
      -(pauliCoeff (chainEvolution x t) W*starRingEnd ℂ (pauliCoeff (chainEvolution x t) W')) := by
    have hreal : starRingEnd ℂ (finitePauliConjugationSign Q W')=finitePauliConjugationSign Q W' := by
      rcases conjugationSign_eq Q W' with h2|h2 <;> rw [h2] <;> simp
    rw [pauliCoeff_flipCoupling,pauliCoeff_flipCoupling,map_mul,hreal]
    linear_combination (pauliCoeff (chainEvolution x t) W*
      starRingEnd ℂ (pauliCoeff (chainEvolution x t) W'))*hQ
  rw [funext hpt,integral_neg] at hflip
  have h2 : (2:ℂ)*∫ x, pauliCoeff (chainEvolution x t) W*
      starRingEnd ℂ (pauliCoeff (chainEvolution x t) W') ∂couplingLaw n=0 := by
    linear_combination -hflip
  exact (mul_eq_zero.mp h2).resolve_left two_ne_zero

#print axioms integral_pauliCoeff_mul_conj
end
end GaloisForLFunctions.HTGeometry.UntouchedSites.ErrorLaw
