import GaloisForLFunctions.HTGeometry.Quantum.GaussianPath.UntouchedSites.ErrorLaw.Autocorrelation

/-! # Sparse random Pauli probes read the size generating function

Draw a Pauli word Q site by site: the identity with probability 1 - 3p and
each Pauli letter with probability p. A letter of a word W is flipped by two
of the three Pauli matrices of its site, so the mean commutation sign of Q
with W is (1 - 4p)^{|supp W|}. Hence the mean return overlap of U over such
probes is the generating function of its operator-size distribution,

  E_Q 2^{-N} Re tr(U^* Q U Q) = ∑_W (1 - 4p)^{|supp W|} |c_W|²,

and a unitary within ε of a circuit of s gates has sparse-probe return at
least (1 - 4p)^{2s} (1 - ε²). For the Gaussian chain this bounds the
probability of a cheap date by the annealed echo under sparse coupling
sign flips. -/

open Matrix Finset MeasureTheory ProbabilityTheory
open scoped Matrix.Norms.L2Operator
namespace GaloisForLFunctions.HTGeometry.UntouchedSites.ErrorLaw
open LocalReturns
noncomputable section

section Words
variable {S : Type*} [Fintype S] [DecidableEq S]

/-- Weight of a Pauli word drawn site by site: identity with weight 1 - 3p,
each Pauli letter with weight p. -/
def probeWeight (p : ℝ) (Q : S → Option (Fin 3)) : ℝ :=
  ∏ v, if Q v=none then 1-3*p else p

/-- One site: a letter is flipped by two of the three Pauli matrices. -/
theorem sum_letter_sign (p : ℝ) (w : Option (Fin 3)) :
    ∑ q : Option (Fin 3), ((if q=none then 1-3*p else p:ℝ):ℂ)*boolPauliConjugationSign q w =
      ((if w=none then 1 else 1-4*p:ℝ):ℂ) := by
  have hnone : ((if (none:Option (Fin 3))=none then 1-3*p else p:ℝ):ℂ)*
      boolPauliConjugationSign none w=((1-3*p:ℝ):ℂ) := by
    rw [if_pos rfl,show boolPauliConjugationSign none w=1 from if_pos (Or.inl rfl),mul_one]
  have hsome (b : Fin 3) : ((if (some b:Option (Fin 3))=none then 1-3*p else p:ℝ):ℂ)*
      boolPauliConjugationSign (some b) w =
        (p:ℂ)*(if w=none ∨ some b=w then 1 else -1) := by
    rw [if_neg (Option.some_ne_none b)]
    congr 1
    unfold boolPauliConjugationSign
    simp only [reduceCtorEq,false_or]
  rw [Fintype.sum_option,hnone,Finset.sum_congr rfl fun b _ => hsome b]
  rcases w with _|a
  · rw [if_pos rfl]
    have h (b : Fin 3) : (p:ℂ)*(if (none:Option (Fin 3))=none ∨ some b=none then (1:ℂ) else -1) =
        (p:ℂ) := by rw [if_pos (Or.inl rfl),mul_one]
    rw [Finset.sum_congr rfl fun b _ => h b,Finset.sum_const,Finset.card_univ,Fintype.card_fin,
      nsmul_eq_mul]
    push_cast
    ring
  · rw [if_neg (Option.some_ne_none a)]
    have h (b : Fin 3) :
        (p:ℂ)*(if (some a:Option (Fin 3))=none ∨ some b=some a then (1:ℂ) else -1) =
          2*(p:ℂ)*(if b=a then 1 else 0)-(p:ℂ) := by
      by_cases hb : b=a
      · rw [if_pos (Or.inr (congrArg some hb)),if_pos hb]
        ring
      · have hno : ¬((some a:Option (Fin 3))=none ∨ some b=some a) := by
          rintro (h|h)
          · exact Option.some_ne_none a h
          · exact hb (Option.some_injective _ h)
        rw [if_neg hno,if_neg hb]
        ring
    rw [Finset.sum_congr rfl fun b _ => h b,Finset.sum_sub_distrib,←Finset.mul_sum]
    simp only [Finset.sum_ite_eq',Finset.mem_univ,if_true,Finset.sum_const,Finset.card_univ,
      Fintype.card_fin,nsmul_eq_mul]
    push_cast
    ring

/-- Sparse probes average the commutation sign with a word to (1 - 4p)^{size}. -/
theorem sum_probeWeight_sign (p : ℝ) (W : S → Option (Fin 3)) :
    ∑ Q : S → Option (Fin 3), (probeWeight p Q:ℂ)*finitePauliConjugationSign Q W =
      (((1-4*p)^(labelSupport W).card:ℝ):ℂ) := by
  have h := Fintype.prod_sum (fun (v : S) (q : Option (Fin 3)) =>
    ((if q=none then 1-3*p else p:ℝ):ℂ)*boolPauliConjugationSign q (W v))
  have hcard : (univ.filter fun v : S => ¬W v=none)=labelSupport W := by
    ext v
    rw [Finset.mem_filter,mem_labelSupport]
    exact ⟨fun h => h.2,fun h => ⟨Finset.mem_univ v,h⟩⟩
  calc
    _ = ∑ Q : S → Option (Fin 3), ∏ v, ((if Q v=none then 1-3*p else p:ℝ):ℂ)*
          boolPauliConjugationSign (Q v) (W v) := by
      refine sum_congr rfl fun Q _ => ?_
      unfold probeWeight finitePauliConjugationSign
      rw [Complex.ofReal_prod,Finset.prod_mul_distrib]
    _ = ∏ v, ((if W v=none then 1 else 1-4*p:ℝ):ℂ) := by
      rw [←h]
      exact Finset.prod_congr rfl fun v _ => sum_letter_sign p (W v)
    _ = _ := by
      rw [←Complex.ofReal_prod,Finset.prod_ite,Finset.prod_const_one,one_mul,Finset.prod_const,
        hcard]

theorem sum_probeWeight_sign_re (p : ℝ) (W : S → Option (Fin 3)) :
    ∑ Q : S → Option (Fin 3), probeWeight p Q*(finitePauliConjugationSign Q W).re =
      (1-4*p)^(labelSupport W).card := by
  have h := congrArg Complex.re (sum_probeWeight_sign p W)
  rw [Complex.re_sum,Complex.ofReal_re] at h
  rw [←h]
  exact sum_congr rfl fun Q _ => (Complex.re_ofReal_mul _ _).symm

/-- A signed sum over words, averaged over sparse probes. -/
theorem sum_probeWeight_signed (p : ℝ) (m : (S → Option (Fin 3)) → ℝ) :
    ∑ Q : S → Option (Fin 3), probeWeight p Q*
        ∑ W, (finitePauliConjugationSign Q W).re*m W =
      ∑ W, (1-4*p)^(labelSupport W).card*m W := by
  simp only [Finset.mul_sum]
  rw [Finset.sum_comm]
  refine sum_congr rfl fun W _ => ?_
  rw [←sum_probeWeight_sign_re p W,Finset.sum_mul]
  exact sum_congr rfl fun Q _ => (mul_assoc _ _ _).symm

/-- Mean return overlap of a matrix over sparse random Pauli words. -/
def sparseReturn (p : ℝ) (U : SpinMatrix S) : ℝ :=
  ∑ Q : S → Option (Fin 3), probeWeight p Q*returnOverlap U (finitePauliMatrix Q)

/-- The sparse-probe return is the generating function of the size distribution. -/
theorem sparseReturn_eq (p : ℝ) (U : SpinMatrix S) :
    sparseReturn p U=∑ W, (1-4*p)^(labelSupport W).card*‖pauliCoeff U W‖^2 := by
  unfold sparseReturn
  simp only [returnOverlap_eq_sum_sign]
  exact sum_probeWeight_signed p _

/-- Chernoff bound: the mass on words of at most m letters. -/
theorem sizeMass_le_sparseReturn {p : ℝ} (hp0 : 0 ≤ p) (hp : 4*p ≤ 1) (m : ℕ)
    (U : SpinMatrix S) : (1-4*p)^m*sizeMass m U ≤ sparseReturn p U := by
  have hb : 0 ≤ 1-4*p := by linarith only [hp]
  have hb1 : 1-4*p ≤ 1 := by linarith only [hp0]
  rw [sparseReturn_eq]
  unfold sizeMass
  rw [Finset.mul_sum]
  calc
    _ ≤ ∑ W : S → Option (Fin 3) with (labelSupport W).card ≤ m,
        (1-4*p)^(labelSupport W).card*‖pauliCoeff U W‖^2 := by
      refine sum_le_sum fun W hW => mul_le_mul_of_nonneg_right ?_ (by positivity)
      exact pow_le_pow_of_le_one hb hb1 (Finset.mem_filter.mp hW).2
    _ ≤ _ := sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun W _ _ =>
      mul_nonneg (pow_nonneg hb _) (by positivity)
end Words

/-- Sparse-probe certificate: within ε of a circuit of s gates the mean
return overlap over sparse random words is at least (1 - 4p)^{2s} (1 - ε²). -/
theorem sparseReturn_ge_of_approximation {N : ℕ} {ε p : ℝ} {s : ℕ} {U : SpinMatrix (Fin N)}
    (hp0 : 0 ≤ p) (hp : 4*p ≤ 1) (hU : U ∈ unitary (SpinMatrix (Fin N)))
    (h : HasProjectiveCircuitApproximation N ε s U) :
    (1-4*p)^(2*s)*(1-ε^2) ≤ sparseReturn p U :=
  (mul_le_mul_of_nonneg_left (sizeMass_ge_of_approximation hU h)
    (pow_nonneg (by linarith only [hp]) _)).trans (sizeMass_le_sparseReturn hp0 hp _ U)

/-- Gate floor from sparse probes. -/
theorem not_approximation_of_sparseReturn {N : ℕ} {ε p : ℝ} {s : ℕ} {U : SpinMatrix (Fin N)}
    (hp0 : 0 ≤ p) (hp : 4*p ≤ 1) (hU : U ∈ unitary (SpinMatrix (Fin N)))
    (h : sparseReturn p U<(1-4*p)^(2*s)*(1-ε^2)) :
    ¬HasProjectiveCircuitApproximation N ε s U := fun hc =>
  (sparseReturn_ge_of_approximation hp0 hp hU hc).not_gt h

variable {n : ℕ}

/-- Annealed autocorrelation of a Pauli word on the Gaussian chain: the mean
echo between the couplings and their sign flip by the word. -/
def meanReturn (n : ℕ) (t : ℝ) (Q : Fin (n+2) → Option (Fin 3)) : ℝ :=
  ∫ x, returnOverlap (chainEvolution x t) (finitePauliMatrix Q) ∂couplingLaw n

/-- Sparse probes read the size generating function of the error law. -/
theorem sum_probeWeight_meanReturn (p t : ℝ) :
    ∑ Q : Fin (n+2) → Option (Fin 3), probeWeight p Q*meanReturn n t Q =
      ∑ W, (1-4*p)^(labelSupport W).card*errorLaw n t W := by
  unfold meanReturn
  simp only [integral_returnOverlap]
  exact sum_probeWeight_signed p _

/-- The probability of a cheap date is bounded by the annealed echo under
sparse coupling sign flips. -/
theorem gaussian_cheap_probability_le_sparse (n s : ℕ) (t ε : ℝ) {p : ℝ} (hp0 : 0 ≤ p)
    (hp : 4*p ≤ 1) :
    (1-4*p)^(2*s)*((1-ε^2)*pathPauliDisorderLaw.real
      {ω | HasProjectiveCircuitApproximation (n+2) ε s
        (unitaryEvolution (pathHamiltonian (pathPauliDisorderShell ω n)) t)}) ≤
      ∑ Q : Fin (n+2) → Option (Fin 3), probeWeight p Q*meanReturn n t Q := by
  have hb : 0 ≤ 1-4*p := by linarith only [hp]
  have hb1 : 1-4*p ≤ 1 := by linarith only [hp0]
  rw [sum_probeWeight_meanReturn]
  calc
    _ ≤ (1-4*p)^(2*s)*∑ W : Fin (n+2) → Option (Fin 3) with (labelSupport W).card ≤ 2*s,
        errorLaw n t W :=
      mul_le_mul_of_nonneg_left (gaussian_cheap_probability_le n s t ε) (pow_nonneg hb _)
    _ ≤ ∑ W : Fin (n+2) → Option (Fin 3) with (labelSupport W).card ≤ 2*s,
        (1-4*p)^(labelSupport W).card*errorLaw n t W := by
      rw [Finset.mul_sum]
      refine sum_le_sum fun W hW => mul_le_mul_of_nonneg_right ?_ (errorLaw_nonneg t W)
      exact pow_le_pow_of_le_one hb hb1 (Finset.mem_filter.mp hW).2
    _ ≤ _ := sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun W _ _ =>
      mul_nonneg (pow_nonneg hb _) (errorLaw_nonneg t W)

#print axioms sparseReturn_eq
#print axioms not_approximation_of_sparseReturn
#print axioms gaussian_cheap_probability_le_sparse
end
end GaloisForLFunctions.HTGeometry.UntouchedSites.ErrorLaw
