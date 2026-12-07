import GaloisForLFunctions.HTGeometry.Quantum.GaussianPath.UntouchedSites.ErrorLaw.FitProbability
import GaloisForLFunctions.HTGeometry.PauliCommutatorCoefficient

/-! # Pauli autocorrelations and the size distribution

For any matrix U with Pauli coefficients c_W and any Pauli word Q,

  2^{-N} tr(U^* Q U Q) = ∑_W s(Q,W) |c_W|²,

with s(Q,W) = ±1 the commutation sign. Summed over the single-site Pauli
matrices this gives the overlap deficit of a unitary as four times its mean
operator size, ∑_W |supp W| |c_W|².

Averaged over the disorder of the Gaussian chain, the autocorrelation of Q
at time t is the signed sum ∑_W s(Q,W) π_t(W) of the error law. Inverting
over all Q, every weight of the error law is at most the mean over Pauli
words of the absolute averaged autocorrelation. -/

open Matrix Finset MeasureTheory ProbabilityTheory
open scoped Matrix.Norms.L2Operator ComplexConjugate
namespace GaloisForLFunctions.HTGeometry.UntouchedSites.ErrorLaw
open LocalReturns
noncomputable section

section Words
variable {S : Type*} [Fintype S] [DecidableEq S]

omit [DecidableEq S] in
theorem conjugationSign_ofReal_re (Q W : S → Option (Fin 3)) :
    (((finitePauliConjugationSign Q W).re:ℝ):ℂ)=finitePauliConjugationSign Q W := by
  rcases conjugationSign_eq Q W with h|h <;> rw [h] <;> simp

omit [DecidableEq S] in
theorem conjugationSign_re_sq (Q W : S → Option (Fin 3)) :
    (finitePauliConjugationSign Q W).re*(finitePauliConjugationSign Q W).re=1 := by
  rcases conjugationSign_eq Q W with h|h <;> rw [h] <;> simp

theorem trace_word_conj (W W' Q : S → Option (Fin 3)) :
    trace (finitePauliMatrix W*finitePauliMatrix Q*finitePauliMatrix W'*finitePauliMatrix Q) =
      finitePauliConjugationSign Q W'*(if W=W' then (2:ℂ)^Fintype.card S else 0) := by
  have h : finitePauliMatrix W*finitePauliMatrix Q*finitePauliMatrix W'*finitePauliMatrix Q =
      finitePauliMatrix W*(finitePauliMatrix Q*finitePauliMatrix W'*finitePauliMatrix Q) := by
    simp only [Matrix.mul_assoc]
  rw [h,finitePauliMatrix_conj,Matrix.mul_smul,trace_smul,trace_pauli_mul,smul_eq_mul]

/-- The trace of U^* Q U Q is the signed sum of the squared Pauli coefficients. -/
theorem trace_star_conj (U : SpinMatrix S) (Q : S → Option (Fin 3)) :
    trace (star U*finitePauliMatrix Q*U*finitePauliMatrix Q) =
      (((2:ℝ)^Fintype.card S*
        ∑ W, (finitePauliConjugationSign Q W).re*‖pauliCoeff U W‖^2:ℝ):ℂ) := by
  have hs : (∑ W, conj (pauliCoeff U W) • finitePauliMatrix W)=star U := by
    conv_rhs => rw [←sum_pauliCoeff_smul U]
    rw [star_sum]
    refine sum_congr rfl fun W _ => ?_
    rw [star_smul,
      show star (finitePauliMatrix W)=finitePauliMatrix W from finitePauliMatrix_isHermitian W]
    rfl
  have h := pauliCombination_conj (fun W => conj (pauliCoeff U W)) (finitePauliMatrix Q)
  rw [hs,star_star] at h
  rw [h,Finset.sum_mul,trace_sum,Complex.ofReal_mul,Complex.ofReal_sum,Finset.mul_sum]
  refine sum_congr rfl fun W _ => ?_
  rw [Finset.sum_mul,trace_sum,Finset.sum_eq_single W]
  · rw [Matrix.smul_mul,trace_smul,trace_word_conj,if_pos rfl,Complex.conj_conj,smul_eq_mul,
      mul_comm (conj (pauliCoeff U W)),Complex.mul_conj,Complex.normSq_eq_norm_sq]
    push_cast
    rw [conjugationSign_ofReal_re]
    ring
  · intro W' _ hne
    rw [Matrix.smul_mul,trace_smul,trace_word_conj,if_neg (Ne.symm hne),mul_zero,smul_zero]
  · intro hc
    exact absurd (Finset.mem_univ W) hc

/-- Autocorrelation of a Pauli word under conjugation by any matrix. -/
theorem returnOverlap_eq_sum_sign (U : SpinMatrix S) (Q : S → Option (Fin 3)) :
    returnOverlap U (finitePauliMatrix Q) =
      ∑ W, (finitePauliConjugationSign Q W).re*‖pauliCoeff U W‖^2 := by
  unfold returnOverlap
  rw [trace_star_conj,Complex.ofReal_re,Fintype.card_fun,Fintype.card_bool]
  push_cast
  exact mul_div_cancel_left₀ _ (by positivity)

/-- The three Pauli matrices of a site detect whether a word acts there. -/
theorem sum_one_sub_siteSign (W : S → Option (Fin 3)) (v : S) :
    ∑ a : Fin 3, (1-(finitePauliConjugationSign (siteLabel v a) W).re) =
      if W v=none then 0 else 4 := by
  have hs (a : Fin 3) : (finitePauliConjugationSign (siteLabel v a) W).re =
      if W v=none ∨ some a=W v then 1 else -1 := by
    rw [show finitePauliConjugationSign (siteLabel v a) W=boolPauliConjugationSign (some a) (W v)
      from finitePauliConjugationSign_singlePauliAxisLabel W v a]
    unfold boolPauliConjugationSign
    simp only [reduceCtorEq,false_or]
    split_ifs <;> simp
  simp only [hs]
  rcases hW : W v with _|b
  · simp
  · -- a letter b anticommutes with the two other Pauli matrices of its site
    have hterm (a : Fin 3) :
        (1-if (some b:Option (Fin 3))=none ∨ some a=some b then (1:ℝ) else -1) =
          2-2*(if a=b then 1 else 0) := by
      simp only [reduceCtorEq,false_or,Option.some.injEq]
      split_ifs <;> norm_num
    rw [if_neg (Option.some_ne_none b),Finset.sum_congr rfl fun a _ => hterm a,
      Finset.sum_sub_distrib,←Finset.mul_sum]
    simp only [Finset.sum_ite_eq',Finset.mem_univ,if_true,Finset.sum_const,Finset.card_univ,
      Fintype.card_fin,nsmul_eq_mul]
    norm_num

/-- The overlap deficit of a unitary is four times its mean operator size. -/
theorem overlapDeficit_eq_size {N : ℕ} {U : SpinMatrix (Fin N)}
    (hU : U ∈ unitary (SpinMatrix (Fin N))) :
    overlapDeficit U=4*∑ W, ((labelSupport W).card:ℝ)*‖pauliCoeff U W‖^2 := by
  have hone := sum_normSq_pauliCoeff_unitary hU
  have hterm (v : Fin N) (a : Fin 3) : 1-returnOverlap U (spin v a) =
      ∑ W, (1-(finitePauliConjugationSign (siteLabel v a) W).re)*‖pauliCoeff U W‖^2 := by
    have h := returnOverlap_eq_sum_sign U (siteLabel v a)
    change returnOverlap U (spin v a)=_ at h
    rw [h]
    calc
      1-∑ W, (finitePauliConjugationSign (siteLabel v a) W).re*‖pauliCoeff U W‖^2
          = ∑ W, ‖pauliCoeff U W‖^2-
              ∑ W, (finitePauliConjugationSign (siteLabel v a) W).re*‖pauliCoeff U W‖^2 := by
            rw [hone]
      _ = ∑ W, (‖pauliCoeff U W‖^2-
              (finitePauliConjugationSign (siteLabel v a) W).re*‖pauliCoeff U W‖^2) := by
            rw [Finset.sum_sub_distrib]
      _ = _ := sum_congr rfl fun W _ => by ring
  unfold overlapDeficit
  rw [Finset.sum_congr rfl fun v _ => Finset.sum_congr rfl fun a _ => hterm v a]
  rw [Finset.sum_congr rfl fun v _ => Finset.sum_comm,Finset.sum_comm,Finset.mul_sum]
  refine sum_congr rfl fun W _ => ?_
  rw [Finset.sum_congr rfl fun v _ => (Finset.sum_mul _ _ _).symm,←Finset.sum_mul,
    Finset.sum_congr rfl fun v _ => sum_one_sub_siteSign W v,Finset.sum_ite,Finset.sum_const_zero,
    zero_add,Finset.sum_const,nsmul_eq_mul]
  have hcard : (univ.filter fun v : Fin N => ¬W v=none)=labelSupport W := by
    ext v
    rw [Finset.mem_filter,mem_labelSupport]
    exact ⟨fun h => h.2,fun h => ⟨Finset.mem_univ v,h⟩⟩
  rw [hcard]
  ring
/-- Within ε of a circuit of s gates the mean operator size is at most 2s + ε²N. -/
theorem meanSize_le_of_approximation {N : ℕ} {ε : ℝ} {s : ℕ} {U : SpinMatrix (Fin N)}
    (hU : U ∈ unitary (SpinMatrix (Fin N))) (h : HasProjectiveCircuitApproximation N ε s U) :
    ∑ W, ((labelSupport W).card:ℝ)*‖pauliCoeff U W‖^2 ≤ 2*s+ε^2*N := by
  obtain ⟨T,hT,hmass⟩ := outsideMass_le_of_approximation h
  have hone := sum_normSq_pauliCoeff_unitary hU
  have hsplit := Finset.sum_filter_add_sum_filter_not (univ : Finset (Fin N → Option (Fin 3)))
    (fun W => ¬labelSupport W ⊆ T) (fun W => ((labelSupport W).card:ℝ)*‖pauliCoeff U W‖^2)
  -- words leaving T: at most N letters, total mass at most ε²
  have hout : (∑ W : Fin N → Option (Fin 3) with ¬labelSupport W ⊆ T,
      ((labelSupport W).card:ℝ)*‖pauliCoeff U W‖^2) ≤ N*outsideMass T U := by
    unfold outsideMass
    rw [Finset.mul_sum]
    refine sum_le_sum fun W _ => mul_le_mul_of_nonneg_right ?_ (by positivity)
    have hc : (labelSupport W).card ≤ N := by
      simpa only [Fintype.card_fin] using Finset.card_le_univ (labelSupport W)
    exact_mod_cast hc
  -- words inside T: at most 2s letters, total mass at most one
  have hin : (∑ W : Fin N → Option (Fin 3) with ¬¬labelSupport W ⊆ T,
      ((labelSupport W).card:ℝ)*‖pauliCoeff U W‖^2) ≤ 2*s := by
    calc
      _ ≤ ∑ W : Fin N → Option (Fin 3) with ¬¬labelSupport W ⊆ T,
          (2*s:ℝ)*‖pauliCoeff U W‖^2 := by
        refine sum_le_sum fun W hW => mul_le_mul_of_nonneg_right ?_ (by positivity)
        have h1 := (Finset.card_le_card (not_not.mp (Finset.mem_filter.mp hW).2)).trans hT
        exact_mod_cast h1
      _ = 2*s*∑ W : Fin N → Option (Fin 3) with ¬¬labelSupport W ⊆ T,
          ‖pauliCoeff U W‖^2 := by rw [Finset.mul_sum]
      _ ≤ 2*s*∑ W, ‖pauliCoeff U W‖^2 := by
        refine mul_le_mul_of_nonneg_left ?_ (by positivity)
        exact sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun _ _ _ => by positivity
      _ = 2*s := by rw [hone,mul_one]
  have hN : (N:ℝ)*outsideMass T U ≤ ε^2*N := by
    rw [mul_comm]
    exact mul_le_mul_of_nonneg_right hmass (Nat.cast_nonneg N)
  linarith only [hsplit,hout,hin,hN]

/-- Gate count against the overlap deficit of the single-site Pauli matrices. -/
theorem overlapDeficit_le_of_approximation {N : ℕ} {ε : ℝ} {s : ℕ} {U : SpinMatrix (Fin N)}
    (hU : U ∈ unitary (SpinMatrix (Fin N))) (h : HasProjectiveCircuitApproximation N ε s U) :
    overlapDeficit U ≤ 8*s+4*ε^2*N := by
  rw [overlapDeficit_eq_size hU]
  linarith only [meanSize_le_of_approximation hU h]
end Words

variable {n : ℕ}

/-- The averaged autocorrelation of a Pauli word is the signed sum of the error law. -/
theorem integral_returnOverlap (t : ℝ) (Q : Fin (n+2) → Option (Fin 3)) :
    ∫ x, returnOverlap (chainEvolution x t) (finitePauliMatrix Q) ∂couplingLaw n =
      ∑ W, (finitePauliConjugationSign Q W).re*errorLaw n t W := by
  simp only [returnOverlap_eq_sum_sign]
  rw [integral_finsetSum _ fun W _ => (integrable_normSq_coeff t W).const_mul _]
  exact sum_congr rfl fun W _ => integral_const_mul _ _

/-- Real form of the orthogonality of commutation signs. -/
theorem sum_sign_re_mul (W W' : Fin (n+2) → Option (Fin 3)) :
    ∑ Q : Fin (n+2) → Option (Fin 3),
      (finitePauliConjugationSign Q W).re*(finitePauliConjugationSign Q W').re =
      if W=W' then (4:ℝ)^(n+2) else 0 := by
  apply Complex.ofReal_injective
  have h := finitePauliConjugationSign_orthogonality W W'
  rw [Fintype.card_fin] at h
  rw [Complex.ofReal_sum]
  simp only [Complex.ofReal_mul,conjugationSign_ofReal_re]
  rw [h]
  split_ifs <;> push_cast <;> rfl

/-- Inversion: the error law is the signed mean of the averaged autocorrelations. -/
theorem errorLaw_eq_sum_returnOverlap (t : ℝ) (W : Fin (n+2) → Option (Fin 3)) :
    (4:ℝ)^(n+2)*errorLaw n t W=∑ Q : Fin (n+2) → Option (Fin 3),
      (finitePauliConjugationSign Q W).re*
        ∫ x, returnOverlap (chainEvolution x t) (finitePauliMatrix Q) ∂couplingLaw n := by
  simp only [integral_returnOverlap,Finset.mul_sum]
  rw [Finset.sum_comm]
  have hW' (W' : Fin (n+2) → Option (Fin 3)) :
      ∑ Q : Fin (n+2) → Option (Fin 3), (finitePauliConjugationSign Q W).re*
        ((finitePauliConjugationSign Q W').re*errorLaw n t W') =
      (if W=W' then (4:ℝ)^(n+2) else 0)*errorLaw n t W' := by
    rw [←sum_sign_re_mul,Finset.sum_mul]
    exact sum_congr rfl fun Q _ => by ring
  rw [Finset.sum_congr rfl fun W' _ => hW' W',Finset.sum_eq_single W]
  · rw [if_pos rfl]
  · intro W' _ hne
    rw [if_neg (Ne.symm hne),zero_mul]
  · intro hc
    exact absurd (Finset.mem_univ W) hc

/-- Every weight of the error law is at most the mean over all Pauli words
of the absolute averaged autocorrelation. -/
theorem errorLaw_le_mean_abs_returnOverlap (t : ℝ) (W : Fin (n+2) → Option (Fin 3)) :
    (4:ℝ)^(n+2)*errorLaw n t W ≤ ∑ Q : Fin (n+2) → Option (Fin 3),
      |∫ x, returnOverlap (chainEvolution x t) (finitePauliMatrix Q) ∂couplingLaw n| := by
  rw [errorLaw_eq_sum_returnOverlap]
  refine sum_le_sum fun Q _ => ?_
  have hs := conjugationSign_re_sq Q W
  have habs : |(finitePauliConjugationSign Q W).re|=1 := by
    have h2 : |(finitePauliConjugationSign Q W).re|^2=1 := by rw [sq_abs,pow_two,hs]
    exact (pow_eq_one_iff_of_nonneg (abs_nonneg _) two_ne_zero).mp h2
  calc
    _ ≤ |(finitePauliConjugationSign Q W).re*
        ∫ x, returnOverlap (chainEvolution x t) (finitePauliMatrix Q) ∂couplingLaw n| :=
      le_abs_self _
    _ = _ := by rw [abs_mul,habs,one_mul]

#print axioms overlapDeficit_eq_size
#print axioms overlapDeficit_le_of_approximation
#print axioms integral_returnOverlap
#print axioms errorLaw_le_mean_abs_returnOverlap
end
end GaloisForLFunctions.HTGeometry.UntouchedSites.ErrorLaw
