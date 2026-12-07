import GaloisForLFunctions.HTGeometry.Quantum.GaussianPath.UntouchedSites.LocalReturns.ChainMoments
import GaloisForLFunctions.HTGeometry.PauliParseval

/-! # Operator size of a unitary near a short circuit

Expand U in Pauli words, U = ∑ c_W W. A circuit of s gates acts on a set T
of at most 2s qubits, so its expansion only contains words supported in T.
The coefficients of U on the other words are those of the difference, and
Parseval bounds their squared mass by the squared error. Hence a unitary
within ε of a circuit of s gates carries Pauli mass at least 1 - ε² on words
of at most 2s letters: gate count is at least half the size below which the
operator-size distribution of U has mass 1 - ε². No net of circuits enters,
and the error may be measured in normalized Hilbert–Schmidt norm. -/

open Matrix Finset
open scoped Matrix.Norms.L2Operator
namespace GaloisForLFunctions.HTGeometry.UntouchedSites.ErrorLaw
open LocalReturns
noncomputable section

variable {S : Type*} [Fintype S] [DecidableEq S]

/-- Squared Pauli mass of a matrix on the words that leave the site set T. -/
def outsideMass (T : Finset S) (U : SpinMatrix S) : ℝ :=
  ∑ W : S → Option (Fin 3) with ¬labelSupport W ⊆ T, ‖pauliCoeff U W‖^2

/-- Squared Pauli mass on the words with at most m letters. -/
def sizeMass (m : ℕ) (U : SpinMatrix S) : ℝ :=
  ∑ W : S → Option (Fin 3) with (labelSupport W).card ≤ m, ‖pauliCoeff U W‖^2

theorem pauliCoeff_sub (U M : SpinMatrix S) (W : S → Option (Fin 3)) :
    pauliCoeff (U-M) W=pauliCoeff U W-pauliCoeff M W := by
  simp only [pauliCoeff,map_sub,Finsupp.coe_sub,Pi.sub_apply]

/-- Parseval: the squared Pauli coefficients sum to the normalized
Hilbert–Schmidt square. -/
theorem sum_normSq_pauliCoeff (A : SpinMatrix S) :
    (2:ℝ)^Fintype.card S*∑ W, ‖pauliCoeff A W‖^2=frobSq A := by
  have h := frobSq_pauliCombination (pauliCoeff A)
  rw [sum_pauliCoeff_smul] at h
  exact h.symm

/-- A matrix commuting with the three Pauli matrices of a site has no
coefficient on a word with a letter at that site. -/
theorem pauliCoeff_eq_zero_of_commute {M : SpinMatrix S} {v : S}
    (hM : ∀ a, Commute M (spin v a)) {W : S → Option (Fin 3)} (hW : W v ≠ none) :
    pauliCoeff M W=0 := by
  obtain ⟨a,ha⟩ := Option.ne_none_iff_exists'.mp hW
  -- a Pauli matrix of the site anticommuting with the word
  obtain ⟨b,hb⟩ : ∃ b : Fin 3, b ≠ a := by
    fin_cases a
    exacts [⟨1,by decide⟩,⟨0,by decide⟩,⟨0,by decide⟩]
  have hnc : ¬Commute (spin v b) (finitePauliMatrix W) := by
    rw [spin_commute_iff,ha]
    rintro (h|h)
    · exact Option.some_ne_none a h
    · exact hb (Option.some_injective _ h).symm
  have hsign : finitePauliConjugationSign (siteLabel v b) W = -1 := by
    have h1 : finitePauliConjugationSign (siteLabel v b) W ≠ 1 := fun h =>
      hnc ((finitePauli_commute_iff_sign _ _).mpr h)
    have h2 := finitePauliConjugationSign_sq (siteLabel v b) W
    rcases mul_self_eq_one_iff.mp h2 with h|h
    · exact absurd h h1
    · exact h
  have hconj : spin v b*finitePauliMatrix W*spin v b = -finitePauliMatrix W := by
    have h := finitePauliMatrix_conj (siteLabel v b) W
    rw [hsign,neg_one_smul] at h
    exact h
  have hsq : spin v b*spin v b=1 := spin_sq v b
  have htr : trace (finitePauliMatrix W*M) = -trace (finitePauliMatrix W*M) := by
    calc
      trace (finitePauliMatrix W*M)
          = trace (finitePauliMatrix W*M*(spin v b*spin v b)) := by rw [hsq,mul_one]
      _ = trace (finitePauliMatrix W*(M*spin v b)*spin v b) := by
        rw [Matrix.mul_assoc,Matrix.mul_assoc,Matrix.mul_assoc]
      _ = trace (finitePauliMatrix W*(spin v b*M)*spin v b) := by rw [(hM b).eq]
      _ = trace (spin v b*finitePauliMatrix W*spin v b*M) := by
        rw [trace_mul_comm]
        simp only [Matrix.mul_assoc]
      _ = -trace (finitePauliMatrix W*M) := by rw [hconj,Matrix.neg_mul,trace_neg]
  have hzero : trace (finitePauliMatrix W*M)=0 := by
    have h2 : (2:ℂ)*trace (finitePauliMatrix W*M)=0 := by linear_combination htr
    exact (mul_eq_zero.mp h2).resolve_left two_ne_zero
  have hc := trace_star_pauli_mul M W
  rw [show star (finitePauliMatrix W)=finitePauliMatrix W from finitePauliMatrix_isHermitian W,
    hzero] at hc
  exact (mul_eq_zero.mp hc.symm).resolve_left (pow_ne_zero _ two_ne_zero)

/-- If M commutes with every Pauli matrix off T, the Pauli mass of U on the
words leaving T is at most the normalized Hilbert–Schmidt square of U - M. -/
theorem outsideMass_le_frobSq {T : Finset S} {U M : SpinMatrix S}
    (hM : ∀ v ∉ T, ∀ a, Commute M (spin v a)) :
    (2:ℝ)^Fintype.card S*outsideMass T U ≤ frobSq (U-M) := by
  rw [←sum_normSq_pauliCoeff (U-M)]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  unfold outsideMass
  calc
    _ = ∑ W : S → Option (Fin 3) with ¬labelSupport W ⊆ T, ‖pauliCoeff (U-M) W‖^2 := by
      refine sum_congr rfl fun W hW => ?_
      obtain ⟨v,hv,hvT⟩ := Finset.not_subset.mp (Finset.mem_filter.mp hW).2
      rw [pauliCoeff_sub,pauliCoeff_eq_zero_of_commute (hM v hvT) (mem_labelSupport.mp hv),sub_zero]
    _ ≤ _ := sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun _ _ _ => by positivity

/-- The same bound with the error in operator norm. -/
theorem outsideMass_le_opNorm {T : Finset S} {U M : SpinMatrix S}
    (hM : ∀ v ∉ T, ∀ a, Commute M (spin v a)) : outsideMass T U ≤ ‖U-M‖^2 := by
  have h1 := outsideMass_le_frobSq (U:=U) hM
  have h2 := frobSq_le_card_mul_opNorm_sq (U-M)
  have hcard : (Fintype.card (S → Bool):ℝ)=(2:ℝ)^Fintype.card S := by
    rw [Fintype.card_fun,Fintype.card_bool]
    push_cast
    rfl
  rw [hcard] at h2
  exact le_of_mul_le_mul_left (h1.trans h2) (by positivity)

/-- A unitary has total Pauli mass one. -/
theorem sum_normSq_pauliCoeff_unitary {U : SpinMatrix S} (hU : U ∈ unitary (SpinMatrix S)) :
    ∑ W, ‖pauliCoeff U W‖^2=1 := by
  have hf : frobSq U=(2:ℝ)^Fintype.card S := by
    apply Complex.ofReal_injective
    rw [ofReal_frobSq_eq_trace,(Unitary.mem_iff.mp hU).1,trace_one,Fintype.card_fun,
      Fintype.card_bool]
    push_cast
    rfl
  have h := sum_normSq_pauliCoeff U
  rw [hf] at h
  exact mul_left_cancel₀ (pow_ne_zero _ two_ne_zero) (h.trans (mul_one _).symm)

/-- Words of more than card T letters leave T. -/
theorem one_sub_outsideMass_le_sizeMass {T : Finset S} {m : ℕ} (hT : T.card ≤ m)
    {U : SpinMatrix S} (hU : U ∈ unitary (SpinMatrix S)) : 1-outsideMass T U ≤ sizeMass m U := by
  have hsplit := Finset.sum_filter_add_sum_filter_not (univ : Finset (S → Option (Fin 3)))
    (fun W => ¬labelSupport W ⊆ T) (fun W => ‖pauliCoeff U W‖^2)
  rw [sum_normSq_pauliCoeff_unitary hU] at hsplit
  have hsub : (∑ W : S → Option (Fin 3) with ¬¬labelSupport W ⊆ T, ‖pauliCoeff U W‖^2) ≤
      sizeMass m U := by
    unfold sizeMass
    refine sum_le_sum_of_subset_of_nonneg (fun W hW => ?_) fun _ _ _ => by positivity
    rw [Finset.mem_filter] at hW ⊢
    exact ⟨hW.1,(Finset.card_le_card (not_not.mp hW.2)).trans hT⟩
  unfold outsideMass
  linarith only [hsplit,hsub]

variable {N : ℕ}

/-- A unitary within ε of a circuit of s gates has Pauli mass at most ε² on
the words leaving the at most 2s qubits of the circuit. -/
theorem outsideMass_le_of_approximation {ε : ℝ} {s : ℕ} {U : SpinMatrix (Fin N)}
    (h : HasProjectiveCircuitApproximation N ε s U) :
    ∃ T : Finset (Fin N), T.card ≤ 2*s ∧ outsideMass T U ≤ ε^2 := by
  classical
  obtain ⟨z,_,C,hC,herr⟩ := h
  refine ⟨C.touchedSites,C.card_touchedSites_le.trans (by omega),?_⟩
  have hM : ∀ v ∉ C.touchedSites, ∀ a,
      Commute (z • (C.eval : SpinMatrix (Fin N))) (spin v a) := by
    intro v hv a
    have hP : IsSiteSupported {v} (spin v a) :=
      finitePauliMatrix_isSiteSupported_of_eq_none _ _ fun w hw => by
        simpa only [Finset.mem_singleton] using (show siteLabel v a w=none from
          if_neg (by simpa only [Finset.mem_singleton] using hw))
    have hd : Disjoint ({v} : Finset _) C.touchedSites := Finset.disjoint_singleton_left.mpr hv
    exact (commute_of_isSiteSupported_disjoint hd hP
      (C.isSiteSupported_touchedSites.complex_smul z)).symm
  have hn : 0 ≤ ‖U-z • (C.eval : SpinMatrix (Fin N))‖ := norm_nonneg _
  exact (outsideMass_le_opNorm hM).trans (pow_le_pow_left₀ hn herr 2)

/-- Size certificate: within ε of a circuit of s gates, the words of at most
2s letters carry Pauli mass at least 1 - ε². -/
theorem sizeMass_ge_of_approximation {ε : ℝ} {s : ℕ} {U : SpinMatrix (Fin N)}
    (hU : U ∈ unitary (SpinMatrix (Fin N))) (h : HasProjectiveCircuitApproximation N ε s U) :
    1-ε^2 ≤ sizeMass (2*s) U := by
  obtain ⟨T,hT,hmass⟩ := outsideMass_le_of_approximation h
  have h1 := one_sub_outsideMass_le_sizeMass hT hU
  linarith only [h1,hmass]

/-- Gate floor from operator size. -/
theorem not_approximation_of_sizeMass {ε : ℝ} {s : ℕ} {U : SpinMatrix (Fin N)}
    (hU : U ∈ unitary (SpinMatrix (Fin N))) (h : sizeMass (2*s) U<1-ε^2) :
    ¬HasProjectiveCircuitApproximation N ε s U := fun hc =>
  (sizeMass_ge_of_approximation hU hc).not_gt h

#print axioms outsideMass_le_of_approximation
#print axioms not_approximation_of_sizeMass
end
end GaloisForLFunctions.HTGeometry.UntouchedSites.ErrorLaw
