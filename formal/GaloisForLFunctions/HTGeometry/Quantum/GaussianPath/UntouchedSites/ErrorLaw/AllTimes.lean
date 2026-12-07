import GaloisForLFunctions.HTGeometry.Quantum.GaussianPath.UntouchedSites.ErrorLaw.LetterSymmetry

/-! # Pauli words met by the orbit at any time

For a Hermitian H with eigenvectors V and energies E_j, the coefficient of
U_t = e^{-itH} on a Pauli word W is 2^{-N} ∑_j e^{-itE_j} ⟨v_j|W|v_j⟩, so

  sup_t |c_W(U_t)|² ≤ 2^{-N} ∑_j ⟨v_j|W|v_j⟩²,

and by Parseval the right side sums to 2^N over the 4^N words. The orbit
of any Hamiltonian therefore meets at most 2^N/(1 - ε²/2)² Pauli words, at
any time. On the Gaussian chain the left side has the same mean for all
words on one support, hence

  P(∃ t ∈ ℝ, ‖U_t - zW‖ ≤ ε) ≤ 2^K 3^{-|supp W|}/(1 - ε²/2)². -/

open Matrix Finset MeasureTheory ProbabilityTheory
open scoped Matrix.Norms.L2Operator ComplexConjugate
namespace GaloisForLFunctions.HTGeometry.UntouchedSites.ErrorLaw
open LocalReturns
noncomputable section

section Spectral
variable {S : Type*} [Fintype S] [DecidableEq S]

private theorem card_config : (Fintype.card (S → Bool):ℝ)=(2:ℝ)^Fintype.card S := by
  rw [Fintype.card_fun,Fintype.card_bool]
  push_cast
  rfl

/-- Diagonal weight of a Pauli word in the eigenbasis of a Hermitian matrix. -/
def diagWeight {H : SpinMatrix S} (hH : H.IsHermitian) (W : S → Option (Fin 3)) : ℝ :=
  ((2:ℝ)^Fintype.card S)⁻¹*∑ j, ‖(star (hH.eigenvectorUnitary : SpinMatrix S)*
    finitePauliMatrix W*(hH.eigenvectorUnitary : SpinMatrix S)) j j‖^2

/-- Coefficients of the evolution in the eigenbasis. -/
theorem pauliCoeff_evolution {H : SpinMatrix S} (hH : H.IsHermitian) (t : ℝ)
    (W : S → Option (Fin 3)) :
    pauliCoeff (unitaryEvolution H t) W=((2:ℂ)^Fintype.card S)⁻¹*
      ∑ j, (star (hH.eigenvectorUnitary : SpinMatrix S)*finitePauliMatrix W*
        (hH.eigenvectorUnitary : SpinMatrix S)) j j*
          Complex.exp (-(Complex.I*(t*hH.eigenvalues j))) := by
  rw [pauliCoeff_eq_trace,unitaryEvolution_spectral hH t]
  congr 1
  rw [←Matrix.mul_assoc,Matrix.trace_mul_comm,←Matrix.mul_assoc,←Matrix.mul_assoc]
  simp only [Matrix.trace,Matrix.diag_apply,Matrix.mul_diagonal]

/-- At every time the squared coefficient is at most the diagonal weight. -/
theorem normSq_pauliCoeff_evolution_le {H : SpinMatrix S} (hH : H.IsHermitian) (t : ℝ)
    (W : S → Option (Fin 3)) :
    ‖pauliCoeff (unitaryEvolution H t) W‖^2 ≤ diagWeight hH W := by
  unfold diagWeight
  set M := star (hH.eigenvectorUnitary : SpinMatrix S)*finitePauliMatrix W*
    (hH.eigenvectorUnitary : SpinMatrix S) with hM
  have hc : ‖((2:ℂ)^Fintype.card S)⁻¹‖=((2:ℝ)^Fintype.card S)⁻¹ := by
    rw [norm_inv,norm_pow,Complex.norm_ofNat]
  have hphase (j : S → Bool) : ‖Complex.exp (-(Complex.I*(t*hH.eigenvalues j)))‖=1 := by
    have h : -(Complex.I*((t:ℂ)*(hH.eigenvalues j:ℂ)))=((-(t*hH.eigenvalues j):ℝ):ℂ)*Complex.I := by
      push_cast
      ring
    rw [h,Complex.norm_exp_ofReal_mul_I]
  have hsum : ‖∑ j, M j j*Complex.exp (-(Complex.I*(t*hH.eigenvalues j)))‖ ≤ ∑ j, ‖M j j‖ := by
    refine (norm_sum_le _ _).trans (le_of_eq (sum_congr rfl fun j _ => ?_))
    rw [norm_mul,hphase,mul_one]
  have hcs : (∑ j, ‖M j j‖)^2 ≤ (2:ℝ)^Fintype.card S*∑ j, ‖M j j‖^2 := by
    have h := sq_sum_le_card_mul_sum_sq (s:=(univ:Finset (S → Bool))) (f:=fun j => ‖M j j‖)
    rwa [Finset.card_univ,card_config] at h
  have hpos : (0:ℝ)<(2:ℝ)^Fintype.card S := by positivity
  rw [pauliCoeff_evolution hH t W,norm_mul,mul_pow,hc]
  calc
    _ ≤ (((2:ℝ)^Fintype.card S)⁻¹)^2*(∑ j, ‖M j j‖)^2 :=
      mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hsum 2) (sq_nonneg _)
    _ ≤ (((2:ℝ)^Fintype.card S)⁻¹)^2*((2:ℝ)^Fintype.card S*∑ j, ‖M j j‖^2) :=
      mul_le_mul_of_nonneg_left hcs (sq_nonneg _)
    _ = _ := by
      field_simp

/-- Projector onto one coordinate. -/
private def coordProj (j : S → Bool) : SpinMatrix S :=
  Matrix.diagonal fun i => if i=j then (1:ℂ) else 0

private theorem trace_mul_coordProj (M : SpinMatrix S) (j : S → Bool) :
    trace (M*coordProj j)=M j j := by
  simp only [coordProj,Matrix.trace,Matrix.diag_apply,Matrix.mul_diagonal,mul_ite,mul_one,
    mul_zero,Finset.sum_ite_eq',Finset.mem_univ,if_true]

omit [DecidableEq S] in
private theorem star_coordProj (j : S → Bool) : star (coordProj j)=coordProj j := by
  rw [Matrix.star_eq_conjTranspose,coordProj,Matrix.diagonal_conjTranspose]
  congr 1
  funext i
  by_cases h : i=j <;> simp [h]

private theorem coordProj_mul_self (j : S → Bool) : coordProj j*coordProj j=coordProj j := by
  rw [coordProj,Matrix.diagonal_mul_diagonal]
  congr 1
  funext i
  by_cases h : i=j <;> simp [h]

private theorem trace_coordProj (j : S → Bool) : trace (coordProj j)=1 := by
  rw [coordProj,Matrix.trace_diagonal]
  simp only [Finset.sum_ite_eq',Finset.mem_univ,if_true]

/-- Parseval in one eigenvector: the squared expectations of all Pauli
words in a unit vector sum to the dimension. -/
theorem sum_normSq_diag {H : SpinMatrix S} (hH : H.IsHermitian) (j : S → Bool) :
    ∑ W : S → Option (Fin 3), ‖(star (hH.eigenvectorUnitary : SpinMatrix S)*
      finitePauliMatrix W*(hH.eigenvectorUnitary : SpinMatrix S)) j j‖^2 =
        (2:ℝ)^Fintype.card S := by
  set V : SpinMatrix S := (hH.eigenvectorUnitary : SpinMatrix S) with hV
  have hVV : star V*V=1 := Unitary.star_mul_self_of_mem hH.eigenvectorUnitary.2
  set B : SpinMatrix S := V*coordProj j*star V with hB
  have hBstar : star B=B := by
    rw [hB,star_mul,star_mul,star_star,star_coordProj,←Matrix.mul_assoc]
  have hBsq : B*B=B := by
    calc
      B*B = V*coordProj j*(star V*V)*coordProj j*star V := by
        rw [hB]
        simp only [Matrix.mul_assoc]
      _ = B := by
        rw [hVV,Matrix.mul_one,Matrix.mul_assoc V,coordProj_mul_self]
  have hfrob : frobSq B=1 := by
    apply Complex.ofReal_injective
    rw [ofReal_frobSq_eq_trace,hBstar,hBsq,hB,Matrix.trace_mul_comm,←Matrix.mul_assoc,hVV,
      Matrix.one_mul,trace_coordProj,Complex.ofReal_one]
  have hcoeff (W : S → Option (Fin 3)) : (star V*finitePauliMatrix W*V) j j =
      (2:ℂ)^Fintype.card S*pauliCoeff B W := by
    have h2 : ((2:ℂ)^Fintype.card S) ≠ 0 := pow_ne_zero _ two_ne_zero
    rw [pauliCoeff_eq_trace,←mul_assoc,mul_inv_cancel₀ h2,one_mul,
      ←trace_mul_coordProj (star V*finitePauliMatrix W*V) j,hB,←Matrix.mul_assoc,
      Matrix.trace_mul_comm (finitePauliMatrix W*(V*coordProj j)) (star V)]
    simp only [Matrix.mul_assoc]
  have hnorm (W : S → Option (Fin 3)) : ‖(star V*finitePauliMatrix W*V) j j‖^2 =
      (2:ℝ)^Fintype.card S*((2:ℝ)^Fintype.card S*‖pauliCoeff B W‖^2) := by
    rw [hcoeff,norm_mul,norm_pow,Complex.norm_ofNat]
    ring
  rw [Finset.sum_congr rfl fun W _ => hnorm W,←Finset.mul_sum,←Finset.mul_sum,
    sum_normSq_pauliCoeff,hfrob,mul_one]

/-- The diagonal weights of all Pauli words sum to the dimension. -/
theorem sum_diagWeight {H : SpinMatrix S} (hH : H.IsHermitian) :
    ∑ W : S → Option (Fin 3), diagWeight hH W=(2:ℝ)^Fintype.card S := by
  unfold diagWeight
  rw [←Finset.mul_sum,Finset.sum_comm,Finset.sum_congr rfl fun j _ => sum_normSq_diag hH j,
    Finset.sum_const,Finset.card_univ,nsmul_eq_mul,card_config]
  field_simp

/-- Coefficient of a Pauli word on itself. -/
theorem coeffOverlap_pauli (U : SpinMatrix S) (W : S → Option (Fin 3)) :
    coeffOverlap U (finitePauliMatrix W)=pauliCoeff U W := by
  have h2 : ((2:ℂ)^Fintype.card S) ≠ 0 := pow_ne_zero _ two_ne_zero
  have hc (W' : S → Option (Fin 3)) : pauliCoeff (finitePauliMatrix W) W'=if W'=W then 1 else 0 := by
    rw [pauliCoeff_eq_trace,trace_pauli_mul]
    split_ifs
    · exact inv_mul_cancel₀ h2
    · exact mul_zero _
  unfold coeffOverlap
  rw [Finset.sum_eq_single W]
  · rw [hc,if_pos rfl,map_one,mul_one]
  · intro W' _ hne
    rw [hc,if_neg hne,map_zero,mul_zero]
  · intro h
    exact absurd (Finset.mem_univ W) h

/-- **Dictionary bound.** The orbit of a Hermitian matrix meets at most
2^N/(1 - ε²/2)² Pauli words, over all times and phases. -/
theorem card_words_met_le {H : SpinMatrix S} (hH : H.IsHermitian) {ε : ℝ} (hε : ε^2<2)
    (𝒲 : Finset (S → Option (Fin 3)))
    (hfit : ∀ W ∈ 𝒲, ∃ t : ℝ, ∃ z : ℂ, ‖z‖=1 ∧
      ‖unitaryEvolution H t-z • finitePauliMatrix W‖ ≤ ε) :
    (1-ε^2/2)^2*𝒲.card ≤ (2:ℝ)^Fintype.card S := by
  have hκ : 0<1-ε^2/2 := by linarith only [hε]
  have hU (t : ℝ) : unitaryEvolution H t ∈ unitary (SpinMatrix S) :=
    unitaryEvolution_mem_unitary (Matrix.isHermitian_iff_isSelfAdjoint.mp hH) t
  have hW (W : S → Option (Fin 3)) (hWm : W ∈ 𝒲) : (1-ε^2/2)^2 ≤ diagWeight hH W := by
    obtain ⟨t,z,hz,h⟩ := hfit W hWm
    have h1 := le_norm_coeffOverlap (hU t) (finitePauliMatrix_mem_unitary W) hz h
    rw [coeffOverlap_pauli] at h1
    exact (pow_le_pow_left₀ hκ.le h1 2).trans (normSq_pauliCoeff_evolution_le hH t W)
  have hnn (W : S → Option (Fin 3)) : 0 ≤ diagWeight hH W :=
    mul_nonneg (inv_nonneg.mpr (by positivity)) (Finset.sum_nonneg fun j _ => by positivity)
  calc
    _ = ∑ _W ∈ 𝒲, (1-ε^2/2)^2 := by rw [Finset.sum_const,nsmul_eq_mul,mul_comm]
    _ ≤ ∑ W ∈ 𝒲, diagWeight hH W := Finset.sum_le_sum hW
    _ ≤ ∑ W, diagWeight hH W :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun W _ _ => hnn W
    _ = _ := sum_diagWeight hH
end Spectral

variable {n : ℕ}

/-- Largest squared coefficient of the chain evolution on a word over all times. -/
def allTimeWeight (n : ℕ) (W : Fin (n+2) → Option (Fin 3)) (x : PathLabel n → ℝ) : ℝ :=
  ⨆ t : ℝ, ‖pauliCoeff (chainEvolution x t) W‖^2

theorem bddAbove_allTime (W : Fin (n+2) → Option (Fin 3)) (x : PathLabel n → ℝ) :
    BddAbove (Set.range fun t : ℝ => ‖pauliCoeff (chainEvolution x t) W‖^2) := by
  refine ⟨1,?_⟩
  rintro _ ⟨t,rfl⟩
  exact pow_le_one₀ (norm_nonneg _) (norm_pauliCoeff_le_one (chainEvolution_mem_unitary x t) W)

theorem le_allTimeWeight (W : Fin (n+2) → Option (Fin 3)) (x : PathLabel n → ℝ) (t : ℝ) :
    ‖pauliCoeff (chainEvolution x t) W‖^2 ≤ allTimeWeight n W x :=
  le_ciSup (bddAbove_allTime W x) t

theorem allTimeWeight_nonneg (W : Fin (n+2) → Option (Fin 3)) (x : PathLabel n → ℝ) :
    0 ≤ allTimeWeight n W x :=
  (sq_nonneg _).trans (le_allTimeWeight W x 0)

theorem allTimeWeight_le_one (W : Fin (n+2) → Option (Fin 3)) (x : PathLabel n → ℝ) :
    allTimeWeight n W x ≤ 1 :=
  ciSup_le fun t =>
    pow_le_one₀ (norm_nonneg _) (norm_pauliCoeff_le_one (chainEvolution_mem_unitary x t) W)

/-- A supremum of continuous functions of the couplings is measurable. -/
theorem measurable_allTimeWeight (W : Fin (n+2) → Option (Fin 3)) :
    Measurable (allTimeWeight n W) :=
  (lowerSemicontinuous_ciSup (bddAbove_allTime W) fun t =>
    ((continuous_pauliCoeff_chain t W).norm.pow 2).lowerSemicontinuous).measurable

theorem integrable_allTimeWeight (W : Fin (n+2) → Option (Fin 3)) :
    Integrable (allTimeWeight n W) (couplingLaw n) := by
  refine Integrable.of_bound (measurable_allTimeWeight W).aestronglyMeasurable 1
    (ae_of_all _ fun x => ?_)
  rw [Real.norm_eq_abs,abs_of_nonneg (allTimeWeight_nonneg W x)]
  exact allTimeWeight_le_one W x

/-- The all-time weight is carried along by the letter exchanges. -/
theorem allTimeWeight_swap (α β : Fin (n+2) → Fin 3) (W : Fin (n+2) → Option (Fin 3))
    (x : PathLabel n → ℝ) :
    allTimeWeight n (swapWord α β W) (swapCoupling α β x)=allTimeWeight n W x := by
  unfold allTimeWeight
  refine congrArg _ (funext fun t => ?_)
  rw [pauliCoeff_swapCoupling,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_swapWordSign,one_mul]

/-- The mean all-time weight depends only on the support. -/
theorem integral_allTimeWeight_eq_of_support {W W' : Fin (n+2) → Option (Fin 3)}
    (h : ∀ v, W v=none ↔ W' v=none) :
    ∫ x, allTimeWeight n W x ∂couplingLaw n=∫ x, allTimeWeight n W' x ∂couplingLaw n := by
  obtain ⟨α,β,hsw⟩ := exists_swapWord_eq h
  have hmp := measurePreserving_swapCoupling (n:=n) α β
  have hmap := integral_map (μ:=couplingLaw n) hmp.measurable.aemeasurable
    (f:=allTimeWeight n W') (measurable_allTimeWeight W').aestronglyMeasurable
  rw [hmp.map_eq] at hmap
  rw [hmap]
  refine integral_congr_ae (ae_of_all _ fun x => ?_)
  change allTimeWeight n W x=allTimeWeight n W' (swapCoupling α β x)
  rw [←hsw,allTimeWeight_swap]

/-- For every draw the all-time weights of all words sum to at most 2^K. -/
theorem sum_allTimeWeight_le (x : PathLabel n → ℝ) :
    ∑ W : Fin (n+2) → Option (Fin 3), allTimeWeight n W x ≤ (2:ℝ)^(n+2) := by
  have hH : (pathHamiltonian (WithLp.toLp 2 x)).IsHermitian :=
    Matrix.isHermitian_iff_isSelfAdjoint.mpr (isSelfAdjoint_pathHamiltonian _)
  have h := sum_diagWeight hH
  rw [Fintype.card_fin] at h
  rw [←h]
  exact Finset.sum_le_sum fun W _ => ciSup_le fun t => normSq_pauliCoeff_evolution_le hH t W

/-- **Mean all-time weight.** E sup_t |c_W(U_t)|² ≤ 2^K 3^{-|supp W|}. -/
theorem three_pow_mul_integral_allTimeWeight_le (W : Fin (n+2) → Option (Fin 3)) :
    (3:ℝ)^(labelSupport W).card*∫ x, allTimeWeight n W x ∂couplingLaw n ≤ (2:ℝ)^(n+2) := by
  have hsum : ∑ W' ∈ supportClass W, ∫ x, allTimeWeight n W' x ∂couplingLaw n =
      (3:ℝ)^(labelSupport W).card*∫ x, allTimeWeight n W x ∂couplingLaw n := by
    rw [Finset.sum_congr rfl fun W' hW' =>
      (integral_allTimeWeight_eq_of_support (mem_supportClass.mp hW')).symm,
      Finset.sum_const,card_supportClass,nsmul_eq_mul]
    push_cast
    rfl
  rw [←hsum,←integral_finsetSum _ fun W' _ => integrable_allTimeWeight W']
  have hle (x : PathLabel n → ℝ) : ∑ W' ∈ supportClass W, allTimeWeight n W' x ≤ (2:ℝ)^(n+2) :=
    (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun W' _ _ =>
      allTimeWeight_nonneg W' x).trans (sum_allTimeWeight_le x)
  have hmono := integral_mono (μ:=couplingLaw n)
    (integrable_finsetSum _ fun W' _ => integrable_allTimeWeight W') (integrable_const _) hle
  rwa [integral_const,probReal_univ,one_smul] at hmono

local instance : IsProbabilityMeasure pathPauliDisorderLaw := by
  unfold pathPauliDisorderLaw
  infer_instance

/-- **A Pauli word is ever met with probability at most
2^K 3^{-|supp W|}/(1 - ε²/2)²**, over all times and phases. -/
theorem gaussian_all_time_word_probability_le (n : ℕ) (W : Fin (n+2) → Option (Fin 3)) {ε : ℝ}
    (hε : ε^2<2) :
    (1-ε^2/2)^2*((3:ℝ)^(labelSupport W).card*pathPauliDisorderLaw.real
      {ω | ∃ t : ℝ, ∃ z : ℂ, ‖z‖=1 ∧
        ‖unitaryEvolution (pathHamiltonian (pathPauliDisorderShell ω n)) t-
          z • finitePauliMatrix W‖ ≤ ε}) ≤ (2:ℝ)^(n+2) := by
  have hκ : 0<1-ε^2/2 := by linarith only [hε]
  have hmeas : MeasurableSet {x : PathLabel n → ℝ | (1-ε^2/2)^2 ≤ allTimeWeight n W x} :=
    measurableSet_le measurable_const (measurable_allTimeWeight W)
  have hsub : {ω | ∃ t : ℝ, ∃ z : ℂ, ‖z‖=1 ∧
      ‖unitaryEvolution (pathHamiltonian (pathPauliDisorderShell ω n)) t-
        z • finitePauliMatrix W‖ ≤ ε} ⊆
      prefixCoupling n ⁻¹' {x | (1-ε^2/2)^2 ≤ allTimeWeight n W x} := by
    rintro ω ⟨t,z,hz,hfit⟩
    have h := le_norm_coeffOverlap (chainEvolution_mem_unitary (prefixCoupling n ω) t)
      (finitePauliMatrix_mem_unitary W) hz
      (show ‖chainEvolution (prefixCoupling n ω) t-z • finitePauliMatrix W‖ ≤ ε from hfit)
    rw [coeffOverlap_pauli] at h
    exact (pow_le_pow_left₀ hκ.le h 2).trans (le_allTimeWeight W _ t)
  have hmono := measureReal_mono (μ:=pathPauliDisorderLaw) hsub
  rw [real_preimage_prefixCoupling hmeas] at hmono
  have hmarkov := mul_meas_ge_le_integral_of_nonneg
    (ae_of_all _ fun x => allTimeWeight_nonneg W x) (integrable_allTimeWeight (n:=n) W)
    ((1-ε^2/2)^2)
  have h3 : (0:ℝ) ≤ (3:ℝ)^(labelSupport W).card := by positivity
  calc
    _ ≤ (3:ℝ)^(labelSupport W).card*((1-ε^2/2)^2*(couplingLaw n).real
        {x | (1-ε^2/2)^2 ≤ allTimeWeight n W x}) := by
      rw [mul_left_comm]
      exact mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_left hmono (sq_nonneg _)) h3
    _ ≤ (3:ℝ)^(labelSupport W).card*∫ x, allTimeWeight n W x ∂couplingLaw n :=
      mul_le_mul_of_nonneg_left hmarkov h3
    _ ≤ _ := three_pow_mul_integral_allTimeWeight_le W

#print axioms card_words_met_le
#print axioms three_pow_mul_integral_allTimeWeight_le
#print axioms gaussian_all_time_word_probability_le
end
end GaloisForLFunctions.HTGeometry.UntouchedSites.ErrorLaw
