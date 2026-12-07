import GaloisForLFunctions.HTGeometry.Quantum.GaussianPath.UntouchedSites.ErrorLaw.PauliChannel
import GaloisForLFunctions.HTGeometry.Quantum.CircuitWindows.AccuracyScales.TenthPlateau.NonAbelianClawOnset

/-! # Fit probabilities of the Gaussian chain from its error law

Let π_t be the error law of the averaged dynamics at time t.

* Any fixed unitary V, circuit or not: the overlap of the Pauli coefficient
  vectors of U_t and V has disorder mean square ∑ π_t(W) |v_W|² ≤ max π_t,
  and a fit within ε up to phase forces overlap at least 1 - ε²/2. Hence
  P(U_t fits V) ≤ max π_t / (1 - ε²/2)².
* Circuits of s gates: a fit forces Pauli mass 1 - ε² on words of at most
  2s letters, hence P(U_t has a circuit of s gates at error ε) is at most
  π_t(words of at most 2s letters) / (1 - ε²). No net and no union over
  circuits enters. -/

open Matrix Finset MeasureTheory ProbabilityTheory
open scoped Matrix.Norms.L2Operator ComplexConjugate
namespace GaloisForLFunctions.HTGeometry.UntouchedSites.ErrorLaw
noncomputable section

section Words
variable {S : Type*} [Fintype S] [DecidableEq S]

theorem pauliCoeff_smul (z : ℂ) (V : SpinMatrix S) (W : S → Option (Fin 3)) :
    pauliCoeff (z • V) W=z*pauliCoeff V W := by
  simp only [pauliCoeff,map_smul,Finsupp.coe_smul,Pi.smul_apply,smul_eq_mul]

/-- Overlap of the Pauli coefficient vectors of two matrices. -/
def coeffOverlap (U V : SpinMatrix S) : ℂ := ∑ W, pauliCoeff U W*conj (pauliCoeff V W)

/-- A fit up to phase in operator norm forces a large coefficient overlap. -/
theorem le_norm_coeffOverlap {U V : SpinMatrix S} (hU : U ∈ unitary (SpinMatrix S))
    (hV : V ∈ unitary (SpinMatrix S)) {z : ℂ} (hz : ‖z‖=1) {ε : ℝ} (h : ‖U-z • V‖ ≤ ε) :
    1-ε^2/2 ≤ ‖coeffOverlap U V‖ := by
  have hsum : ∑ W, ‖pauliCoeff (U-z • V) W‖^2 ≤ ε^2 := by
    have h1 := sum_normSq_pauliCoeff (U-z • V)
    have h2 := frobSq_le_card_mul_opNorm_sq (U-z • V)
    have hcard : (Fintype.card (S → Bool):ℝ)=(2:ℝ)^Fintype.card S := by
      rw [Fintype.card_fun,Fintype.card_bool]
      push_cast
      rfl
    rw [hcard,←h1] at h2
    exact (le_of_mul_le_mul_left h2 (by positivity)).trans (pow_le_pow_left₀ (norm_nonneg _) h 2)
  have key (a b : ℂ) : ‖a-z*b‖^2=‖a‖^2+‖b‖^2-2*(conj z*(a*conj b)).re := by
    have hab : a*(conj z*conj b)=conj z*(a*conj b) := by ring
    rw [Complex.sq_norm (a-z*b),Complex.normSq_sub,←Complex.sq_norm a,←Complex.sq_norm (z*b),
      norm_mul,hz,one_mul,map_mul,hab]
  have hexp : ∑ W, ‖pauliCoeff (U-z • V) W‖^2=2-2*(conj z*coeffOverlap U V).re := by
    rw [Finset.sum_congr rfl fun W _ => by
      rw [pauliCoeff_sub,pauliCoeff_smul,key (pauliCoeff U W) (pauliCoeff V W)]]
    rw [Finset.sum_sub_distrib,Finset.sum_add_distrib,sum_normSq_pauliCoeff_unitary hU,
      sum_normSq_pauliCoeff_unitary hV,←Finset.mul_sum,←Complex.re_sum,←Finset.mul_sum]
    unfold coeffOverlap
    ring
  have hre : (conj z*coeffOverlap U V).re ≤ ‖coeffOverlap U V‖ := by
    refine (Complex.re_le_norm _).trans ?_
    rw [norm_mul,RCLike.norm_conj,hz,one_mul]
  rw [hexp] at hsum
  linarith only [hsum,hre]

theorem norm_coeffOverlap_le {U V : SpinMatrix S} (hU : U ∈ unitary (SpinMatrix S))
    (hV : V ∈ unitary (SpinMatrix S)) :
    ‖coeffOverlap U V‖ ≤ Fintype.card (S → Option (Fin 3)) := by
  unfold coeffOverlap
  refine (norm_sum_le _ _).trans ?_
  calc
    _ ≤ ∑ _W : S → Option (Fin 3), (1:ℝ) := sum_le_sum fun W _ => by
      rw [norm_mul,RCLike.norm_conj]
      exact mul_le_one₀ (norm_pauliCoeff_le_one hU W) (norm_nonneg _) (norm_pauliCoeff_le_one hV W)
    _ = _ := by rw [sum_const,card_univ,nsmul_eq_mul,mul_one]
end Words

variable {n : ℕ}

local instance : IsProbabilityMeasure pathPauliDisorderLaw := by
  unfold pathPauliDisorderLaw
  infer_instance

/-- Couplings of the first n+2 sites of the infinite disorder. -/
def prefixCoupling (n : ℕ) (ω : PathPauliDisorder) : PathLabel n → ℝ :=
  fun l => pathPauliDisorderShell ω n l

theorem chainEvolution_prefixCoupling (ω : PathPauliDisorder) (t : ℝ) :
    chainEvolution (prefixCoupling n ω) t =
      unitaryEvolution (pathHamiltonian (pathPauliDisorderShell ω n)) t := rfl

/-- The prefix couplings are independent standard Gaussians. -/
theorem real_preimage_prefixCoupling {E : Set (PathLabel n → ℝ)} (hE : MeasurableSet E) :
    pathPauliDisorderLaw.real (prefixCoupling n ⁻¹' E)=(couplingLaw n).real E :=
  congrArg ENNReal.toReal
    ((AccuracyScales.TenthPlateau.measurePreserving_pathDisorder_labels n).measure_preimage
      hE.nullMeasurableSet)

/-- Mean squared overlap of the evolution with a fixed matrix: the error law
weighted by the Pauli mass of the matrix. -/
theorem integral_normSq_coeffOverlap (t : ℝ) (V : SpinMatrix (Fin (n+2))) :
    ∫ x, ‖coeffOverlap (chainEvolution x t) V‖^2 ∂couplingLaw n =
      ∑ W, errorLaw n t W*‖pauliCoeff V W‖^2 := by
  apply Complex.ofReal_injective
  have hpt (x : PathLabel n → ℝ) : ((‖coeffOverlap (chainEvolution x t) V‖^2:ℝ):ℂ) =
      ∑ W, ∑ W', pauliCoeff (chainEvolution x t) W*conj (pauliCoeff (chainEvolution x t) W')*
        (conj (pauliCoeff V W)*pauliCoeff V W') := by
    rw [←Complex.normSq_eq_norm_sq,←Complex.mul_conj]
    unfold coeffOverlap
    rw [map_sum,Finset.sum_mul_sum]
    refine sum_congr rfl fun W _ => sum_congr rfl fun W' _ => ?_
    rw [map_mul,Complex.conj_conj]
    ring
  have hint (W W' : Fin (n+2) → Option (Fin 3)) :
      Integrable (fun x => pauliCoeff (chainEvolution x t) W*
        conj (pauliCoeff (chainEvolution x t) W')*
        (conj (pauliCoeff V W)*pauliCoeff V W')) (couplingLaw n) :=
    (integrable_coeff_mul t W W').mul_const _
  calc
    _ = ∫ x, ((‖coeffOverlap (chainEvolution x t) V‖^2:ℝ):ℂ) ∂couplingLaw n :=
      integral_complex_ofReal.symm
    _ = ∫ x, ∑ W, ∑ W', pauliCoeff (chainEvolution x t) W*
          conj (pauliCoeff (chainEvolution x t) W')*
          (conj (pauliCoeff V W)*pauliCoeff V W') ∂couplingLaw n :=
      integral_congr_ae (ae_of_all _ hpt)
    _ = ∑ W, ∑ W', (∫ x, pauliCoeff (chainEvolution x t) W*
          conj (pauliCoeff (chainEvolution x t) W') ∂couplingLaw n)*
          (conj (pauliCoeff V W)*pauliCoeff V W') := by
      rw [integral_finsetSum _ fun W _ => integrable_finsetSum _ fun W' _ => hint W W']
      refine sum_congr rfl fun W _ => ?_
      rw [integral_finsetSum _ fun W' _ => hint W W']
      exact sum_congr rfl fun W' _ => integral_mul_const _ _
    _ = ∑ W, (errorLaw n t W:ℂ)*((‖pauliCoeff V W‖^2:ℝ):ℂ) := by
      refine sum_congr rfl fun W _ => ?_
      rw [Finset.sum_eq_single W]
      · rw [integral_coeff_mul_conj,if_pos rfl,mul_comm (conj (pauliCoeff V W)),Complex.mul_conj,
          Complex.normSq_eq_norm_sq]
      · intro W' _ hne
        rw [integral_coeff_mul_conj,if_neg (Ne.symm hne),zero_mul]
      · intro h
        exact absurd (Finset.mem_univ W) h
    _ = _ := by
      rw [Complex.ofReal_sum]
      exact sum_congr rfl fun W _ => (Complex.ofReal_mul _ _).symm

theorem continuous_coeffOverlap (t : ℝ) (V : SpinMatrix (Fin (n+2))) :
    Continuous fun x : PathLabel n → ℝ => coeffOverlap (chainEvolution x t) V := by
  unfold coeffOverlap
  exact continuous_finsetSum _ fun W _ => (continuous_pauliCoeff_chain t W).mul continuous_const

/-- Any prescribed unitary, circuit or not, is fitted with probability at
most the largest weight of the error law over (1 - ε²/2)². -/
theorem fit_level_le (t : ℝ) {V : SpinMatrix (Fin (n+2))}
    (hV : V ∈ unitary (SpinMatrix (Fin (n+2)))) {B : ℝ} (hB : ∀ W, errorLaw n t W ≤ B) (κ : ℝ) :
    κ^2*(couplingLaw n).real {x | κ^2 ≤ ‖coeffOverlap (chainEvolution x t) V‖^2} ≤ B := by
  have hc := continuous_coeffOverlap (n:=n) t V
  have hint : Integrable (fun x => ‖coeffOverlap (chainEvolution x t) V‖^2) (couplingLaw n) := by
    refine Integrable.of_bound (hc.norm.pow 2).aestronglyMeasurable
      ((Fintype.card (Fin (n+2) → Option (Fin 3)):ℝ)^2) (ae_of_all _ fun x => ?_)
    rw [Real.norm_eq_abs,abs_of_nonneg (by positivity)]
    exact pow_le_pow_left₀ (norm_nonneg _)
      (norm_coeffOverlap_le (chainEvolution_mem_unitary x t) hV) 2
  refine (mul_meas_ge_le_integral_of_nonneg (ae_of_all _ fun x => sq_nonneg _) hint (κ^2)).trans ?_
  rw [integral_normSq_coeffOverlap]
  calc
    _ ≤ ∑ W, B*‖pauliCoeff V W‖^2 := sum_le_sum fun W _ =>
      mul_le_mul_of_nonneg_right (hB W) (by positivity)
    _ = B := by rw [←Finset.mul_sum,sum_normSq_pauliCoeff_unitary hV,mul_one]

/-- Probability of fitting a prescribed unitary on the infinite Gaussian chain. -/
theorem gaussian_fit_probability_le (n : ℕ) (t : ℝ) {V : SpinMatrix (Fin (n+2))}
    (hV : V ∈ unitary (SpinMatrix (Fin (n+2)))) {ε B : ℝ} (hε : ε^2<2)
    (hB : ∀ W, errorLaw n t W ≤ B) :
    (1-ε^2/2)^2*pathPauliDisorderLaw.real {ω | ∃ z : ℂ, ‖z‖=1 ∧
      ‖unitaryEvolution (pathHamiltonian (pathPauliDisorderShell ω n)) t-z • V‖ ≤ ε} ≤ B := by
  have hκ : 0<1-ε^2/2 := by linarith only [hε]
  have hmeas : MeasurableSet
      {x : PathLabel n → ℝ | (1-ε^2/2)^2 ≤ ‖coeffOverlap (chainEvolution x t) V‖^2} :=
    measurableSet_le measurable_const ((continuous_coeffOverlap t V).norm.pow 2).measurable
  have hsub : {ω | ∃ z : ℂ, ‖z‖=1 ∧
      ‖unitaryEvolution (pathHamiltonian (pathPauliDisorderShell ω n)) t-z • V‖ ≤ ε} ⊆
      prefixCoupling n ⁻¹'
        {x | (1-ε^2/2)^2 ≤ ‖coeffOverlap (chainEvolution x t) V‖^2} := by
    rintro ω ⟨z,hz,hfit⟩
    have h := le_norm_coeffOverlap (chainEvolution_mem_unitary (prefixCoupling n ω) t) hV hz
      (show ‖chainEvolution (prefixCoupling n ω) t-z • V‖ ≤ ε from hfit)
    exact pow_le_pow_left₀ hκ.le h 2
  have hmono := measureReal_mono (μ:=pathPauliDisorderLaw) hsub
  rw [real_preimage_prefixCoupling hmeas] at hmono
  exact (mul_le_mul_of_nonneg_left hmono (sq_nonneg _)).trans (fit_level_le t hV hB _)

theorem continuous_sizeMass (t : ℝ) (m : ℕ) :
    Continuous fun x : PathLabel n → ℝ => sizeMass m (chainEvolution x t) := by
  unfold sizeMass
  exact continuous_finsetSum _ fun W _ => (continuous_pauliCoeff_chain t W).norm.pow 2

/-- Mean Pauli mass of the evolution on words of at most m letters. -/
theorem integral_sizeMass (t : ℝ) (m : ℕ) :
    ∫ x, sizeMass m (chainEvolution x t) ∂couplingLaw n =
      ∑ W : Fin (n+2) → Option (Fin 3) with (labelSupport W).card ≤ m, errorLaw n t W := by
  unfold sizeMass errorLaw
  exact integral_finsetSum _ fun W _ => integrable_normSq_coeff t W

/-- Circuits of s gates: the fit probability is at most the weight of the
error law on words of at most 2s letters, over 1 - ε². -/
theorem gaussian_cheap_probability_le (n s : ℕ) (t ε : ℝ) :
    (1-ε^2)*pathPauliDisorderLaw.real {ω | HasProjectiveCircuitApproximation (n+2) ε s
      (unitaryEvolution (pathHamiltonian (pathPauliDisorderShell ω n)) t)} ≤
      ∑ W : Fin (n+2) → Option (Fin 3) with (labelSupport W).card ≤ 2*s, errorLaw n t W := by
  have hpos : 0 ≤ ∑ W : Fin (n+2) → Option (Fin 3) with (labelSupport W).card ≤ 2*s,
      errorLaw n t W := sum_nonneg fun W _ => errorLaw_nonneg t W
  by_cases hε : 0 ≤ 1-ε^2
  · have hc := continuous_sizeMass (n:=n) t (2*s)
    have hmeas : MeasurableSet
        {x : PathLabel n → ℝ | 1-ε^2 ≤ sizeMass (2*s) (chainEvolution x t)} :=
      measurableSet_le measurable_const hc.measurable
    have hsub : {ω | HasProjectiveCircuitApproximation (n+2) ε s
        (unitaryEvolution (pathHamiltonian (pathPauliDisorderShell ω n)) t)} ⊆
        prefixCoupling n ⁻¹' {x | 1-ε^2 ≤ sizeMass (2*s) (chainEvolution x t)} := fun ω hω =>
      sizeMass_ge_of_approximation (chainEvolution_mem_unitary (prefixCoupling n ω) t)
        (show HasProjectiveCircuitApproximation (n+2) ε s (chainEvolution (prefixCoupling n ω) t)
          from hω)
    have hmono := measureReal_mono (μ:=pathPauliDisorderLaw) hsub
    rw [real_preimage_prefixCoupling hmeas] at hmono
    have hint : Integrable (fun x => sizeMass (2*s) (chainEvolution x t)) (couplingLaw n) := by
      unfold sizeMass
      exact integrable_finsetSum _ fun W _ => integrable_normSq_coeff t W
    have hmarkov := mul_meas_ge_le_integral_of_nonneg (μ:=couplingLaw n)
      (ae_of_all _ fun x => show 0 ≤ sizeMass (2*s) (chainEvolution x t) from
        sum_nonneg fun _ _ => by positivity) hint (1-ε^2)
    rw [integral_sizeMass] at hmarkov
    exact (mul_le_mul_of_nonneg_left hmono hε).trans hmarkov
  · exact (mul_nonpos_of_nonpos_of_nonneg (le_of_not_ge hε) measureReal_nonneg).trans hpos

#print axioms gaussian_fit_probability_le
#print axioms gaussian_cheap_probability_le
end
end GaloisForLFunctions.HTGeometry.UntouchedSites.ErrorLaw
