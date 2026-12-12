import GaloisForLFunctions.HTGeometry.Quantum.GaussianPath.SpectralJets.MomentResponse.Witness
import GaloisForLFunctions.HTGeometry.CauchyBinet

/-! # Short odd-moment detectors at every order

Any initial segment of the rows of an invertible moment matrix is
independent. Select its columns once at the commuting witness, before
introducing any disorder. -/

open Matrix Finset MvPolynomial ProbabilityTheory MeasureTheory
namespace GaloisForLFunctions.HTGeometry.SpectralJets.MomentResponse.Exponential
open private onsite response_onsite from GaloisForLFunctions.HTGeometry.Quantum.GaussianPath.SpectralJets.MomentResponse.Witness
noncomputable section
variable {n d : ℕ}

private theorem first_rows {K : ℕ} (A : Matrix (Fin K) (Fin K) ℂ) (ha : A.det ≠ 0)
    (hd : d ≤ K) : ∃ f : Fin d → Fin K, (A.submatrix (Fin.castLE hd) f).det ≠ 0 := by
  let e := Fin.castLE hd
  have hu : IsUnit (Aᵀ).det := isUnit_iff_ne_zero.mpr (by rwa [det_transpose])
  have he : ((Aᵀ)⁻¹).submatrix e id * (Aᵀ).submatrix id e = (1 : Matrix (Fin d) (Fin d) ℂ) := by
    rw [←Matrix.submatrix_mul _ _ _ _ _ Function.bijective_id,nonsing_inv_mul _ hu]
    exact Matrix.submatrix_one e (Fin.castLE_injective hd)
  have hn : (((Aᵀ)⁻¹).submatrix e id * (Aᵀ).submatrix id e).det ≠ 0 := by
    rw [he,det_one]
    exact one_ne_zero
  rw [det_mul_eq_sum_fun] at hn
  obtain ⟨f,_,hf⟩ := exists_ne_zero_of_sum_ne_zero hn
  refine ⟨f,?_⟩
  rw [←det_transpose]
  exact right_ne_zero_of_mul hf

def short (n : ℕ) (j : Fin d → Fin (n+2)) (x : Coordinates (n+2) → ℝ) :=
  block (spectralEnsembleMatrix (chainPauliFin (n+2)) x) (fun i => chainPauliFin (n+2) (axis n (j i)))

private theorem example_minor (hd : d ≤ n+2) :
    ∃ (j : Fin d → Fin (n+2)) (x : Coordinates (n+2) → ℝ), (short n j x).det ≠ 0 := by
  obtain ⟨z,hz⟩ := odd_witness (n+2)
  let x := onsite (n:=n) z ∘ pathCoeffEquiv n
  have hn : (response n x).det ≠ 0 := by
    unfold x
    rw [response_onsite,←RingHom.map_det]
    exact fun h => hz (Complex.ofReal_injective (show ((oddBlock z).det:ℂ) = ((0:ℝ):ℂ) from h.trans (by simp)))
  obtain ⟨j,hj⟩ := first_rows _ hn hd
  exact ⟨j,x,hj⟩

def largeAt (n : ℕ) (j : Fin d → Fin (n+2)) (x : Coordinates (n+2) → ℝ) : Prop :=
  (1/((n+2:ℕ):ℝ)^4)^(d^2) ≤ ‖(short n j x).det‖

theorem minor_price (hd : d ≤ n+2) :
    ∃ j : Fin d → Fin (n+2), (Measure.pi fun _ : Coordinates (n+2) => gaussianReal 0 1)
      {x | ¬largeAt n j x} ≤ ENNReal.ofReal (2*(1/((n+2:ℕ):ℝ)^2)) := by
  obtain ⟨j,x,hx⟩ := example_minor hd
  refine ⟨j,?_⟩
  let P := detector (integralGenerators (n+2)) (axis n ∘ j)
  have he (y : Coordinates (n+2) → ℝ) :
      eval₂Hom GaussianInt.toComplex (realEmbed y) P = (short n j y).det := by
    unfold P
    rw [detector_eval]
    simp only [generators_map]
    rfl
  have hn : map GaussianInt.toComplex P ≠ 0 := by
    intro h
    have hh := congrArg (eval (realEmbed x)) h
    rw [eval_map,map_zero] at hh
    exact hx ((he x).symm.trans hh)
  let K : ℝ := (n+2:ℕ)
  have hK : 1 ≤ K := by unfold K; exact_mod_cast (show 1 ≤ n+2 by omega)
  have hp : 0 < K := zero_lt_one.trans_le hK
  have hr : 1/K^4 ≤ 1 := div_le_self zero_le_one (one_le_pow₀ hK)
  apply le_trans _ ((gaussianInt_sublevel_of_degree_le P (d^2) (detector_degree ..)
    hn (by positivity) hr).trans ?_)
  · apply measure_mono
    intro y hy
    change ‖eval₂Hom GaussianInt.toComplex (realEmbed y) P‖ < _
    rw [he]
    exact lt_of_not_ge hy
  · apply ENNReal.ofReal_le_ofReal
    rw [Nat.cast_pow]
    calc
      _ ≤ 2*K^2*(1/K^4) := by
        have : (d:ℝ) ≤ K := by unfold K; exact_mod_cast hd
        gcongr
      _ = 2*(1/K^2) := by field_simp

#print axioms minor_price
end
end GaloisForLFunctions.HTGeometry.SpectralJets.MomentResponse.Exponential
