import GaloisForLFunctions.HTGeometry.Quantum.GaussianPath.SpectralJets.IsospectralFrames.GaussianRank
import GaloisForLFunctions.HTGeometry.Quantum.GaussianPath.SpectralJets.Detuning.FiniteModes

/-! # The cleared matrix in sorted spectral coordinates -/

open Matrix MvPolynomial
namespace GaloisForLFunctions.HTGeometry.SpectralJets.PrunedSpectrum
noncomputable section
open IsospectralFrames
variable {K L : ℕ} {w : Rows K} {x : Coordinates K → ℝ}

def response (w : Rows K) (x : Coordinates K → ℝ) :=
  (matrix w x).map Complex.ofRealHom

def scale (L : ℕ) (x : Coordinates K → ℝ) (j : Fin (2^K)) : ℂ :=
  sortedEval (chainPauliFin_isHermitian K) (MvPolynomial.pderiv none (pathCharacteristic K)) x j ^ (2*L)

/-- One common column factor clears every derivative order in that column. -/
theorem response_scale (hw : ∀ i v, v ∈ w i → v.length ≤ L)
    (hx : x ∈ simpleEnsembleLocus (chainPauliFin_isHermitian K)) (i j : Fin (2^K)) :
    response w x i j * scale L x j =
      sortedEval (chainPauliFin_isHermitian K) (jetRow (pathCharacteristic K) L (w i)) x j := by
  let y := fun o : Option (Coordinates K) => o.elim (levels K x j : ℂ) (realEmbed x)
  let p := pathCharacteristic K
  let d := eval y (MvPolynomial.pderiv none p)
  obtain ⟨hd,hv⟩ := sorted_root_differentials (integralGenerators K) GaussianInt.toComplex
    (chainPauliFin K) (funext (generators_map K)) (chainPauliFin_isHermitian K) x hx j
  change d ≠ 0 at hd
  simp only [response,matrix,Matrix.map_apply,Matrix.of_apply]
  cases h : w i with
  | none =>
    simp only [Option.elim_none,map_one,one_mul,scale,jetRow,sortedEval,map_pow]
  | some v =>
    have hlen : v.length ≤ L := hw i v h
    have hr : (realMixed v (fun t => levels K t j) x : ℂ) =
        eval y (numerator p v) / d^(2*v.length) := (hv v).2
    change (realMixed v (fun t => levels K t j) x : ℂ) * d^(2*L) =
      eval y ((MvPolynomial.pderiv none p)^(2*(L-v.length))*numerator p v)
    rw [hr,map_mul,map_pow,show 2*L = 2*v.length + 2*(L-v.length) by omega,pow_add,
      ←mul_assoc,div_mul_cancel₀ _ (pow_ne_zero _ hd),mul_comm]

/-- The trace Gram computes the squared determinant without a label sum. -/
theorem detector_value (hw : ∀ i v, v ∈ w i → v.length ≤ L)
    (hx : x ∈ simpleEnsembleLocus (chainPauliFin_isHermitian K)) :
    eval₂Hom GaussianInt.toComplex (realEmbed x) (pathDetector K L w) =
      ((response w x).det * ∏ j, scale L x j)^2 := by
  let P := integralGenerators K
  let φ := GaussianInt.toComplex
  let H := isHermitian_spectralEnsembleMatrix (chainPauliFin_isHermitian K) x
  let E := fun j => (levels K x j : ℂ)
  have htr (n : ℕ) : eval₂Hom φ (realEmbed x) ((pencil P)^n).trace = ∑ j, E j^n := by
    rw [← trace_mapMatrix,map_pow,eval_pencil]
    simp only [P,φ,generators_map]
    exact (trace_pow_eq_sum_eigenvalues_pow H n).trans
        (Equiv.sum_comp (Tuple.sort H.eigenvalues) (fun j => (H.eigenvalues j : ℂ)^n)).symm
  rw [pathDetector,jetGram,eval_gram _ φ (realEmbed x) E htr,← Matrix.det_diagonal,← Matrix.det_mul]
  congr 2
  ext i j
  rw [Matrix.mul_diagonal,response_scale hw hx]
  simp only [Matrix.of_apply,sortedEval,← eval_map,jetRow_map]
  rfl

/-- A balanced mode annihilates the constant row. A positive response
therefore occurs in one of the mixed derivatives. -/
theorem row_response (hx : x ∈ simpleEnsembleLocus (chainPauliFin_isHermitian K))
    {m : Fin (2^K) → ℤ} (hb : ∑ j, m j = 0) {a : ℝ} (ha : 0 < a)
    (i : Fin (2^K)) (hi : a ≤ ‖∑ j, response w x i j * (m j : ℂ)‖) :
    ∃ v, w i = some v ∧ a ≤ |sortedMode (chainPauliFin_isHermitian K)
      (pathCharacteristic K) (fun j => (m j : ℝ)) v x| := by
  simp only [response,matrix,Matrix.map_apply,Matrix.of_apply] at hi
  cases h : w i with
  | none =>
    simp only [h,Option.elim_none,map_one,one_mul,← Int.cast_sum,hb,Int.cast_zero,norm_zero] at hi
    exact (ha.not_ge hi).elim
  | some v =>
    refine ⟨v,rfl,?_⟩
    rw [pathCharacteristic,sortedMode_eq_real_sum (integralGenerators K) GaussianInt.toComplex
      (funext (generators_map K)) _ _ _ hx,← Real.norm_eq_abs,← Complex.norm_real,Complex.ofReal_sum]
    simpa only [h,Option.elim_some,Complex.ofRealHom_eq_coe,Complex.ofReal_mul,
      Complex.ofReal_intCast,levels,mul_comm] using hi

#print axioms detector_value
end
end GaloisForLFunctions.HTGeometry.SpectralJets.PrunedSpectrum
