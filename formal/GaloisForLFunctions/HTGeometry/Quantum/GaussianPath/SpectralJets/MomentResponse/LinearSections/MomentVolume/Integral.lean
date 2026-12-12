import GaloisForLFunctions.HTGeometry.Quantum.GaussianPath.SpectralJets.MomentResponse.Exponential.Minor
import GaloisForLFunctions.HTGeometry.PauliCommutatorCoefficient
import GaloisForLFunctions.HTGeometry.GaussianIntegerPauliModel
import GaloisForLFunctions.HTGeometry.TracelessPauliIdentityCoordinate

/-! # Integral coefficients after dividing by the register dimension

Multiplication by a Pauli word keeps one label and a Gaussian unit.
Returning to the identity is the only way to contribute to the trace,
and it cancels the full denominator before applying any sublevel bound. -/

open Matrix MvPolynomial Finset MeasureTheory ProbabilityTheory
namespace GaloisForLFunctions.HTGeometry.SpectralJets.MomentResponse.LinearSections.MomentVolume
noncomputable section
variable {K n d : ℕ}

abbrev Word (K : ℕ) := Fin K → Option (Fin 3)

private theorem phase_entry (a b : Option (Fin 3)) :
    ∃ z, GaussianInt.toComplex z = optPhase a b := by
  have h : GaussianInt.toComplex ⟨0,1⟩ = Complex.I := by
    simp [GaussianInt.toComplex_def']
  rcases a with _|a
  · exact ⟨1,map_one _⟩
  rcases b with _|b
  · exact ⟨1,map_one _⟩
  rw [optPhase]
  split
  · exact ⟨1,map_one _⟩
  split
  · exact ⟨_,h⟩
  exact ⟨-(⟨0,1⟩ : GaussianInt),by rw [map_neg,h]⟩

private def phase (a b : Word K) : GaussianInt :=
  ∏ i, (phase_entry (a i) (b i)).choose

private theorem phase_eq (a b : Word K) :
    GaussianInt.toComplex (phase a b) = optPhaseProd a b := by
  rw [phase,map_prod]
  exact prod_congr rfl fun i _ => (phase_entry (a i) (b i)).choose_spec

private def basisWord (i : Coordinates K) : Word K :=
  ((Fintype.equivFin (ChainLabel K)).symm i).val

def term (b : Word K) := Matrix.reindex (qubitConfigFin K) (qubitConfigFin K) (finitePauliMatrix b)

private theorem term_mul (i : Coordinates K) (b : Word K) :
    chainPauliFin K i * term b =
      optPhaseProd (basisWord i) b • term (optMulLabel (basisWord i) b) := by
  let e := Matrix.reindexAlgEquiv ℂ ℂ (qubitConfigFin K)
  change e (finitePauliMatrix (basisWord i)) * e (finitePauliMatrix b) = _ • e _
  rw [←map_mul,finitePauliMatrix_mul',map_smul]

private theorem term_trace (b : Word K) :
    (term b).trace = (2:ℂ)^K * (if b = fun _ => none then 1 else 0) := by
  have he : (term b).trace = (finitePauliMatrix b).trace := by
    unfold term trace
    exact Fintype.sum_equiv (qubitConfigFin K).symm _ _ (fun _ => rfl)
  rw [he]
  have h1 : finitePauliMatrix (fun _ : Fin K => none) = 1 := by
    ext x y
    exact finitePauliMatrix_pauliIdentityLabel x y
  have ht := trace_pauli_mul b (fun _ => none)
  rw [h1,mul_one,Fintype.card_fin] at ht
  rw [ht]
  split <;> simp

/-- Coefficient of the identity in H^r P. -/
def normalized (K : ℕ) : ℕ → Word K → MvPolynomial (Coordinates K) GaussianInt
  | 0, b => if b = fun _ => none then 1 else 0
  | r+1, b => ∑ i, X i * C (phase (basisWord i) b) * normalized K r (optMulLabel (basisWord i) b)

theorem normalized_degree (r : ℕ) (b : Word K) :
    (normalized K r b).totalDegree ≤ r := by
  induction r generalizing b with
  | zero => rw [normalized]; split <;> simp
  | succ r ih =>
    rw [normalized]
    apply totalDegree_finsetSum_le
    intro i _
    apply (totalDegree_mul ..).trans
    rw [Nat.add_comm r]
    apply Nat.add_le_add _ (ih _)
    apply (totalDegree_mul ..).trans
    rw [totalDegree_X,totalDegree_C,add_zero]

theorem normalized_eval (x : Coordinates K → ℝ) (r : ℕ) (b : Word K) :
    trace ((spectralEnsembleMatrix (chainPauliFin K) x)^r * term b) =
      (2:ℂ)^K * eval₂Hom GaussianInt.toComplex (realEmbed x) (normalized K r b) := by
  induction r generalizing b with
  | zero =>
    rw [pow_zero,one_mul,term_trace,normalized]
    split <;> simp only [map_zero,map_one]
  | succ r ih =>
    let H := spectralEnsembleMatrix (chainPauliFin K) x
    rw [pow_succ,Matrix.mul_assoc]
    change trace (H^r * ((∑ i, (x i:ℂ) • chainPauliFin K i) * term b)) = _
    rw [Matrix.sum_mul,Matrix.mul_sum,trace_sum,normalized,map_sum,Finset.mul_sum]
    apply sum_congr rfl
    intro i _
    rw [Matrix.smul_mul,term_mul,Matrix.mul_smul,Matrix.mul_smul,trace_smul,trace_smul,
      smul_eq_mul,smul_eq_mul]
    unfold H
    rw [ih,map_mul,map_mul,eval₂Hom_X',eval₂Hom_C,phase_eq]
    simp only [realEmbed]
    ring

def signedMinor (n : ℕ) (j : Fin d → Fin (n+2)) :
    Matrix (Fin d) (Fin d) (MvPolynomial (Coordinates (n+2)) GaussianInt) :=
  Matrix.of fun i k => normalized (n+2) (2*i.val+1) (basisWord (axis n (j k)))

theorem signed_degree (j : Fin d → Fin (n+2)) :
    (signedMinor n j).det.totalDegree ≤ d^2 := by
  rw [←Matrix.det_transpose,Matrix.det_apply']
  apply totalDegree_finsetSum_le
  intro e _
  rw [←map_intCast (C : GaussianInt →+* MvPolynomial (Coordinates (n+2)) GaussianInt)]
  apply (totalDegree_mul ..).trans
  rw [totalDegree_C,zero_add,←odd_degree d]
  exact (totalDegree_finsetProd ..).trans (sum_le_sum fun i _ => normalized_degree (2*i.val+1) _)

theorem signed_eval (x : Coordinates (n+2) → ℝ) (j : Fin d → Fin (n+2)) :
    (Exponential.short n j x).det =
      ((2:ℂ)^(n+2))^d * eval₂Hom GaussianInt.toComplex (realEmbed x) (signedMinor n j).det := by
  rw [RingHom.map_det]
  have h : Exponential.short n j x = (2:ℂ)^(n+2) •
      (eval₂Hom GaussianInt.toComplex (realEmbed x)).mapMatrix (signedMinor n j) := by
    ext i k
    exact normalized_eval x (2*i.val+1) (basisWord (axis n (j k)))
  rw [h,Matrix.det_smul,Fintype.card_fin]

#print axioms signed_degree
#print axioms signed_eval

end
end GaloisForLFunctions.HTGeometry.SpectralJets.MomentResponse.LinearSections.MomentVolume
