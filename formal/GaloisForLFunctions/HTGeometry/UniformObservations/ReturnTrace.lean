import GaloisForLFunctions.HTGeometry.UniformObservations.AmplitudeCoordinates
import Mathlib.LinearAlgebra.Matrix.Trace

/-!
# Trace formula and four-phase polarization

For a coherent response the scalar is the trace of the square of
either endpoint matrix. Combining the four relative phases cancels
the unbalanced terms and leaves one pairing at each endpoint.
-/

open Finset Matrix Complex
open scoped Classical ComplexConjugate
noncomputable section

namespace GaloisForLFunctions.HTGeometry.UniformObservations.Exclusion.Polar

variable {X Y : Type*} [Fintype X] [Fintype Y]

def squareTrace (P : Matrix X X ℂ) := (P * P).trace

def moment (A : Matrix X Y ℂ) := squareTrace (A * Aᴴ)

def endpoints (A B : Matrix X Y ℂ) :=
  ((A * Aᴴ) * (B * Bᴴ)).trace + ((Aᴴ * A) * (Bᴴ * B)).trace

theorem plus (P Q : Matrix X X ℂ) :
    squareTrace (P+Q) = squareTrace P + squareTrace Q + 2 * (P*Q).trace := by
  simp only [squareTrace,Matrix.add_mul,Matrix.mul_add,trace_add]
  rw [trace_mul_comm Q P]
  ring

theorem minus (P Q : Matrix X X ℂ) :
    squareTrace (P-Q) = squareTrace P + squareTrace Q - 2 * (P*Q).trace := by
  simp only [squareTrace,Matrix.sub_mul,Matrix.mul_sub,trace_sub]
  rw [trace_mul_comm Q P]
  ring

theorem imaginary_square (P : Matrix X X ℂ) : squareTrace (I • P) = -squareTrace P := by
  rw [squareTrace,Matrix.smul_mul,Matrix.mul_smul,smul_smul,I_mul_I,neg_one_smul,trace_neg]
  rfl

theorem real_pair (A B : Matrix X Y ℂ) :
    moment (A+B) + moment (A-B) =
      2 * (squareTrace (A*Aᴴ + B*Bᴴ) + squareTrace (A*Bᴴ + B*Aᴴ)) := by
  have f : (A+B)*(A+B)ᴴ = A*Aᴴ + B*Bᴴ + (A*Bᴴ + B*Aᴴ) := by
    simp only [conjTranspose_add,Matrix.add_mul,Matrix.mul_add]
    abel
  have g : (A-B)*(A-B)ᴴ = A*Aᴴ + B*Bᴴ - (A*Bᴴ + B*Aᴴ) := by
    simp only [conjTranspose_sub,Matrix.sub_mul,Matrix.mul_sub]
    abel
  rw [moment,moment,f,g,plus,minus]
  ring

theorem imag_pair (A B : Matrix X Y ℂ) :
    moment (A+I • B) + moment (A-I • B) =
      2 * (squareTrace (A*Aᴴ + B*Bᴴ) - squareTrace (B*Aᴴ - A*Bᴴ)) := by
  have d : (I • B)*(I • B)ᴴ = B*Bᴴ := by
    rw [conjTranspose_smul,Complex.star_def,conj_I,Matrix.smul_mul,Matrix.mul_smul,
      smul_smul,mul_neg,I_mul_I,neg_neg,one_smul]
  have e : A*(I • B)ᴴ + (I • B)*Aᴴ = I • (B*Aᴴ - A*Bᴴ) := by
    rw [conjTranspose_smul,Complex.star_def,conj_I,Matrix.mul_smul,Matrix.smul_mul,
      neg_smul,smul_sub,sub_eq_add_neg,add_comm]
  rw [real_pair,d,e,imaginary_square,← sub_eq_add_neg]

theorem four_phase (A B : Matrix X Y ℂ) :
    (moment (A+B) + moment (A-B) + moment (A+I • B) + moment (A-I • B)
      - 4 * moment A - 4 * moment B) / 8 = endpoints A B := by
  have eq : ((A*Bᴴ)*(B*Aᴴ)).trace = ((Aᴴ*A)*(Bᴴ*B)).trace := by
    rw [← Matrix.mul_assoc,trace_mul_comm _ Aᴴ]
    simp only [Matrix.mul_assoc]
  rw [real_pair,add_assoc _ (moment (A+I • B)),imag_pair,plus,plus,minus,
    trace_mul_comm (B*Aᴴ) (A*Bᴴ),eq]
  unfold moment endpoints
  ring

variable {E : Type*} [Fintype E] {N : Set (Set E)} {m : E → E → E}

theorem as_trace (h : Binary.Responds N m) (z : E → ℂ) :
    returned N z = moment (h.matrix z) := by
  calc
    returned N z = (h.matrix (echo N z) * (h.matrix z)ᴴ).trace := by
      rw [returned,trace]
      simp only [diag_apply,Matrix.mul_apply,conjTranspose_apply,Complex.star_def]
      rw [← Fintype.sum_prod_type (fun p : h.roles.L × h.roles.R =>
        h.matrix (echo N z) p.1 p.2 * conj (h.matrix z p.1 p.2))]
      exact Fintype.sum_equiv h.chart _ _ (fun x => by
        rw [h.chart_eq,h.matrix_at,h.matrix_at])
    _ = moment (h.matrix z) := by
      rw [h.echo_matrix,cube,triple,moment,squareTrace,Matrix.mul_assoc _ (h.matrix z) (h.matrix z)ᴴ]

#print axioms real_pair
#print axioms imag_pair
#print axioms four_phase
#print axioms as_trace

end GaloisForLFunctions.HTGeometry.UniformObservations.Exclusion.Polar
