import GaloisForLFunctions.HTGeometry.Quantum.CircuitSynthesis.Roots.PauliAverages.Sampling.Empirical
import GaloisForLFunctions.HTGeometry.FiniteHorizonCStarPerturbationLaw

/-! # Unitary conjugation from an operator-norm approximation to the mean -/

open Finset Matrix
open scoped Matrix.Norms.L2Operator
namespace GaloisForLFunctions.HTGeometry.CircuitSynthesis.PauliAverages.Pulses.Mixtures.Rounding
open Sampling
noncomputable section
variable {X I : Type*} [Fintype X] [Fintype I] [DecidableEq I]
private abbrev Mat (I : Type*) := Matrix I I ℂ

private def row (A : X → Mat I) : Matrix I (X × I) ℂ := Matrix.of fun i x => A x.1 i x.2

omit [DecidableEq I] in
private theorem row_product (A B : X → Mat I) :
    row A*(row B)ᴴ=∑ x, A x*star (B x) := by
  ext i j
  simp only [Matrix.mul_apply,Matrix.conjTranspose_apply,Fintype.sum_prod_type,Matrix.sum_apply,
    Matrix.star_eq_conjTranspose,row,Matrix.of_apply]

private theorem row_square [DecidableEq X] (A : X → Mat I) :
    ‖row A‖^2=‖∑ x, A x*star (A x)‖ := by
  classical
  have h := Matrix.l2_opNorm_conjTranspose_mul_self ((row A)ᴴ)
  rw [Matrix.conjTranspose_conjTranspose,Matrix.l2_opNorm_conjTranspose,row_product] at h
  simpa only [sq] using h.symm

/-- Multiplying the block row by a unitary on its right in every block
preserves its squared norm, even if the blocks are arbitrary errors. -/
theorem conjugation_remainder (A : X → Mat I) (P : unitary (Mat I)) :
    ‖matrixMean (fun x => A x*P.val*star (A x))‖≤‖matrixMean (fun x => A x*star (A x))‖ := by
  classical
  let B (x : X) := A x*P.val
  have hcov (x) : B x*star (B x)=A x*star (A x) := by
    simp only [B,star_mul,mul_assoc,←mul_assoc P.val (star P.val),(Unitary.mem_iff.mp P.2).2,one_mul]
  have hsq : ‖row B‖^2=‖row A‖^2 := by simp only [row_square,hcov]
  have he := (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hsq
  simp only [matrixMean,norm_smul]
  apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
  change ‖∑ x, B x*star (A x)‖≤_
  rw [←row_product,←row_square A]
  exact (Matrix.l2_opNorm_mul (row B) (row A)ᴴ).trans_eq (by rw [Matrix.l2_opNorm_conjTranspose,he,sq])

variable [Nonempty X] [Nonempty I]

private theorem mean_const (A : Mat I) : matrixMean (fun _ : X => A)=A := by
  have hx : (Fintype.card X:ℝ)≠0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  simp only [matrixMean,sum_const,card_univ,←Nat.cast_smul_eq_nsmul ℝ,smul_smul,inv_mul_cancel₀ hx,one_smul]

private theorem mean_sub (A B : X → Mat I) :
    matrixMean (fun x => A x-B x)=matrixMean A-matrixMean B := by
  simp only [matrixMean,sum_sub_distrib,smul_sub]

private theorem mean_add (A B : X → Mat I) :
    matrixMean (fun x => A x+B x)=matrixMean A+matrixMean B := by
  simp only [matrixMean,sum_add_distrib,smul_add]

private theorem mean_right (A : X → Mat I) (P : Mat I) :
    matrixMean (fun x => A x*P)=matrixMean A*P := by
  simp only [matrixMean,Matrix.smul_mul,Finset.sum_mul]

private theorem mean_left (P : Mat I) (A : X → Mat I) :
    matrixMean (fun x => P*A x)=P*matrixMean A := by
  simp only [matrixMean,Matrix.mul_smul,Finset.mul_sum]

private theorem mean_star (A : X → Mat I) :
    matrixMean (fun x => star (A x))=star (matrixMean A) := by
  simp only [matrixMean,star_smul,star_trivial,star_sum]

/-- A mean e-close to a unitary induces a mean conjugation channel
within 4e of its conjugation, in every unitary probe direction. -/
theorem mean_channel (B : X → unitary (Mat I)) (W P : unitary (Mat I)) :
    ‖matrixMean (fun x => (B x).val*P.val*star (B x).val)-W.val*P.val*star W.val‖≤
      4*‖matrixMean (fun x => (B x).val)-W.val‖ := by
  let M := matrixMean (fun x => (B x).val)
  let A (x : X) := (B x).val-W.val
  let E := M-W.val
  have hmean : matrixMean A=E := (mean_sub _ _).trans (by rw [mean_const])
  have hcov (x) : A x*star (A x)= -(A x*star W.val)-W.val*star (A x) := by
    simp only [A,star_sub,mul_sub,sub_mul,(Unitary.mem_iff.mp (B x).2).2,(Unitary.mem_iff.mp W.2).2]
    abel
  have hvar : ‖matrixMean (fun x => A x*star (A x))‖≤2*‖E‖ := by
    simp_rw [hcov,←neg_mul]
    rw [mean_sub,mean_right,mean_left,mean_star]
    have hneg : matrixMean (fun x => -A x)= -matrixMean A := by simp [matrixMean]
    rw [hneg,hmean]
    apply (norm_sub_le _ _).trans
    rw [CStarRing.norm_mul_mem_unitary _ (Unitary.star_mem W.2),
      CStarRing.norm_mem_unitary_mul _ W.2,norm_neg,norm_star]
    rw [two_mul]
  have hsplit x : (B x).val*P.val*star (B x).val-W.val*P.val*star W.val=
      A x*P.val*star W.val+(W.val*P.val)*star (A x)+A x*P.val*star (A x) := by
    simp only [A,star_sub,sub_mul,mul_sub]
    abel
  have hmain : matrixMean (fun x => (B x).val*P.val*star (B x).val)-W.val*P.val*star W.val =
      E*P.val*star W.val+(W.val*P.val)*star E+matrixMean (fun x => A x*P.val*star (A x)) := by
    rw [←mean_const (X:=X) (W.val*P.val*star W.val),←mean_sub]
    simp_rw [hsplit]
    rw [mean_add,mean_add,mean_right,mean_right,mean_left,mean_star,hmean]
  rw [hmain]
  change _≤4*‖E‖
  have h₁ : ‖E*P.val*star W.val‖=‖E‖ := by
    rw [CStarRing.norm_mul_mem_unitary _ (Unitary.star_mem W.2),CStarRing.norm_mul_mem_unitary _ P.2]
  have h₂ : ‖(W.val*P.val)*star E‖=‖E‖ := by
    rw [CStarRing.norm_mem_unitary_mul _ (mul_mem W.2 P.2),norm_star]
  exact (norm_add_le _ _).trans ((add_le_add (norm_add_le _ _)
    ((conjugation_remainder A P).trans hvar)).trans_eq (by rw [h₁,h₂]; ring))

#print axioms mean_channel
end
end GaloisForLFunctions.HTGeometry.CircuitSynthesis.PauliAverages.Pulses.Mixtures.Rounding
