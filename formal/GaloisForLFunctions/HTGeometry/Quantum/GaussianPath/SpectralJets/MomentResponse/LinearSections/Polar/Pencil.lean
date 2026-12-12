import GaloisForLFunctions.HTGeometry.Quantum.GaussianPath.SpectralJets.MomentResponse.Selection
import GaloisForLFunctions.HTGeometry.Quantum.GaussianPath.SpectralJets.MomentResponse.LinearSections.Disorder.Power
import GaloisForLFunctions.HTGeometry.OrdinaryTwoLocalGaussianHarmonicChoiGrowthLaw

/-! # Complex growth of the physical detector

The odd row degrees add to K². The two costs outside these
powers are the trace dimension and the number of permutations.
Their product is at most 4^(K²). -/

open Finset
namespace GaloisForLFunctions.HTGeometry.SpectralJets.MomentResponse.LinearSections.Polar
noncomputable section
open Matrix Disorder
open scoped Matrix.Norms.L2Operator
open OrdinaryTwoLocalGaussianHarmonicChoiGrowthLaw
open private generator_norm from GaloisForLFunctions.HTGeometry.Quantum.GaussianPath.SpectralJets.MomentResponse.Selection
variable {n : ℕ}

def test (n : ℕ) : MvPolynomial (Coordinates (n+2)) ℂ :=
  detector (chainPauliFin (n+2)) (axis n)

theorem test_degree (n : ℕ) : (test n).totalDegree ≤ (n+2)^2 := detector_degree ..

def complexField (n : ℕ) (z : Coordinates (n+2) → ℂ) := ∑ i, z i • chainPauliFin (n+2) i

theorem test_eval (z : Coordinates (n+2) → ℂ) :
    MvPolynomial.eval z (test n) =
      (block (complexField n z) (fun j => chainPauliFin (n+2) (axis n j))).det := by
  have h := detector_eval (chainPauliFin (n+2)) (axis n) (RingHom.id ℂ) z
  have he (i) : (chainPauliFin (n+2) i).map (RingHom.id ℂ) = chainPauliFin (n+2) i := rfl
  simp_rw [he] at h
  exact h

theorem output (v : Coordinates (n+2) → ℝ) :
    MvPolynomial.eval (fun i => (v i:ℂ)) (test n) = (response n v).det := test_eval _

private theorem scale_pow {D : ℕ} (z : ℂ) (A : Matrix (Fin D) (Fin D) ℂ) (k : ℕ) :
    (z • A)^k = z^k • A^k := by
  induction k with
  | zero => rw [pow_zero,pow_zero,pow_zero,one_smul]
  | succ k ih =>
    rw [pow_succ,ih,smul_mul_assoc,mul_smul_comm,smul_smul,pow_succ,pow_succ]

theorem test_homogeneous (z : Coordinates (n+2) → ℂ) (w : ℂ) :
    MvPolynomial.eval (fun i => w*z i) (test n) = w^((n+2)^2)*MvPolynomial.eval z (test n) := by
  have hs : complexField n (fun i => w*z i) = w • complexField n z := by
    simp only [complexField,Finset.smul_sum,smul_smul]
  rw [test_eval,test_eval,hs]
  let A := block (complexField n z) (fun j => chainPauliFin (n+2) (axis n j))
  have he : block (w • complexField n z) (fun j => chainPauliFin (n+2) (axis n j)) =
      Matrix.of (fun i j => w^(2*i.val+1) * A i j) := by
    ext i j
    simp only [A,block,Matrix.of_apply,scale_pow,smul_mul_assoc,Matrix.trace_smul,smul_eq_mul]
  rw [he,Matrix.det_mul_column,Finset.prod_pow_eq_pow_sum,odd_degree]

theorem field_bound (z : Coordinates (n+2) → ℂ) :
    ‖complexField n z‖ ≤ ∑ i, ‖z i‖ := by
  apply (norm_sum_le ..).trans
  refine sum_le_sum fun i _ => ?_
  rw [norm_smul,generator_norm,mul_one]

private theorem charge {D K : ℕ} [NeZero D] (H : Matrix (Fin D) (Fin D) ℂ)
    (A : Fin K → Matrix (Fin D) (Fin D) ℂ) (ha : ∀ i, ‖A i‖ = 1) :
    ‖(block H A).det‖ ≤ (K.factorial:ℝ) * ((D:ℝ)^K*‖H‖^(K^2)) := by
  have he (i j : Fin K) : ‖block H A i j‖ ≤ (D:ℝ)*‖H‖^(2*i.val+1) := by
    rw [block,Matrix.of_apply]
    apply (norm_trace_le_card_mul_l2_opNorm _).trans
    rw [Fintype.card_fin]
    apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg D)
    apply (norm_mul_le ..).trans
    rw [ha,mul_one]
    exact norm_pow_le ..
  rw [←Matrix.det_transpose,Matrix.det_apply']
  apply (norm_sum_le ..).trans
  apply le_trans (b:=∑ _ : Equiv.Perm (Fin K), (D:ℝ)^K*‖H‖^(K^2))
  · refine sum_le_sum fun σ _ => ?_
    have h₁ : ‖((Equiv.Perm.sign σ:ℤ):ℂ)‖ = 1 := by
      rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h|h <;> simp [h]
    rw [norm_mul,h₁,one_mul,norm_prod]
    change (∏ i, ‖block H A i (σ i)‖) ≤ _
    apply (prod_le_prod (fun _ _ => norm_nonneg _) fun i _ => he i (σ i)).trans_eq
    rw [prod_mul_distrib,prod_pow_eq_pow_sum,prod_const,card_univ,Fintype.card_fin,odd_degree]
  · rw [sum_const,card_univ,Fintype.card_perm,Fintype.card_fin,nsmul_eq_mul]

private theorem overhead (K : ℕ) :
    (K.factorial:ℝ) * (((2^K:ℕ):ℝ)^K) ≤ 4^(K^2) := by
  have h : (K.factorial:ℝ) ≤ ((2^K:ℕ):ℝ)^K := by
    exact_mod_cast ((Nat.factorial_le_pow K).trans
      (Nat.pow_le_pow_left Nat.lt_two_pow_self.le K))
  apply (mul_le_mul_of_nonneg_right h (by positivity)).trans_eq
  rw [Nat.cast_pow,Nat.cast_ofNat,←pow_mul,←sq K,←mul_pow]
  norm_num

theorem test_bounded (n : ℕ) : bounded (test n) (n+2) 40000 := by
  intro z hz
  rw [test_eval]
  apply (charge _ _ (fun _ => generator_norm ..)).trans
  rw [←mul_assoc]
  apply (mul_le_mul (overhead _) (pow_le_pow_left₀ (norm_nonneg _)
    ((field_bound z).trans hz) _) (by positivity) (by positivity)).trans_eq
  rw [←mul_pow,←mul_assoc,show (4:ℝ)*10000=40000 by norm_num]

#print axioms test_homogeneous
#print axioms test_bounded

end
end GaloisForLFunctions.HTGeometry.SpectralJets.MomentResponse.LinearSections.Polar
