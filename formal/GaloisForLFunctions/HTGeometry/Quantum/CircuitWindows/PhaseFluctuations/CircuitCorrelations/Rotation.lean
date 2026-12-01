import GaloisForLFunctions.HTGeometry.Quantum.CircuitSynthesis.Roots.PauliAverages.Sampling.Empirical

/-! # The common first-order rotation of phase correlations -/

open Matrix Finset
open scoped Matrix.Norms.L2Operator
namespace GaloisForLFunctions.HTGeometry.PhaseFluctuations.CircuitCorrelations
open CircuitSynthesis.PauliAverages.Sampling
noncomputable section
variable {I X : Type*} [Fintype X]
private abbrev Mat (I : Type*) := Matrix I I ℂ

private theorem mean_sub (A B : X → Mat I) :
    matrixMean (fun x => A x-B x)=matrixMean A-matrixMean B := by
  simp only [matrixMean,sum_sub_distrib,smul_sub]

private theorem mean_const [Nonempty X] (A : Mat I) :
    matrixMean (fun _ : X => A)=A := by
  have hX : (Fintype.card X:ℝ)≠0 := by exact_mod_cast Fintype.card_ne_zero
  simp only [matrixMean,sum_const,card_univ,←Nat.cast_smul_eq_nsmul ℝ,smul_smul,inv_mul_cancel₀ hX,one_smul]

/-- The same matrix T accounts for the first-order error at every target.
The remainder costs at most twice the mean squared fitting error, even
if individual residual unitaries fail to commute with the target. -/
theorem rotation_remainder [Fintype I] [DecidableEq I] [Nonempty I] [Nonempty X]
    (R : X → unitary (Mat I)) (π : Equiv.Perm X) (V : unitary (Mat I)) :
    let T := matrixMean (fun x => (R x).val)
    let A := matrixMean (fun x => (R (π x)).val*V.val*star (R x).val)
    ‖A-V.val-(T*V.val-V.val*T)‖ ≤
      2*((Fintype.card X:ℝ)⁻¹*∑ x, ‖(R x).val-1‖^2) := by
  intro T A
  let d (x : X) := (R (π x)).val*V.val-V.val*(R x).val
  let f (x : X) := ‖(R x).val-1‖
  have hperm := Equiv.sum_comp π (fun x => (R x).val)
  have hd : matrixMean d=T*V.val-V.val*T := by
    simp only [d,matrixMean,T,sum_sub_distrib,←Finset.sum_mul,←Finset.mul_sum,hperm,
      smul_sub,Matrix.smul_mul,Matrix.mul_smul]
  have hi (x : X) :
      ((R (π x)).val*V.val*star (R x).val-V.val)-d x=d x*(star (R x).val-1) := by
    rw [mul_sub,mul_one]
    congr 1
    dsimp only [d]
    rw [sub_mul,Matrix.mul_assoc V.val,(Unitary.mem_iff.mp (R x).2).2,mul_one]
  have hmean : A-V.val-(T*V.val-V.val*T)=matrixMean (fun x => d x*(star (R x).val-1)) := by
    simp_rw [←hi,mean_sub]
    rw [mean_const,hd]
  have hf (x : X) : ‖d x‖≤f (π x)+f x := by
    have he : d x=((R (π x)).val-1)*V.val-V.val*((R x).val-1) := by
      simp only [d,sub_mul,one_mul,mul_sub,mul_one]; abel
    rw [he]
    simpa only [CStarRing.norm_mul_mem_unitary _ V.2,CStarRing.norm_mem_unitary_mul _ V.2] using
      (norm_sub_le (((R (π x)).val-1)*V.val) (V.val*((R x).val-1)))
  have hb (x : X) : ‖d x*(star (R x).val-1)‖≤(f (π x)^2+3*f x^2)/2 := by
    have hs : ‖star (R x).val-1‖=f x := calc
      _ = ‖star ((R x).val-1)‖ := by rw [star_sub,star_one]
      _ = _ := norm_star _
    apply (norm_mul_le ..).trans
    rw [hs]
    have hp := mul_le_mul_of_nonneg_right (hf x) (norm_nonneg ((R x).val-1))
    change ‖d x‖*f x≤_ at hp
    nlinarith only [hp,sq_nonneg (f (π x)-f x)]
  have hsum := (norm_sum_le univ _).trans (sum_le_sum fun x (_ : x∈(univ:Finset X)) => hb x)
  rw [←sum_div,sum_add_distrib,←mul_sum,Equiv.sum_comp π (fun x => f x^2)] at hsum
  rw [hmean,matrixMean,norm_smul,Real.norm_of_nonneg (by positivity)]
  calc
    _ ≤ (Fintype.card X:ℝ)⁻¹*((∑ x, f x^2)+3*(∑ x, f x^2))/2 := by
      rw [mul_div_assoc]
      exact mul_le_mul_of_nonneg_left hsum (by positivity)
    _ = _ := by dsimp only [f]; ring

#print axioms rotation_remainder
end
end GaloisForLFunctions.HTGeometry.PhaseFluctuations.CircuitCorrelations
