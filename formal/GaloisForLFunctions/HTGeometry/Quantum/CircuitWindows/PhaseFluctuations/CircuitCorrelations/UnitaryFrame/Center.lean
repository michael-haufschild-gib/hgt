import GaloisForLFunctions.HTGeometry.Quantum.CircuitWindows.PhaseFluctuations.CircuitCorrelations.Rotation
import GaloisForLFunctions.HTGeometry.KrylovProjectedCompleteIncidenceLaw

/-! # A unitary center for small residual rotations -/

open Matrix Finset NormedSpace
open scoped Matrix.Norms.L2Operator
namespace GaloisForLFunctions.HTGeometry.PhaseFluctuations.CircuitCorrelations
open CircuitSynthesis.PauliAverages.Sampling
open private mean_sub mean_const from GaloisForLFunctions.HTGeometry.Quantum.CircuitWindows.PhaseFluctuations.CircuitCorrelations.Rotation
noncomputable section
variable {I X : Type*} [Fintype I] [DecidableEq I] [Nonempty I] [Fintype X] [Nonempty X]
private abbrev Mat (I : Type*) := Matrix I I ℂ
local instance : CStarAlgebra (Mat I) where

omit [Nonempty I] in
private theorem norm_mean_bound (B : X → Mat I) (f : X → ℝ) (h : ∀ x, ‖B x‖≤f x) :
    ‖matrixMean B‖≤(Fintype.card X:ℝ)⁻¹*∑ x, f x := by
  rw [matrixMean,norm_smul,Real.norm_of_nonneg (by positivity)]
  exact mul_le_mul_of_nonneg_left ((norm_sum_le _ _).trans (sum_le_sum fun i _ => h i)) (by positivity)

private theorem sq_mean_le (f : X → ℝ) :
    ((Fintype.card X:ℝ)⁻¹*∑ x, f x)^2≤(Fintype.card X:ℝ)⁻¹*∑ x, (f x)^2 := by
  have hn : (0:ℝ)<Fintype.card X := by exact_mod_cast Fintype.card_pos
  have h := Finset.sum_mul_sq_le_sq_mul_sq univ (fun _ : X => (1:ℝ)) f
  simp only [one_mul,one_pow,sum_const,card_univ,nsmul_eq_mul,mul_one] at h
  rw [mul_pow,inv_pow,inv_mul_eq_div,inv_mul_eq_div]
  rw [div_le_div_iff₀ (sq_pos_of_pos hn) hn]
  nlinarith only [mul_le_mul_of_nonneg_right h hn.le]

private def skewPart (U : Mat I) : Mat I := (1/2:ℝ) • (U-star U)

omit [Nonempty I] in
private theorem skew_bounds (U : unitary (Mat I)) :
    ‖skewPart U.val‖≤‖U.val-1‖ ∧ ‖(U.val-1)-skewPart U.val‖≤(1/2:ℝ)*‖U.val-1‖^2 := by
  have hs : ‖star (U.val-1)‖=‖U.val-1‖ := norm_star _
  have hsum : U.val-star U.val=(U.val-1)-star (U.val-1) := by rw [star_sub,star_one]; abel
  constructor
  · rw [skewPart,norm_smul,Real.norm_of_nonneg (by norm_num),hsum]
    linarith only [norm_sub_le (U.val-1) (star (U.val-1)),hs]
  · have hprod : star (U.val-1)*(U.val-1)=1-U.val-star U.val+1 := by
      rw [star_sub,star_one,sub_mul,mul_sub,(Unitary.mem_iff.mp U.2).1,mul_one,one_mul]
      abel
    have he : (U.val-1)-skewPart U.val=(-1/2:ℝ) • (star (U.val-1)*(U.val-1)) := by
      rw [skewPart,hprod]
      module
    rw [he,norm_smul,CStarRing.norm_star_mul_self]
    norm_num [pow_two]

/-- Exponentiating the mean skew part produces a single unitary within
the mean squared displacement of the arithmetic mean. Its own squared
displacement from the identity is at most that same mean. -/
theorem residual_unitary_center (R : X → unitary (Mat I)) :
    let T := matrixMean fun x => (R x).val
    let μ := (Fintype.card X:ℝ)⁻¹*∑ x, ‖(R x).val-1‖^2
    ∃ S : unitary (Mat I), ‖S.val-1‖^2≤μ ∧ ‖S.val-T‖≤μ := by
  intro T μ
  let f (x : X) := ‖(R x).val-1‖
  let A := matrixMean fun x => skewPart (R x).val
  letI : NormedAlgebra ℚ (Mat I) := .restrictScalars ℚ ℂ (Mat I)
  have hsk (x : X) : skewPart (R x).val ∈ skewAdjoint (Mat I) := by
    apply skewAdjoint.smul_mem (1/2:ℝ)
    rw [skewAdjoint.mem_iff,star_sub,star_star,neg_sub]
  have hA : A ∈ skewAdjoint (Mat I) :=
    skewAdjoint.smul_mem _ ((skewAdjoint (Mat I)).sum_mem (fun i _ => hsk i))
  have ha := norm_mean_bound (fun x => skewPart (R x).val) f (fun x => (skew_bounds (R x)).1)
  have h₂ : ‖A‖^2≤μ := (pow_le_pow_left₀ (norm_nonneg _) ha 2).trans (sq_mean_le f)
  have hmean : ‖(T-1)-A‖≤(1/2:ℝ)*μ := by
    have h := norm_mean_bound (fun x => ((R x).val-1)-skewPart (R x).val)
      (fun x => (1/2:ℝ)*f x^2) (fun x => (skew_bounds (R x)).2)
    rw [mean_sub,mean_sub,mean_const,←mul_sum] at h
    exact h.trans_eq (by dsimp only [μ,f]; ring)
  let S : unitary (Mat I) := ⟨exp A,exp_mem_unitary_of_mem_skewAdjoint hA⟩
  have hex : ‖S.val-(1+A)‖≤‖A‖^2/2 := by
    simpa [S,cstarExponentialTaylor,Finset.sum_range_succ,Nat.factorial] using
      (norm_exp_sub_cstarExponentialTaylor_le_of_nonneg A hA 1 (t:=1) zero_le_one)
  have hnear : ‖S.val-1‖≤‖A‖ := by
    simpa [S] using exp_skewAdjoint_sub_exp_skewAdjoint_norm_le A 0 hA
      ((skewAdjoint (Mat I)).zero_mem) 1
  refine ⟨S,(pow_le_pow_left₀ (norm_nonneg _) hnear 2).trans h₂,?_⟩
  have ht : ‖(1+A)-T‖=‖(T-1)-A‖ := by rw [norm_sub_rev,sub_sub]
  linarith only [norm_sub_le_norm_sub_add_norm_sub S.val (1+A) T,hex,ht,hmean,h₂]

#print axioms residual_unitary_center
end
end GaloisForLFunctions.HTGeometry.PhaseFluctuations.CircuitCorrelations
