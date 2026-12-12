import GaloisForLFunctions.HTGeometry.Quantum.GaussianPath.Dephasing.PairedFields.SpectralEdge.UniformRanks.Thermal.Gibbs.Observation

/-! # One isolated longitudinal field

Conjugation by a local flip exchanges the two thermal sectors.
The exterior partition function cancels even when its internal
interactions do not commute. -/

open Matrix Finset NormedSpace
open scoped Matrix.Norms.L2Operator
namespace GaloisForLFunctions.HTGeometry.Dephasing.PairedFields.SpectralEdge.UniformRanks.Thermal.Gibbs
noncomputable section
variable {ι : Type} [Fintype ι] [DecidableEq ι] [Nonempty ι]
private abbrev Op (ι : Type) := Matrix ι ι ℂ

private theorem exponential_sector {A P : Op ι} {r : ℝ} (h : A*P=r • P) :
    exp A*P=Real.exp r • P := by
  have hp (k : ℕ) : A^k*P=r^k • P := by
    induction k with
    | zero => rw [pow_zero,pow_zero,one_mul,one_smul]
    | succ k ih =>
      rw [pow_succ,mul_assoc,h,Matrix.mul_smul,ih,smul_smul,pow_succ']
  have ht := ((expSeries_summable' (𝕂:=ℝ) A).hasSum.mul_right P)
  have hu := ((expSeries_summable' (𝕂:=ℝ) r).hasSum.smul_const P)
  rw [Real.exp_eq_exp_ℝ,exp_eq_tsum ℝ,exp_eq_tsum ℝ]
  simp only [Matrix.smul_mul,hp,smul_smul] at ht
  simp only [smul_eq_mul] at hu
  exact ht.unique hu

private theorem sector_flip {V X Z : Op ι}
    (hx : X*X=1) (hz : X*Z=-(Z*X)) (hc : Commute X V) :
    trace (V*(1-Z))=trace (V*(1+Z)) := by
  have h : (1-Z)*X=X*(1+Z) := by
    rw [sub_mul,one_mul,mul_add,mul_one,hz,sub_eq_add_neg]
  calc
    _ = trace (V*(1-Z)*(X*X)) := by rw [hx,mul_one]
    _ = trace (X*(V*(1-Z))*X) := by rw [←mul_assoc,Matrix.trace_mul_cycle]
    _ = trace (V*(1+Z)) := by
      rw [←mul_assoc,hc.eq,mul_assoc _ (1-Z) _,h,←mul_assoc,←mul_assoc,
        mul_assoc V X X,hx,mul_one]

private theorem sector_equation (W X Z : Op ι) (hX : X*X=1) (hZ : Z*Z=1)
    (hx : Commute X W) (hz : Commute W Z) (ha : X*Z=-(Z*X)) (r : ℝ) :
    trace (exp (W+r • Z)*(1+Z)) =
      (Real.exp (2*r):ℂ)*trace (exp (W+r • Z)*(1-Z)) := by
  have h₁ : (r • Z)*(1+Z)=r • (1+Z) := by
    rw [Matrix.smul_mul,mul_add,mul_one,hZ,add_comm]
  have h₂ : (r • Z)*(1-Z)=(-r) • (1-Z) := by
    rw [Matrix.smul_mul,mul_sub,mul_one,hZ,neg_smul,←smul_neg,neg_sub]
  letI : CStarAlgebra (Op ι) := {}
  letI : NormedAlgebra ℚ (Op ι) := .restrictScalars ℚ ℂ _
  rw [exp_add_of_commute (hz.smul_right r),mul_assoc,mul_assoc (exp W),
    exponential_sector h₁,exponential_sector h₂,Matrix.mul_smul,Matrix.mul_smul,
    Matrix.trace_smul,Matrix.trace_smul,sector_flip hX ha hx.exp_right,
    Complex.real_smul,Complex.real_smul,←mul_assoc,←Complex.ofReal_mul,
    ←Real.exp_add,show 2*r + -r=r by ring]

theorem isolated_weight {A W X Z : Op ι} {h β : ℝ} (hA : A.IsHermitian)
    (he : A=W+h • Z) (hX : X*X=1) (hZ : Z*Z=1) (hx : Commute X W)
    (hz : Commute W Z) (ha : X*Z=-(Z*X)) :
    inserted A (1-Z) β / denominator A β =
      2/(1+Real.exp (2*β*h)) := by
  have hsum : trace (exp (β • A)*(1-Z))+trace (exp (β • A)*(1+Z))=
      trace (exp (β • A))+trace (exp (β • A)) := by
    rw [←Matrix.trace_add,←mul_add,show (1-Z)+(1+Z)=1+(1:Op ι) by abel,
      mul_add,mul_one,Matrix.trace_add]
  have h := sector_equation (β • W) X Z hX hZ (hx.smul_right β)
    (hz.smul_left β) ha (β*h)
  rw [←smul_smul,←smul_add,←he,←mul_assoc] at h
  rw [h] at hsum
  have hr := congrArg Complex.re hsum
  simp only [Complex.add_re,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,
    zero_mul,sub_zero] at hr
  rw [div_eq_div_iff (denominator_pos hA _).ne'
    (ne_of_gt (by positivity : 0 < 1+Real.exp (2*β*h)))]
  unfold inserted denominator
  linarith only [hr]

theorem weight_bounds {x : ℝ} (hx : 0≤x) :
    Real.exp (-x)≤2/(1+Real.exp x) ∧ 2/(1+Real.exp x)≤2*Real.exp (-x) := by
  have h := Real.exp_pos x
  have he := Real.one_le_exp hx
  rw [Real.exp_neg,←one_div,mul_one_div]
  exact ⟨(div_le_div_iff₀ h (by positivity)).mpr (by linarith only [he]),
    div_le_div_of_nonneg_left two_pos.le h (le_add_of_nonneg_left zero_le_one)⟩

#print axioms isolated_weight

end
end GaloisForLFunctions.HTGeometry.Dephasing.PairedFields.SpectralEdge.UniformRanks.Thermal.Gibbs
