import GaloisForLFunctions.HTGeometry.Quantum.GaussianPath.Dephasing.PairedFields.Repulsion.Tangent

/-! # The trial diagonal to quadratic order

Row normalization cancels the unknown second derivative of the
frame. The remaining quotient is continuous in the first slope. -/

open Matrix Finset Filter Topology
open scoped Matrix.Norms.L2Operator
namespace GaloisForLFunctions.HTGeometry.Dephasing.PairedFields.Repulsion
noncomputable section
variable {I : Type*} [Fintype I] [DecidableEq I]
private abbrev Mat (I : Type*) := Matrix I I ℂ

def levels (E : I → ℝ) : Mat I := diagonal fun i => (E i:ℂ)

private theorem energy_row (E : I → ℝ) (W : Mat I) (i : I) :
    ((W*levels E*Wᴴ) i i).re = ∑ j, ‖W i j‖^2*E j := by
  rw [levels,Matrix.mul_apply,Complex.re_sum]
  refine sum_congr rfl fun j _ => ?_
  rw [mul_diagonal,conjTranspose_apply,Complex.star_def,mul_right_comm,
    Complex.mul_conj,Complex.normSq_eq_norm_sq,←Complex.ofReal_mul,Complex.ofReal_re]

private theorem identity_row (W : unitaryGroup I ℂ) (i : I) :
    (∑ j, ‖W.val i j‖^2) = 1 := by
  have h : W.val * W.valᴴ = 1 := W.property.2
  have he : levels (fun _ : I => 1) = 1 := by simp [levels]
  have ht := energy_row (fun _ => 1) W.val i
  simpa only [he,mul_one,h,one_apply_eq,Complex.one_re] using ht.symm

private theorem rotated_energy (E : I → ℝ) (W : unitaryGroup I ℂ) (Z : Mat I)
    {b : ℝ} (h : W.val=1+b • Z) (i : I) :
    ((W.val*levels E*W.valᴴ) i i).re =
      E i+b^2*(∑ j, ‖Z i j‖^2*(E j-E i)) := by
  have hh : (∑ j, ‖W.val i j‖^2*(E j-E i)) =
      b^2*(∑ j, ‖Z i j‖^2*(E j-E i)) := by
    rw [mul_sum]
    refine sum_congr rfl fun j _ => ?_
    by_cases hij : i=j
    · simp only [hij,sub_self,mul_zero]
    rw [h,Matrix.add_apply,one_apply_ne hij,zero_add,Matrix.smul_apply,
      norm_smul,Real.norm_eq_abs,mul_pow,sq_abs,mul_assoc]
  rw [energy_row,←hh]
  simp only [mul_sub,sum_sub_distrib,←sum_mul,identity_row,one_mul]
  abel

private theorem expansion (Z Y : Mat I) (b : ℝ) :
    (1+b • Z)*Y*(1+b • Z)ᴴ =
      Y + b • (Z*Y + Y*Zᴴ + b • (Z*Y*Zᴴ)) := by
  rw [conjTranspose_add,conjTranspose_one,conjTranspose_smul,star_trivial,
    Matrix.add_mul,one_mul,Matrix.smul_mul,Matrix.mul_add,mul_one,Matrix.add_mul,
    Matrix.mul_smul,Matrix.smul_mul,Matrix.mul_smul]
  simp only [smul_add]
  abel

theorem trial_row (E : I → ℝ) (Y : Mat I) (a b : ℝ)
    (W : unitaryGroup I ℂ) (Z : Mat I) (h : W.val=1+b • Z) (i : I) :
    ((W.val*(a • levels E + b • Y)*W.valᴴ) i i).re =
      a*E i+b*(Y i i).re+b^2*response E Y a b Z i := by
  have he : W.val*Y*W.valᴴ = Y+b • (Z*Y+Y*Zᴴ+b • (Z*Y*Zᴴ)) := by
    rw [h,expansion]
  rw [Matrix.mul_add,Matrix.add_mul,Matrix.mul_smul,Matrix.mul_smul,Matrix.smul_mul,
    Matrix.smul_mul,he]
  simp only [response,Matrix.add_apply,Matrix.smul_apply,Complex.add_re,
    Complex.real_smul,Complex.re_ofReal_mul,rotated_energy E W Z h]
  ring

theorem response_limit (E : I → ℝ) {Y : Mat I} (hy : Y.IsHermitian)
    {a b : ℕ → ℝ} (ha : Tendsto a atTop (𝓝 1)) (hb : Tendsto b atTop (𝓝[≠] 0)) (i : I) :
    Tendsto (fun n => response E Y (a n) (b n) (slope (tangent E Y) (b n)) i)
      atTop (𝓝 (shift E Y i)) := by
  have hz := (slope_limit (tangent E Y)).comp hb
  have hf : Continuous (fun p : ℝ × ℝ × Mat I => response E Y p.1 p.2.1 p.2.2 i) := by
    simp only [response,←Matrix.star_eq_conjTranspose]
    fun_prop
  rw [←tangent_response E hy]
  exact (hf.tendsto _).comp (ha.prodMk_nhds ((tendsto_nhdsWithin_iff.mp hb).1.prodMk_nhds hz))

#print axioms trial_row
#print axioms response_limit

end
end GaloisForLFunctions.HTGeometry.Dephasing.PairedFields.Repulsion
