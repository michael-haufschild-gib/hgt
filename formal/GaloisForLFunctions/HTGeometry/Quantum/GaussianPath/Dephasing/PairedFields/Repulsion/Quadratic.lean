import GaloisForLFunctions.HTGeometry.QuadraticExponentialMoments

/-! # Testing complex transition amplitudes with real Gaussian fields -/

open Finset MeasureTheory ProbabilityTheory
namespace GaloisForLFunctions.HTGeometry.Dephasing.PairedFields.Repulsion
noncomputable section
variable {L : Type} [Fintype L]

abbrev standard (L : Type) [Fintype L] :=
  Measure.pi fun _ : L => gaussianReal 0 1

private theorem product_integrable (i j : L) :
    Integrable (fun u : L → ℝ => u i*u j) (standard L) := by
  have h (k : L) : MemLp (fun u : L → ℝ => u k) 2 (standard L) :=
    (memLp_id_gaussianReal' 2 (by simp)).comp_measurePreserving
      (measurePreserving_eval (fun _ : L => gaussianReal 0 1) k)
  exact (h i).integrable_mul (h j)

private theorem mean_zero (i : L) : (∫ u : L → ℝ, u i ∂standard L) = 0 := by
  have h := measurePreserving_eval (fun _ : L => gaussianReal 0 1) i
  have he := integral_map (μ:=standard L) h.measurable.aemeasurable (f:=fun x : ℝ => x) (by fun_prop)
  unfold standard at he
  rw [h.map_eq,integral_id_gaussianReal] at he
  exact he.symm

private theorem orthogonal [DecidableEq L] (i j : L) :
    (∫ u : L → ℝ, u i*u j ∂standard L) = if i=j then 1 else 0 := by
  by_cases hij : i=j
  · subst j
    have h := measurePreserving_eval (fun _ : L => gaussianReal 0 1) i
    have he := integral_map (μ:=standard L) h.measurable.aemeasurable (f:=fun x : ℝ => x^2) (by fun_prop)
    unfold standard at he
    rw [h.map_eq,gaussianZero_integral_sq] at he
    simp only [←sq,if_true]
    exact he.symm
  have hi : iIndepFun (fun i (u : L → ℝ) => u i) (standard L) :=
    iIndepFun_pi (X:=fun _ : L => (id : ℝ → ℝ)) (fun _ => measurable_id.aemeasurable)
  rw [if_neg hij,(hi.indepFun hij).integral_fun_mul_eq_mul_integral
    (measurable_pi_apply i).aestronglyMeasurable
    (measurable_pi_apply j).aestronglyMeasurable,mean_zero,zero_mul]

theorem real_square (f : L → ℝ) :
    Integrable (fun u : L → ℝ => (∑ i, u i*f i)^2) (standard L) ∧
      (∫ u : L → ℝ, (∑ i, u i*f i)^2 ∂standard L) = ∑ i, f i^2 := by
  classical
  let q (i j : L) (u : L → ℝ) := (u i*u j)*(f i*f j)
  have he (u : L → ℝ) : (∑ i, u i*f i)^2 = ∑ i, ∑ j, q i j u := by
    rw [sq,sum_mul]
    refine sum_congr rfl fun i _ => ?_
    rw [mul_sum]
    exact sum_congr rfl fun j _ => mul_mul_mul_comm ..
  have hi (i j) : Integrable (q i j) (standard L) :=
    (product_integrable i j).mul_const _
  have hf (i) : Integrable (fun u => ∑ j, q i j u) (standard L) :=
    integrable_finsetSum _ fun j _ => hi i j
  simp_rw [he]
  refine ⟨integrable_finsetSum _ fun i _ => hf i,?_⟩
  rw [integral_finsetSum _ (fun i _ => hf i)]
  refine sum_congr rfl fun i _ => ?_
  rw [integral_finsetSum _ (fun j _ => hi i j)]
  simp only [q,integral_mul_const,orthogonal,ite_mul,one_mul,zero_mul,sum_ite_eq,mem_univ,if_true,sq]

theorem complex_square (f : L → ℂ) :
    Integrable (fun u : L → ℝ => ‖∑ i, (u i:ℂ)*f i‖^2) (standard L) ∧
      (∫ u : L → ℝ, ‖∑ i, (u i:ℂ)*f i‖^2 ∂standard L) = ∑ i, ‖f i‖^2 := by
  obtain ⟨hx,hex⟩ := real_square fun i => (f i).re
  obtain ⟨hy,hey⟩ := real_square fun i => (f i).im
  have he (z : ℂ) : ‖z‖^2=z.re^2+z.im^2 := by
    rw [Complex.sq_norm,Complex.normSq_apply,sq,sq]
  simp only [he,Complex.re_sum,Complex.im_sum,Complex.re_ofReal_mul,Complex.im_ofReal_mul]
  exact ⟨hx.add hy,by rw [integral_add hx hy,hex,hey,sum_add_distrib]⟩

#print axioms complex_square

end
end GaloisForLFunctions.HTGeometry.Dephasing.PairedFields.Repulsion
