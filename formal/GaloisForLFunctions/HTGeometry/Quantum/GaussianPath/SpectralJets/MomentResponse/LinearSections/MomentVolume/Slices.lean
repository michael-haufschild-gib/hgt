import Mathlib.Analysis.Real.Pi.Bounds
import GaloisForLFunctions.HTGeometry.GaussianRadialLaw
import GaloisForLFunctions.HTGeometry.Quantum.GaussianPath.SpectralJets.MomentResponse.LinearSections.MomentVolume.Grid

/-! # Integrating finite Gaussian coordinate slices

The observed coordinates stay fixed on each slice. The conditional
standard Gaussian density is bounded by one, independently of how
many coordinates are hidden. -/

open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal
namespace GaloisForLFunctions.HTGeometry.SpectralJets.MomentResponse.LinearSections.MomentVolume
noncomputable section
variable {d n : ℕ}
variable {I J : Type}

abbrev law (I : Type) [Fintype I] : Measure (I → ℝ) := Measure.pi fun _ => gaussianReal 0 1

private theorem density_le [Fintype I] (x : I → ℝ) : coordinateGaussianDensityReal x ≤ 1 := by
  apply Finset.prod_le_one (fun _ _ => gaussianPDFReal_nonneg ..)
  intro i _
  simp only [gaussianPDFReal,NNReal.coe_one,sub_zero,mul_one]
  have hp : (Real.sqrt (2*Real.pi))⁻¹ ≤ 1 :=
    inv_le_one_of_one_le₀ (Real.le_sqrt_of_sq_le (by linarith only [Real.pi_gt_three]))
  apply (mul_le_mul_of_nonneg_right hp (Real.exp_pos _).le).trans
  rw [one_mul]
  exact Real.exp_le_one_iff.mpr (by linarith only [sq_nonneg (x i)])

theorem dominated (I : Type) [Fintype I] : law I ≤ volume := by
  rw [law,measure_pi_gaussianReal_eq_withDensity,Measure.le_iff]
  intro s hs
  rw [withDensity_apply _ hs]
  calc
    _ ≤ ∫⁻ _ in s, (1:ℝ≥0∞) ∂(volume : Measure (I → ℝ)) :=
      lintegral_mono fun x => ENNReal.ofReal_le_one.mpr (density_le x)
    _ = _ := by rw [setLIntegral_const,one_mul]

def splitAt (a : Fin d ↪ I) :
    Fin d ⊕ {i : I // i ∉ range a} ≃ I := by
  classical
  exact ((Equiv.ofInjective a a.injective).sumCongr (Equiv.refl _)).trans
    (Equiv.sumCompl (fun i => i ∈ range a))

theorem split_left (a : Fin d ↪ I) (i : Fin d) : splitAt a (.inl i) = a i := rfl

theorem split_right (a : Fin d ↪ I) (i : {i : I // i ∉ range a}) :
    splitAt a (.inr i) = i.val := rfl

def glue (e : Fin d ⊕ J ≃ I) (x : Inputs d) (y : J → ℝ) : I → ℝ :=
  fun i => Sum.elim x y (e.symm i)

theorem glue_left (e : Fin d ⊕ J ≃ I) (x : Inputs d) (y : J → ℝ) (j : Fin d) :
    glue e x y (e (.inl j)) = x j := by rw [glue,e.symm_apply_apply]; rfl

theorem glue_right (e : Fin d ⊕ J ≃ I) (x : Inputs d) (y : J → ℝ) (j : J) :
    glue e x y (e (.inr j)) = y j := by rw [glue,e.symm_apply_apply]; rfl

variable [Fintype I] [Fintype J]

theorem glue_law (e : Fin d ⊕ J ≃ I) :
    MeasurePreserving (fun p : Inputs d × (J → ℝ) => glue e p.1 p.2)
      ((law (Fin d)).prod (law J)) (law I) := by
  have h := (measurePreserving_piCongrLeft (fun _ : I => gaussianReal 0 1) e).comp
    (measurePreserving_sumPiEquivProdPi_symm (fun _ : Fin d ⊕ J => gaussianReal 0 1))
  convert h using 1
  funext p i
  obtain ⟨j,rfl⟩ := e.surjective i
  rw [Function.comp_apply,MeasurableEquiv.piCongrLeft_apply_apply,glue,e.symm_apply_apply]
  cases j <;> rfl

theorem sliced (e : Fin d ⊕ J ≃ I) {S : Set (I → ℝ)} (hs : MeasurableSet S)
    {c : ℝ≥0∞} (h : ∀ y, volume {x : Inputs d | glue e x y ∈ S} ≤ c) :
    law I S ≤ c := by
  have he := glue_law e
  rw [←he.measure_preimage hs.nullMeasurableSet,Measure.prod_apply_symm (hs.preimage he.measurable)]
  apply le_trans (b:=∫⁻ _ : J → ℝ, c ∂law J)
  · exact lintegral_mono fun y => ((dominated (Fin d)) _).trans (h y)
  simp

#print axioms sliced

end
end GaloisForLFunctions.HTGeometry.SpectralJets.MomentResponse.LinearSections.MomentVolume
