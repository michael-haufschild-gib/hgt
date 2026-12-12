import GaloisForLFunctions.HTGeometry.Quantum.GaussianPath.SpectralJets.MomentResponse.LinearSections.Disorder.Density
import GaloisForLFunctions.HTGeometry.Quantum.GaussianPath.Dephasing.PairedFields.SpectralEdge.IndependentFields.SharedDraw

/-! # Rotated Gaussian sections

The rotation can vary by coordinate. A uniform bound on the
conditional probabilities off a measurable exceptional set
controls the original Gaussian probability. -/

open MeasureTheory Finset Set
open scoped ENNReal
namespace GaloisForLFunctions.HTGeometry.SpectralJets.MomentResponse.LinearSections.Disorder
noncomputable section
open ProbabilityTheory
open private real_sections from
  GaloisForLFunctions.HTGeometry.Quantum.GaussianPath.Dephasing.PairedFields.SpectralEdge.IndependentFields.SharedDraw
variable {I : Type} [Fintype I]

def mix (a b : I → ℝ) (p : (I → ℝ) × (I → ℝ)) : I → ℝ :=
  fun i => a i*p.1 i + b i*p.2 i

private theorem single (a b : ℝ) (hab : a^2+b^2=1) :
    let γ := gaussianReal 0 1
    MeasurePreserving (fun z : ℝ × ℝ => a*z.1+b*z.2) (γ.prod γ) γ := by
  intro γ
  let v (c : ℝ) : NNReal := NNReal.mk (c^2) (sq_nonneg _)
  have scale (c : ℝ) : MeasurePreserving (fun z : ℝ => c*z) γ (gaussianReal 0 (v c)) := by
    refine ⟨by fun_prop,?_⟩
    simp only [γ,gaussianReal_map_const_mul,mul_zero,mul_one,v]
  have h := gaussianReal_add_gaussianReal_of_indepFun
    (indepFun_prod (μ:=γ) (ν:=γ) (X:=fun z : ℝ => a*z) (Y:=fun z : ℝ => b*z)
      (by fun_prop) (by fun_prop))
    ((scale a).comp (measurePreserving_fst (μ:=γ) (ν:=γ))).map_eq
    ((scale b).comp (measurePreserving_snd (μ:=γ) (ν:=γ))).map_eq
  have hv : v a+v b=1 := NNReal.eq hab
  rw [zero_add,hv] at h
  exact ⟨by fun_prop,h⟩

theorem mix_law (a b : I → ℝ) (hab : ∀ i, a i^2+b i^2=1) :
    MeasurePreserving (mix a b) ((law I).prod (law I)) (law I) := by
  let γ := gaussianReal 0 1
  have hp := (measurePreserving_arrowProdEquivProdArrow ℝ ℝ I (fun _ => γ) (fun _ => γ)).symm
  have hm := measurePreserving_pi (fun _ : I => γ.prod γ) (fun _ => γ)
    (f:=fun i z => a i*z.1+b i*z.2) (fun i => single _ _ (hab i))
  exact hm.comp hp

theorem sliced (a b : ℝ) (hab : a^2+b^2=1)
    (E B : Set (I → ℝ)) (he : MeasurableSet E) (hb : MeasurableSet B) {c : ℝ}
    (hc : 0 ≤ c) (h : ∀ x ∉ B,
      (law I).real {g | (fun i => a*x i+b*g i) ∈ E} ≤ c) :
    (law I).real E ≤ (law I).real B + c := by
  let μ := law I
  let f := mix (fun _ : I => a) (fun _ => b)
  have hf : MeasurePreserving f (μ.prod μ) μ := mix_law _ _ (fun _ => hab)
  let S := f ⁻¹' E
  have hS : MeasurableSet S := he.preimage hf.measurable
  let q (x : I → ℝ) := μ.real (Prod.mk x ⁻¹' S)
  have hi : Integrable q μ := Integrable.of_bound
    (measurable_measure_prodMk_left hS).ennreal_toReal.aestronglyMeasurable 1
    (ae_of_all _ fun _ => (Real.norm_of_nonneg measureReal_nonneg).le.trans measureReal_le_one)
  have hu : Integrable (B.indicator (1 : (I → ℝ) → ℝ)) μ :=
    (integrable_const 1).indicator hb
  have hq (x) : q x ≤ B.indicator (1 : (I → ℝ) → ℝ) x + c := by
    by_cases hx : x ∈ B
    · rw [Set.indicator_of_mem hx,Pi.one_apply]
      exact measureReal_le_one.trans (le_add_of_nonneg_right hc)
    · rw [Set.indicator_of_notMem hx,zero_add]
      exact h x hx
  change μ.real E ≤ μ.real B + c
  rw [←hf.measureReal_preimage he.nullMeasurableSet,real_sections μ μ hS]
  apply (integral_mono hi (hu.add (integrable_const c)) hq).trans_eq
  simp only [Pi.add_apply]
  rw [integral_add hu (integrable_const c),integral_indicator_one hb,
    integral_const,probReal_univ,one_smul]

#print axioms mix_law
#print axioms sliced

end
end GaloisForLFunctions.HTGeometry.SpectralJets.MomentResponse.LinearSections.Disorder
