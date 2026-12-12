import GaloisForLFunctions.HTGeometry.Quantum.GaussianPath.SpectralJets.PathMonodromy.Law.Regular
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.MeasureTheory.Measure.Haar.Unique

/-! # Absolute continuity of submersions along selected directions -/

open MeasureTheory Set
namespace GaloisForLFunctions.HTGeometry.PathMonodromy
noncomputable section

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- Adjoin the directions as extra variables, obtaining a square Jacobian
without choosing a complement of the tangent kernel. -/
private theorem extend_strict {f : E → F} {x : E} {A : E →L[ℝ] F} {B : F →L[ℝ] E}
    (hf : HasStrictFDerivAt f A x) (hi : Function.Injective (A.comp B)) (y : F) :
    ∃ C : E × F →L[ℝ] E × F, HasStrictFDerivAt (fun p => (p.1 + B p.2, f p.1)) C (x,y) ∧
      Function.Injective C := by
  have hp := hasStrictFDerivAt_fst (𝕜 := ℝ) (p := (x,y))
  have hq := hasStrictFDerivAt_snd (𝕜 := ℝ) (p := (x,y))
  refine ⟨_,(hp.add (B.hasStrictFDerivAt.comp _ hq)).prodMk (hf.comp _ hp),?_⟩
  rintro ⟨u,v⟩ ⟨u',v'⟩ h
  change (u + B v,A u) = (u' + B v',A u') at h
  obtain ⟨he,ha⟩ := Prod.mk.inj h
  have hm := congrArg A he
  rw [map_add,map_add,ha] at hm
  have hv : v = v' := hi (add_left_cancel hm)
  rw [hv] at he
  rw [hv,add_right_cancel he]

variable [FiniteDimensional ℝ E] [MeasureSpace E] [BorelSpace E]
  [Measure.IsAddHaarMeasure (volume : Measure E)] [FiniteDimensional ℝ F]
  [MeasureSpace F] [BorelSpace F] [Measure.IsAddHaarMeasure (volume : Measure F)]

theorem submersion_null {f : E → F} (B : F →L[ℝ] E) {S : Set E} {N : Set F}
    (hf : ∀ x ∈ S, ∃ A : E →L[ℝ] F, HasStrictFDerivAt f A x ∧ Function.Injective (A.comp B))
    (hN : volume N = 0) : volume (f ⁻¹' N ∩ S) = 0 := by
  letI : Measure.IsAddHaarMeasure (volume : Measure (E × F)) := by
    rw [Measure.volume_eq_prod]
    infer_instance
  let g : E × F → E × F := fun p => (p.1 + B p.2, f p.1)
  have hn : volume ((univ : Set E) ×ˢ N) = 0 := by
    rw [Measure.volume_eq_prod,Measure.prod_prod,hN,mul_zero]
  have hg : volume (g ⁻¹' ((univ : Set E) ×ˢ N) ∩ (S ×ˢ univ)) = 0 := by
    refine regular_null ?_ hn
    rintro ⟨x,y⟩ hx
    obtain ⟨A,hA,hi⟩ := hf x hx.1
    exact extend_strict hA hi y
  have he : volume ((f ⁻¹' N ∩ S) ×ˢ (univ : Set F)) = 0 := by
    refine measure_mono_null ?_ hg
    rintro ⟨x,y⟩ hx
    exact ⟨⟨trivial,hx.1.1⟩,hx.1.2,trivial⟩
  rw [Measure.volume_eq_prod,Measure.prod_prod] at he
  exact (mul_eq_zero.mp he).resolve_right (isOpen_univ.measure_ne_zero _ univ_nonempty)

/-- A random input with a density gives an output with a density if the
differential on the indicated directions is almost surely invertible. -/
theorem law_of_submersion {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {X : Ω → E}
    (hX : Measure.QuasiMeasurePreserving X μ volume) {f : E → F}
    (hm : Measurable f) (B : F →L[ℝ] E)
    (hf : ∀ᵐ ω ∂μ, ∃ A : E →L[ℝ] F, HasStrictFDerivAt f A (X ω) ∧ Function.Injective (A.comp B)) :
    μ.map (f ∘ X) ≪ volume := by
  refine Measure.AbsolutelyContinuous.mk fun N hNm hN => ?_
  rw [Measure.map_apply (hm.comp hX.measurable) hNm]
  let S := {x | ∃ A : E →L[ℝ] F, HasStrictFDerivAt f A x ∧ Function.Injective (A.comp B)}
  have he : volume (f ⁻¹' N ∩ S) = 0 := submersion_null B (fun _ h => h) hN
  apply measure_eq_zero_iff_ae_notMem.mpr
  filter_upwards [hf,hX.ae (measure_eq_zero_iff_ae_notMem.mp he)] with ω hx he'
    using fun h => he' ⟨h,hx⟩

#print axioms law_of_submersion
end
end GaloisForLFunctions.HTGeometry.PathMonodromy
