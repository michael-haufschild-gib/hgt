import GaloisForLFunctions.HTGeometry.Quantum.GaussianPath.LocalSimulation.RepeatedSteps.Occupation.MovingRecords
import GaloisForLFunctions.HTGeometry.PauliCommutatorActiveFanLowerTail
import Mathlib.MeasureTheory.Integral.Prod

/-! # Haar averaging on physical coordinates left free by the limiting simulator -/

open Filter MeasureTheory Set Topology
namespace GaloisForLFunctions.HTGeometry.LocalPatches.RepeatedSteps.Occupation
noncomputable section
variable {I J : Type} [Fintype I] [Fintype J]
private abbrev Tor (I : Type) := UnitAddTorus I

/-- Translate only the physical coordinates. The simulator keeps every
phase it had in the original joint sample. -/
def freeShift (p : Tor (I ⊕ J) × Tor I) : Tor (I ⊕ J) := p.1 + Sum.elim p.2 0

omit [Fintype I] [Fintype J] in
private theorem continuous_shift : Continuous (freeShift (I := I) (J := J)) := by
  apply continuous_pi
  rintro (i|j)
  · exact ((continuous_apply (Sum.inl i)).comp continuous_fst).add
      ((continuous_apply i).comp continuous_snd)
  · exact ((continuous_apply (Sum.inr j)).comp continuous_fst).add continuous_const

private theorem character_shift (m : (I ⊕ J) → ℤ) (p : Tor (I ⊕ J) × Tor I) :
    UnitAddTorus.mFourier m (freeShift p) =
      UnitAddTorus.mFourier m p.1 * UnitAddTorus.mFourier (m ∘ Sum.inl) p.2 := by
  rw [freeShift,mFourier_add_point]
  congr 1
  change (∏ i, fourier (m i) (Sum.elim p.2 (0 : Tor J) i)) = _
  rw [Fintype.prod_sum_type]
  simp only [Sum.elim_inl,Sum.elim_inr,Pi.zero_apply,fourier_eval_zero,Finset.prod_const_one,mul_one]
  rfl

/-- If every mixed Fourier coefficient involving a free coordinate
vanishes, independently adding Haar phases there preserves the joint law. -/
theorem map_free_shift (μ : ProbabilityMeasure (Tor (I ⊕ J)))
    (hμ : ∀ m : (I ⊕ J) → ℤ, m ∘ Sum.inl ≠ 0 →
      ∫ x, UnitAddTorus.mFourier m x ∂(μ : Measure _) = 0) :
    let ν := finiteTorusHaarProbabilityMeasure I
    Measure.map (freeShift (I := I) (J := J)) ((μ : Measure _).prod (ν : Measure _)) = (μ : Measure _) := by
  classical
  intro ν
  let ρ : ProbabilityMeasure (Tor (I ⊕ J) × Tor I) := ⟨(μ : Measure _).prod (ν : Measure _),inferInstance⟩
  let f := freeShift (I := I) (J := J)
  have hf : Measurable f := continuous_shift.measurable
  have he : ρ.map hf.aemeasurable = μ := by
    apply probabilityMeasure_ext_of_mFourier_integral_eq
    intro m
    rw [ProbabilityMeasure.toMeasure_map,integral_map hf.aemeasurable
      (UnitAddTorus.mFourier m).continuous.aestronglyMeasurable]
    change (∫ p, UnitAddTorus.mFourier m (freeShift p) ∂((μ : Measure _).prod (ν : Measure _))) = _
    simp_rw [character_shift]
    rw [integral_prod_mul,finiteTorusHaarProbabilityMeasure_mFourier_integral]
    by_cases h : m ∘ Sum.inl = 0
    · rw [if_pos h,mul_one]
    · rw [if_neg h,mul_zero,hμ m h]
  exact congrArg (fun η : ProbabilityMeasure (Tor (I ⊕ J)) => η.toMeasure) he

/-- A Haar bound on each fixed simulator fiber also bounds the full
limiting fit probability, with no independence between simulator phases. -/
theorem free_fiber_bound (μ : ProbabilityMeasure (Tor (I ⊕ J)))
    (hμ : ∀ m : (I ⊕ J) → ℤ, m ∘ Sum.inl ≠ 0 →
      ∫ x, UnitAddTorus.mFourier m x ∂(μ : Measure _) = 0)
    (A : Set (Tor (I ⊕ J))) (hA : MeasurableSet A) {b : ℝ} (hb : 0 ≤ b)
    (hsec : ∀ y, (finiteTorusHaarProbabilityMeasure I : Measure _).real
      ((fun u => freeShift (y,u)) ⁻¹' A) ≤ b) : (μ : Measure _).real A ≤ b := by
  let ν := finiteTorusHaarProbabilityMeasure I
  have h := measureReal_prod_le_of_forall_section_le (μ := (μ : Measure _)) (ν := (ν : Measure _))
    (hA.preimage continuous_shift.measurable) hb hsec
  rw [←map_free_shift μ hμ,Measure.real,Measure.map_apply continuous_shift.measurable hA]
  exact h

#print axioms free_fiber_bound
end
end GaloisForLFunctions.HTGeometry.LocalPatches.RepeatedSteps.Occupation
