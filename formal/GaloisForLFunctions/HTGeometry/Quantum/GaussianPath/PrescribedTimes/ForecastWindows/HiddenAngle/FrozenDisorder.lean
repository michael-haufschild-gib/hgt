import GaloisForLFunctions.HTGeometry.Quantum.GaussianPath.PrefixCoordinates
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

/-! # Rotating two infinite frozen Gaussian disorders with one common angle -/

open MeasureTheory ProbabilityTheory Real
namespace GaloisForLFunctions.HTGeometry.PrescribedTimes.HiddenAngle
noncomputable section

abbrev disorderPairs := pathPauliDisorderLaw.prod pathPauliDisorderLaw

/-- An entire mixed disorder is fixed before its Hamiltonian evolves. -/
def mixedDisorder (u : ℝ) (p : PathPauliDisorder × PathPauliDisorder) : PathPauliDisorder :=
  fun i => cos u * p.1 i + sin u * p.2 i

theorem measurable_mixedDisorder :
    Measurable (fun z : ℝ × (PathPauliDisorder × PathPauliDisorder) => mixedDisorder z.1 z.2) := by
  unfold mixedDisorder
  fun_prop

private theorem scalar_reading (u : ℝ) :
    let γ := gaussianReal 0 1
    MeasurePreserving (fun z : ℝ×ℝ => cos u*z.1+sin u*z.2) (γ.prod γ) γ := by
  intro γ
  let v (c : ℝ) : NNReal := NNReal.mk (c^2) (sq_nonneg c)
  have scale (c : ℝ) : MeasurePreserving (fun z : ℝ => c*z) γ (gaussianReal 0 (v c)) := by
    refine ⟨by fun_prop,?_⟩
    simp only [γ,gaussianReal_map_const_mul,mul_zero,mul_one,v]
  have h := gaussianReal_add_gaussianReal_of_indepFun
    (indepFun_prod (μ:=γ) (ν:=γ) (X:=fun z : ℝ => cos u*z) (Y:=fun z : ℝ => sin u*z)
      (by fun_prop) (by fun_prop))
    ((scale _).comp (measurePreserving_fst (μ:=γ) (ν:=γ))).map_eq
    ((scale _).comp (measurePreserving_snd (μ:=γ) (ν:=γ))).map_eq
  have hv : v (cos u)+v (sin u)=1 := NNReal.eq (Real.cos_sq_add_sin_sq u)
  rw [zero_add,hv] at h
  exact ⟨by fun_prop,h⟩

/-- At every fixed angle the law of the whole mixed chain is the original
infinite product law. Finite restrictions retain the same shared angle. -/
theorem mixedDisorder_law (u : ℝ) :
    MeasurePreserving (mixedDisorder u) disorderPairs pathPauliDisorderLaw := by
  let γ := gaussianReal 0 1
  let J := ℕ × PathPauliDirections
  have hmix : Measurable (mixedDisorder u) := by unfold mixedDisorder; fun_prop
  refine ⟨hmix,((Measure.isProjectiveLimit_infinitePi (fun _ : J => γ)).unique ?_).symm⟩
  intro I
  have hres : MeasurePreserving I.restrict pathPauliDisorderLaw (Measure.pi fun _ : I => γ) :=
    ⟨Finset.measurable_restrict _,Measure.infinitePi_map_restrict _⟩
  let pack := (measurePreserving_arrowProdEquivProdArrow ℝ ℝ I (fun _ => γ) (fun _ => γ)).symm
  have hcoord := measurePreserving_pi (fun _ : I => γ.prod γ) (fun _ => γ)
    (f:=fun _ z => cos u*z.1+sin u*z.2) (fun _ => scalar_reading u)
  letI : IsProbabilityMeasure pathPauliDisorderLaw := by unfold pathPauliDisorderLaw; infer_instance
  rw [Measure.map_map (Finset.measurable_restrict I) hmix]
  exact (hcoord.comp (pack.comp (hres.prod hres))).map_eq

/-- A conull property of an infinite physical draw holds at almost every
angle of almost every frozen circle. The property need only be completed
measurable, since its exceptional set has a measurable null cover. -/
theorem ae_angles_of_ae_disorder {Q : PathPauliDisorder → Prop} (hQ : ∀ᵐ ω ∂pathPauliDisorderLaw, Q ω) :
    ∀ᵐ p ∂disorderPairs, ∀ᵐ u ∂(volume : Measure ℝ), Q (mixedDisorder u p) := by
  let B := {ω | ¬Q ω}
  let Z := toMeasurable pathPauliDisorderLaw B
  have hmZ : MeasurableSet Z := measurableSet_toMeasurable _ _
  have hn : pathPauliDisorderLaw Z=0 := (measure_toMeasurable B).trans (ae_iff.mp hQ)
  have hm := hmZ.compl.preimage measurable_mixedDisorder
  letI : IsProbabilityMeasure pathPauliDisorderLaw := by unfold pathPauliDisorderLaw; infer_instance
  have hcol : ∀ᵐ u ∂(volume : Measure ℝ), ∀ᵐ p ∂disorderPairs, mixedDisorder u p∉Z :=
    Filter.Eventually.of_forall fun u => (mixedDisorder_law u).quasiMeasurePreserving.ae
      (measure_eq_zero_iff_ae_notMem.mp hn)
  filter_upwards [(Measure.ae_ae_comm (μ:=volume) (ν:=disorderPairs)
    (p:=fun u p => mixedDisorder u p∉Z) hm).mp hcol] with p hp
  exact hp.mono fun u hu => Classical.byContradiction fun he => hu (subset_toMeasurable _ _ he)

#print axioms mixedDisorder_law
#print axioms ae_angles_of_ae_disorder
end
end GaloisForLFunctions.HTGeometry.PrescribedTimes.HiddenAngle
