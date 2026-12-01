import GaloisForLFunctions.HTGeometry.Quantum.CircuitWindows.PhaseFluctuations.CircuitCorrelations.Minimizers
import GaloisForLFunctions.HTGeometry.Quantum.CircuitWindows.PhaseFluctuations.MaximumMean
import GaloisForLFunctions.HTGeometry.ProjectiveSpectralRandomizedCircuitHardIntervalLaw
import Mathlib.MeasureTheory.Integral.Average

/-! # Simultaneous phase correlations controlled by the Haar mean squared error -/

open Matrix Finset MeasureTheory
open scoped Matrix.Norms.L2Operator
namespace GaloisForLFunctions.HTGeometry.PhaseFluctuations.CircuitCorrelations
open CircuitSynthesis.PauliAverages.Sampling
noncomputable section
private abbrev Reg (K : ℕ) := Matrix (Fin K → Bool) (Fin K → Bool) ℂ
private abbrev Tor (d : ℕ) := Fin d → UnitAddCircle
local instance : IsProbabilityMeasure (volume : Measure UnitAddCircle) := ⟨UnitAddCircle.measure_univ⟩
variable {X : Type*} [Fintype X] [Nonempty X] {d : ℕ}

/-- Some translate of any finite family of phases has empirical mean
at most the Haar mean. No independence of the sampled phases is required. -/
theorem translate_mean (g : X → Tor d) (f : Tor d → ℝ) (hf : Continuous f) :
    ∃ a, (Fintype.card X:ℝ)⁻¹*(∑ x, f (a+g x))≤∫ y, f y := by
  let h (x : X) (a : Tor d) := f (a+g x)
  have hi (x : X) : Integrable (h x) volume :=
    (hf.comp (continuous_id.add continuous_const)).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have hs := integrable_finsetSum univ (fun x _ => hi x)
  obtain ⟨a,ha⟩ := exists_le_integral (hs.const_mul (Fintype.card X:ℝ)⁻¹)
  refine ⟨a,ha.trans_eq ?_⟩
  change (∫ a, (Fintype.card X:ℝ)⁻¹*∑ x, h x a)=_
  rw [integral_const_mul,integral_finsetSum _ (fun x _ => hi x)]
  simp only [h,integral_add_right_eq_self,sum_const,card_univ,nsmul_eq_mul]
  rw [←mul_assoc,inv_mul_cancel₀ (by exact_mod_cast Fintype.card_ne_zero (α:=X)),one_mul]

/-- In any physical eigenbasis one family of optimal circuits on a
translated grid controls every displacement in that grid. All bounds
use the Haar mean on the whole phase torus. -/
theorem haar_phase_correlations {K : ℕ} [AddGroup X] (g : X →+ Tor d)
    (e : (Fin K → Bool) ≃ Fin (d+1)) (V : unitary (Reg K)) (s : ℕ) :
    let D := projectiveSpectralUnitary e V
    let dist (y : Tor d) := Metric.infDist (D y).val (phaseCircuitMatrixImageAtMost K s)
    ∃ a : Tor d, ∃ A : X → unitary (Reg K),
      (∀ x, (A x).val∈phaseCircuitMatrixImageAtMost K s ∧
        ‖(D (a+g x)).val-(A x).val‖=dist (a+g x)) ∧
      (Fintype.card X:ℝ)⁻¹*(∑ x, dist (a+g x)^2)≤(∫ y, dist y^2) ∧
      let T := matrixMean (fun x => (A x).val*star (D (a+g x)).val)
      ∀ z, let F := matrixMean (fun x => (A (z+x)).val*star (A x).val)
        ‖F-(D (g z)).val-(T*(D (g z)).val-(D (g z)).val*T)‖≤2*(∫ y, dist y^2) := by
  intro D dist
  have hc : Continuous dist :=
    (Metric.continuous_infDist_pt _).comp (continuous_projectiveSpectralMatrix e V)
  obtain ⟨a,ha⟩ := translate_mean g (fun y => dist y^2) (hc.pow 2)
  have hm (z x : X) : D (a+g (z+x))=D (g z)*D (a+g x) := by
    apply Subtype.ext
    change projectiveSpectralMatrix e V _=projectiveSpectralMatrix e V _*projectiveSpectralMatrix e V _
    rw [phase_mul,map_add]
    congr 1
    abel
  obtain ⟨A,hA,hF⟩ := finite_phase_correlations (fun x => D (a+g x)) (fun z => D (g z)) hm s
  exact ⟨a,A,hA,ha,fun z => (hF z).trans (mul_le_mul_of_nonneg_left ha (by norm_num))⟩

#print axioms haar_phase_correlations
end
end GaloisForLFunctions.HTGeometry.PhaseFluctuations.CircuitCorrelations
