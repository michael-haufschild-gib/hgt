import GaloisForLFunctions.HTGeometry.Quantum.GaussianPath.PrescribedTimes.PhaseLaws.WeightedDecay
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Topology.Sequences

/-! # Fourier decay with a compact family of coupling-dependent phase shifts -/

open Filter MeasureTheory Set Topology
namespace GaloisForLFunctions.HTGeometry.SpectralJets.SelectedDates.AlgebraicCurves.SingleHarmonics
open PrescribedTimes.PhaseLaws
noncomputable section

/-- A compact parameter in the initial phase may vary with winding number.
The frequency and the phase shift may both use the entire same sample. -/
theorem compact_translation_decay {X Z : Type*} [MeasurableSpace X] [PseudoMetricSpace Z]
    (μ : Measure X) [IsFiniteMeasure μ] (A : X→ℝ) (hA : Measurable A) (hac : μ.map A≪volume)
    (g : Z→X→ℂ) (hm : ∀ z, Measurable (g z)) (hc : ∀ x, Continuous (fun z => g z x))
    (hunit : ∀ z x, ‖g z x‖=1) {B : Set Z} (hB : IsCompact B)
    (z : ℕ→Z) (hz : ∀ n, z n∈B) (T : ℕ→ℝ) (hT : Tendsto T atTop (cocompact ℝ)) :
    Tendsto (fun n => ∫ x, g (z n) x*oscillation (A x) (T n) ∂μ) atTop (𝓝 0) := by
  apply tendsto_of_subseq_tendsto
  intro u hu
  obtain ⟨c,_,v,hv,hc'⟩ := hB.tendsto_subseq (fun m => hz (u m))
  refine ⟨v,?_⟩
  let N (n : ℕ) := u (v n)
  let E (n : ℕ) (x : X) := oscillation (A x) (T (N n))
  have hE (n) : Measurable (E n) := by
    change Measurable (fun x => Complex.exp (-((T (N n)*A x:ℝ):ℂ)*Complex.I))
    fun_prop
  have hi (a : Z) (n : ℕ) : Integrable (fun x => g a x*E n x) μ :=
    (integrable_const (1:ℝ)).mono' ((hm a).mul (hE n)).aestronglyMeasurable (.of_forall fun x => by
      simp only [E,norm_mul,hunit,norm_oscillation,mul_one,le_refl])
  let F (n : ℕ) (x : X) := (g (z (N n)) x-g c x)*E n x
  have hlim : Tendsto (fun n => ∫ x, F n x ∂μ) atTop (𝓝 0) := by
    have h := tendsto_integral_of_dominated_convergence (μ:=μ) (F:=F) (f:=fun _ => (0:ℂ))
      (fun _ => (2:ℝ)) (fun n => (((hm _).sub (hm _)).mul (hE n)).aestronglyMeasurable)
      (integrable_const _) (fun n => .of_forall fun x => by
        have hsub := norm_sub_le (g (z (N n)) x) (g c x)
        simpa only [F,E,norm_mul,norm_oscillation,mul_one,hunit,one_add_one_eq_two] using hsub)
      (.of_forall fun x => by
        apply tendsto_zero_iff_norm_tendsto_zero.mpr
        simp only [F,E,norm_mul,norm_oscillation,mul_one]
        exact tendsto_zero_iff_norm_tendsto_zero.mp (tendsto_sub_nhds_zero_iff.mpr
          ((hc x).continuousAt.tendsto.comp hc')))
    simpa only [integral_zero] using h
  have hbase := (phase_weight_decay μ A hA hac (g c) (hm c) (hunit c)).comp
    (hT.comp (hu.comp hv.tendsto_atTop))
  have hall := hlim.add hbase
  rw [zero_add] at hall
  apply hall.congr
  intro n
  change (∫ x, (g (z (N n)) x-g c x)*E n x ∂μ)+(∫ x, g c x*E n x ∂μ)=_
  simp_rw [sub_mul]
  rw [integral_sub (hi _ _) (hi _ _),sub_add_cancel]

end
end GaloisForLFunctions.HTGeometry.SpectralJets.SelectedDates.AlgebraicCurves.SingleHarmonics
