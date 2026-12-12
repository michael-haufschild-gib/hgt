import GaloisForLFunctions.HTGeometry.Quantum.GaussianPath.SpectralJets.MomentResponse.LinearSections.Winding.Clocks
import GaloisForLFunctions.HTGeometry.Quantum.GaussianPath.SpectralJets.MomentResponse.LinearSections.Winding.Averaging
import GaloisForLFunctions.HTGeometry.Quantum.GaussianPath.SpectralJets.MomentResponse.LinearSections.Orbit.Windows

/-! # Physical visits on intervals in a spectral clock

Positive dilation cancels between the clock rate and the date.
The field is rescaled before applying the fixed-window test. -/

open MeasureTheory Filter Set
open scoped Matrix.Norms.L2Operator
namespace GaloisForLFunctions.HTGeometry.SpectralJets.MomentResponse.LinearSections.Winding
noncomputable section
open FiniteDates Dephasing.PairedFields OrderedResponse Repulsion UniformResponse
open Orbit SharpOccupation PrescribedTimes
variable {n : ℕ}

def event (c : Reading n) (u : ℝ) : Set (Coeff n) :=
  {x | 2 ≤ clock c x ∧ ∃ t : ℝ, t*clock c x ∈ Icc u (u+width (n+2)/8) ∧
    t ∈ visitSet (generator x) (budget (n+2)) (1/10)}

private theorem convert_date (x : Coeff n) (a t : ℝ) :
    t ∈ visitSet (generator (a • x)) (budget (n+2)) (1/10) ↔
      a*t ∈ visitSet (generator x) (budget (n+2)) (1/10) := by
  simp only [visitSet,mem_setOf_eq,generator_scale,unitaryEvolution_smul_generator]

theorem measurable_event (c : Reading n) (u : ℝ) : MeasurableSet (event c u) := by
  let g (x : Coeff n) := (max 1 (clock c x))⁻¹
  let f (x : Coeff n) (i : PrefixIndex n) := (g x • x) (pathCoeffEquiv n i)
  have hg : Continuous g :=
    (continuous_const.max (continuous_clock c)).inv₀
      (fun x => (zero_lt_one.trans_le (le_max_left _ _)).ne')
  have hf : Continuous f := continuous_pi fun i =>
    (continuous_apply (pathCoeffEquiv n i)).comp (hg.smul continuous_id)
  have hn (x : Coeff n) : numberedGenerator n (f x) = (generator (g x • x)).val :=
    numberedGenerator_shell (WithLp.toLp 2 (g x • x))
  let S := prescribedWindowEvent n (budget (n+2)) u (width (n+2)/8)
  have he : event c u = {x | 2 ≤ clock c x} ∩ f ⁻¹' S := by
    ext x
    refine and_congr_right fun h => ?_
    have h₁ : 1 ≤ clock c x := by linarith only [h]
    have h₀ := zero_lt_one.trans_le h₁
    have heq : g x = (clock c x)⁻¹ := by simp only [g,max_eq_right h₁]
    constructor
    · rintro ⟨t,ht,hfit⟩
      refine ⟨_,ht,?_⟩
      rw [hn]
      apply (convert_date x (g x) _).mpr
      rwa [heq,mul_comm t,inv_mul_cancel_left₀ h₀.ne']
    · rintro ⟨v,hv,hfit⟩
      rw [hn] at hfit
      refine ⟨g x*v,?_,(convert_date x (g x) v).mp hfit⟩
      rwa [heq,mul_comm _ v,mul_assoc,inv_mul_cancel₀ h₀.ne',mul_one]
  rw [he]
  exact (measurableSet_le measurable_const (continuous_clock c).measurable).inter
    ((measurable_prescribedWindowEvent ..).preimage hf.measurable)

theorem move_event (c : Reading n) (u ρ : ℝ) (x y : Coeff n)
    (h : move ρ (fun i => (x i,y i)) ∈ event c u) :
    x+ρ • y ∈ event c u := by
  rw [moved] at h
  obtain ⟨hh,v,hv,hf⟩ := h
  have hp := normalize_pos ρ
  rw [clock_smul _ _ hp] at hh hv
  have hc : 0 ≤ clock c (x+ρ • y) := nonneg_of_mul_nonneg_right
    (by linarith only [hh] : 0 ≤ normalize ρ*clock c (x+ρ • y)) hp
  refine ⟨hh.trans (mul_le_of_le_one_left hc (normalize_le _)),
    normalize ρ*v,?_,(convert_date _ _ _).mp hf⟩
  rwa [mul_comm (normalize ρ) v,mul_assoc]

#print axioms measurable_event
#print axioms move_event

end
end GaloisForLFunctions.HTGeometry.SpectralJets.MomentResponse.LinearSections.Winding
