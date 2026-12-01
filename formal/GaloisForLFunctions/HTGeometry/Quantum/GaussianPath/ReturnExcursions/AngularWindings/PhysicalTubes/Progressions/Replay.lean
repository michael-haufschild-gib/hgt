import GaloisForLFunctions.HTGeometry.Quantum.GaussianPath.ReturnExcursions.AngularWindings.PhysicalTubes.Progressions.Laboratory
import GaloisForLFunctions.HTGeometry.Quantum.CircuitWindows.TrajectoryProfiles.ScalarDistance
import GaloisForLFunctions.HTGeometry.Quantum.GaussianPath.PrecisionReturns.FirstVisit

/-! # A three-date fit recovers every budget's distance profile -/

open Matrix Set Real
open scoped Matrix.Norms.L2Operator
namespace GaloisForLFunctions.HTGeometry.ReturnExcursions.AngularWindings.PhysicalTubes.Progressions
open SharpOccupation PrecisionReturns
noncomputable section
private abbrev Reg (K : ℕ) := Matrix (Fin K → Bool) (Fin K → Bool) ℂ
variable {K : ℕ}

private theorem translate_empty (H : selfAdjoint (Reg K)) (b d : ℝ) {e : ℝ}
    (hd : HasProjectiveCircuitApproximation K e 0 (unitaryEvolution H.val d)) :
    b+d∈laboratoryDates H ⟨unitaryEvolution H.val b,unitaryEvolution_mem_unitary H.2 b⟩ e := by
  obtain ⟨z,hz,C,hC,hfit⟩ := hd
  rw [zeroGateCircuit_eval C hC] at hfit
  have hb := unitaryEvolution_mem_unitary H.2 b
  have he := unitaryEvolution_sub_mul H (b+d) b
  rw [add_sub_cancel_left] at he
  refine ⟨z,hz,?_⟩
  change ‖unitaryEvolution H.val (b+d)-z • unitaryEvolution H.val b‖≤e
  rw [←he,show z • unitaryEvolution H.val b=(z • (1:Reg K))*unitaryEvolution H.val b by
    rw [Matrix.smul_mul,one_mul],←sub_mul,CStarRing.norm_mul_mem_unitary _ hb]
  exact hfit

/-- A common target at three successive dates exists exactly when the lag
fits the empty circuit. In the reverse direction the middle evolution
itself is a valid target at the same error. -/
theorem three_iff_scalar (H : selfAdjoint (Reg K)) {e : ℝ}
    (he : e∈Ioo (0:ℝ) (sqrt 2)) (hx : 4*physicalArc e<1) (a h : ℝ) :
    (∃ W : unitary (Reg K), ∀ j : ℕ, j≤2 → a+(j:ℝ)*h∈laboratoryDates H W e) ↔
      HasProjectiveCircuitApproximation K e 0 (unitaryEvolution H.val h) := by
  constructor
  · rintro ⟨W,hW⟩
    have hs := laboratory_progression H W he hx a h 2 (by decide) hW
    rw [Nat.cast_ofNat,show 2*physicalArc e/2=physicalArc e by ring,(physicalArc_spec he.1 he.2).2] at hs
    obtain ⟨z,hz,hfit⟩ := hs
    exact ⟨z,hz,TwoQubitCircuit.one K,le_rfl,by simpa only [TwoQubitCircuit.one_eval] using hfit⟩
  intro hh
  let W : unitary (Reg K) := ⟨unitaryEvolution H.val (a+h),unitaryEvolution_mem_unitary H.2 _⟩
  refine ⟨W,fun j hj => ?_⟩
  interval_cases j
  · have hl := translate_empty H (a+h) (-h) (hh.neg_time H)
    rw [show a+h+ -h=a by ring] at hl
    simpa only [Nat.cast_zero,zero_mul,add_zero] using hl
  · norm_num only [Nat.cast_one,one_mul]
    exact ⟨1,norm_one,by simp only [W,one_smul,sub_self,norm_zero]; exact he.1.le⟩
  · have hr := translate_empty H (a+h) h hh
    rw [show a+h+h=a+(2:ℝ)*h by ring] at hr
    exact hr

/-- Three observations against one target characterize uniform replay
of every physical circuit-distance profile to the same error. -/
theorem three_iff_profile (H : selfAdjoint (Reg K)) {e : ℝ}
    (he : e∈Ioo (0:ℝ) (sqrt 2)) (hx : 4*physicalArc e<1) (a h : ℝ) :
    (∃ W : unitary (Reg K), ∀ j : ℕ, j≤2 → a+(j:ℝ)*h∈laboratoryDates H W e) ↔
      ∀ t : ℝ, ∀ s : ℕ, |orbitCircuitDistance H s (h+t)-orbitCircuitDistance H s t|≤e := by
  rw [three_iff_scalar H he hx]
  simpa only [zero_add,sub_zero] using (TrajectoryProfiles.profile_replay_iff_scalar H h 0 e).symm

#print axioms three_iff_profile
end
end GaloisForLFunctions.HTGeometry.ReturnExcursions.AngularWindings.PhysicalTubes.Progressions
