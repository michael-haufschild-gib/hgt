import GaloisForLFunctions.HTGeometry.Quantum.GaussianPath.ReturnExcursions.CrossingWitnesses.Threshold.Coordinates
import GaloisForLFunctions.HTGeometry.Quantum.GaussianPath.ReturnExcursions.CrossingWitnesses.ScalarLine
import GaloisForLFunctions.HTGeometry.Quantum.GaussianPath.ReturnExcursions.CrossingWitnesses.DualLine

/-! # Exact linear tests for projective circuit error -/

open Matrix Metric
open scoped Matrix.Norms.L2Operator
namespace GaloisForLFunctions.HTGeometry.ReturnExcursions.CrossingWitnesses.Threshold
noncomputable section
variable {I : Type*} [Fintype I] [DecidableEq I] [Nonempty I]
private abbrev Mat (I : Type*) := Matrix I I ℂ

private theorem radial_nonneg {x : ℝ} (hx : x^2≤2) : 0≤x^2-x^4/4 := by
  rw [show x^2-x^4/4=x^2*(1-x^2/4) by ring]
  exact mul_nonneg (sq_nonneg _) (by linarith only [hx])

private theorem radial_strict {e a : ℝ} (he : 0≤e) (ha : e<a) (h₂ : a^2≤2) :
    e^2-e^4/4<a^2-a^4/4 := by
  have hs : e^2<a^2 := by simpa only [sq] using mul_self_lt_mul_self he ha
  have hp := mul_pos (sub_pos.mpr hs) (show 0<1-(a^2+e^2)/4 by linarith only [h₂,hs])
  nlinarith only [hp]

/-- A physical fit bounds every circuit-annihilating reading at the
optimal radius inside the unit disk. -/
private theorem radial_fit (U W : unitary (Mat I)) {z : ℂ} (hz : ‖z‖=1) {e : ℝ}
    (h₂ : e^2≤2) (hf : ‖U.val-z • W.val‖≤e) :
    ∃ c : ℂ, ‖U.val-c • W.val‖≤Real.sqrt (e^2-e^4/4) := by
  obtain ⟨p,hp,hn⟩ := phase_coordinates U W
  let r := 1-e^2/2
  have hr : 0≤r := by dsimp [r]; linarith only [h₂]
  refine ⟨(r:ℂ)*z,?_⟩
  rw [hn] at hf ⊢
  apply (pi_norm_le_iff_of_nonneg (Real.sqrt_nonneg _)).2
  intro i
  have hi := (norm_le_pi_norm (fun j => p j-z) i).trans hf
  change ‖p i-z‖≤e at hi
  apply (Real.le_sqrt (norm_nonneg _) (radial_nonneg h₂)).mpr
  rw [radial_chord (p i) z (hp i) hz r]
  have hh := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hi 2) hr
  dsimp only [r] at hh ⊢
  linarith only [hh]

/-- At any error below the semicircle threshold, the entire family of
contractive circuit-annihilating readings characterizes a fit exactly. -/
theorem fit_iff_readings (U W : unitary (Mat I)) {e : ℝ} (he : 0≤e) (h₂ : e^2<2) :
    (∃ z : ℂ, ‖z‖=1 ∧ ‖U.val-z • W.val‖≤e) ↔
      ∀ L : Mat I →L[ℂ] ℂ, ‖L‖≤1 → L W.val=0 → ‖L U.val‖≤Real.sqrt (e^2-e^4/4) := by
  constructor
  · rintro ⟨z,hz,hfit⟩ L hL hzero
    obtain ⟨c,hc⟩ := radial_fit U W hz h₂.le hfit
    have h := L.le_opNorm (U.val-c • W.val)
    rw [map_sub,map_smul,hzero,smul_zero,sub_zero] at h
    exact h.trans ((mul_le_mul hL hc (norm_nonneg _) zero_le_one).trans_eq (one_mul _))
  intro hall
  let f (z : ℂ) := ‖U.val-z • W.val‖
  have hf : Continuous f := (continuous_const.sub (continuous_id.smul continuous_const)).norm
  have hne : (sphere (0:ℂ) 1).Nonempty := ⟨1,mem_sphere_zero_iff_norm.mpr norm_one⟩
  obtain ⟨z,hz,hmin⟩ := (isCompact_sphere (0:ℂ) 1).exists_isMinOn hne hf.continuousOn
  refine ⟨z,mem_sphere_zero_iff_norm.mp hz,?_⟩
  by_contra! hlarge
  let a := min (f z) (Real.sqrt 2)
  have ha : e<a := lt_min hlarge ((Real.lt_sqrt he).mpr h₂)
  have ha₂ : a^2≤2 := (pow_le_pow_left₀ (he.trans ha.le) (min_le_right ..) 2).trans_eq
    (Real.sq_sqrt (by norm_num))
  let d := Real.sqrt (a^2-a^4/4)
  have hgap (c : ℂ) : d≤‖U.val-c • W.val‖ := by
    apply Real.sqrt_le_iff.mpr ⟨norm_nonneg _,?_⟩
    exact scalar_line_gap U W (he.trans_lt ha) (fun w hw =>
      (min_le_left ..).trans (hmin (mem_sphere_zero_iff_norm.mpr hw))) c
  obtain ⟨L,hL,hzero,hread⟩ := line_reading _ _ hgap
  have hbad : Real.sqrt (e^2-e^4/4)<d :=
    Real.sqrt_lt_sqrt (radial_nonneg h₂.le) (radial_strict he ha ha₂)
  exact (hall L hL hzero).not_gt (hbad.trans_le hread)

#print axioms fit_iff_readings
end
end GaloisForLFunctions.HTGeometry.ReturnExcursions.CrossingWitnesses.Threshold
