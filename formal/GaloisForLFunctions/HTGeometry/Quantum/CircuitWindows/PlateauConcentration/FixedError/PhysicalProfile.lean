import GaloisForLFunctions.HTGeometry.Quantum.CircuitWindows.PlateauConcentration.FixedError.SpectralPlanes
import GaloisForLFunctions.HTGeometry.Quantum.GaussianPath.PrescribedTimes.ResonantDraws.JointSpeeds.ScalarProbes
import GaloisForLFunctions.HTGeometry.Quantum.GaussianPath.PrescribedTimes.ResonantDraws.JointSpeeds.OrbitMaximum.Statistic

/-! # Fixed-error orbit occupation between the scalar tier and the actual maximum -/

open Set Filter MeasureTheory Topology
open scoped Matrix.Norms.L2Operator
namespace GaloisForLFunctions.HTGeometry.PlateauConcentration.FixedError
open PrescribedTimes PrescribedTimes.ResonantDraws PrescribedTimes.JointSpeeds SharpOccupation
noncomputable section
local instance : IsProbabilityMeasure (volume : Measure UnitAddCircle) := ⟨UnitAddCircle.measure_univ⟩

/-- At physical error 1/10 every budget below the recurrent maximum gains a
positive fraction within one eigenline-rotation budget. Multiple steps give a
power bound on the actual maximum atom from every lower hard tier. -/
theorem gaussian_fixed_error_gate_profile :
    ∀ᵐ ω ∂pathPauliDisorderLaw, ∀ k : ℕ,
      let K := k+3
      let d : ℕ := 2^K-1
      let L := 35*2^K
      let q (r : ℕ) := (d:ℝ)/((d-r:ℕ):ℝ)
      let u := pathPauliDisorderShell ω (k+1)
      let H : selfAdjoint (Register K) := ⟨pathHamiltonian u,isSelfAdjoint_pathHamiltonian _⟩
      ∃ (m : ℕ) (F : ℕ → ℝ), 0 < m ∧ IsRecurrentOrbitCircuitMaximumAt H (1/10) m ∧
        F 0 = ((2^K:ℕ):ℝ)*physicalArc (1/10)^d ∧
        (∀ s, ∀ a : ℝ→ℝ, Tendsto (fun T => visitFraction H s (1/10) (a T) (a T+T)) atTop (𝓝 (F s))) ∧
        (∀ s, 0 < F s ∧ F s ≤ 1 ∧ (F s = 1 ↔ m ≤ s)) ∧
        (∀ s r : ℕ, r < d → F s ≤ F (s+r*L)^(q r) ∧ 1-F (s+r*L) ≤ (1-F s)^(q r)) ∧
        (∀ s < m, F s < F (s+L)) ∧
        (∀ s r : ℕ, r < d → s+r*L < m → 0 < 1-F (m-1) ∧ 1-F (m-1) ≤ (1-F s)^(q r)) := by
  have hu := ae_all_iff.mpr (fun k => ae_all_iff.mpr (fun s =>
    unit_fraction_iff_orbitBudget k s (1/10)))
  have hε : (1/10 : ℝ) ∈ Ioo 0 (Real.sqrt 2) := ⟨by norm_num, (Real.lt_sqrt (by norm_num)).mpr (by norm_num)⟩
  have hscalar := ae_all_iff.mpr (fun k => scalar_phase_mass k hε)
  filter_upwards [PhaseBoundary.gaussian_uniform_affordable_fraction,hu,hscalar] with ω hω hu hscalar k
  intro K d L q u H
  let e := (qubitConfigFin K).trans (prefixPhaseEnergyEquiv k)
  let V := hermitianEigenbasisUnitary H.2.isHermitian
  let F (s : ℕ) := volume.real (projectiveContinuousCircuitCaptureTarget e V s (1/10))
  have hK : 2 ≤ K := by dsimp only [K]; omega
  have hd : 2 ≤ d := by
    have hpow := Nat.pow_le_pow_right (by decide : 0 < 2) hK
    dsimp only [d]
    omega
  have hq : 1 < q 1 := by
    change 1 < (d:ℝ)/((d-1:ℕ):ℝ)
    rw [one_lt_div (by exact_mod_cast (show 0 < d-1 by omega))]
    exact_mod_cast (show d-1 < d by omega)
  obtain ⟨m,hm⟩ := twoLocal_exists_recurrent_maximum_at hK H (hasPauliWeightAtMost_pathHamiltonian u _)
    (1/10) (by norm_num)
  have hcap (s : ℕ) : F s = 1 ↔ m ≤ s :=
    (hu k s).trans (orbitBudget_iff_maximum_le u (1/10) hm)
  have hmono {s j : ℕ} (hsj : s ≤ j) : F s ≤ F j := by
    apply measureReal_mono _ (measure_ne_top _ _)
    intro x hx
    obtain ⟨c,hc,C,hC,he⟩ := (mem_projectiveContinuousCircuitCaptureTarget_iff ..).mp hx
    exact (mem_projectiveContinuousCircuitCaptureTarget_iff ..).mpr ⟨c,hc,C,hC.trans hsj,he⟩
  have hzero : F 0 = ((2^K:ℕ):ℝ)*physicalArc (1/10)^d := hscalar k
  have hpos (s : ℕ) : 0 < F s := by
    apply lt_of_lt_of_le _ (hmono (Nat.zero_le s))
    rw [hzero]
    exact mul_pos (by positivity) (pow_pos (physicalArc_spec hε.1 hε.2).1.1 _)
  have hone (s : ℕ) : F s ≤ 1 := measureReal_le_one
  have hhard (s : ℕ) (hs : s < m) : F s < 1 := lt_of_le_of_ne (hone s) (fun h => hs.not_ge ((hcap s).mp h))
  have hmpos : 0 < m := by
    let D : ℕ := 2^K
    have hD : 0 < D := Nat.two_pow_pos K
    have hcount : D ≤ 2^d := by
      have hpow : d < 2^d := Nat.lt_two_pow_self
      change D-1 < 2^d at hpow
      omega
    have hx := (physicalArc_spec hε.1 hε.2).1
    have hxp := pow_lt_pow_left₀ hx.2 hx.1.le (show d ≠ 0 by omega)
    have hsmall : F 0 < 1 := by
      rw [hzero]
      refine (mul_lt_mul_of_pos_left hxp (by exact_mod_cast hD)).trans_le ?_
      rw [one_div_pow, ←div_eq_mul_one_div, div_le_one (by positivity)]
      exact_mod_cast hcount
    by_contra! he
    exact hsmall.ne ((hcap 0).mpr he)
  have hstep (s r : ℕ) (hr : r<d) := spectral_plane_profile hK e V (1/10) s r hr
  refine ⟨m,F,hmpos,hm,hzero,fun s a => hω k s (1/10) a,fun s => ⟨hpos s,hone s,hcap s⟩,hstep,?_,?_⟩
  · intro s hs
    have hlt := Real.rpow_lt_self_of_lt_one (sub_pos.mpr (hhard s hs))
      (sub_lt_self 1 (hpos s)) hq
    have h := (hstep s 1 (by omega)).2.trans_lt hlt
    simpa only [one_mul,sub_lt_sub_iff_left] using h
  · intro s r hrd hr
    exact ⟨sub_pos.mpr (hhard _ (by omega)),
      (sub_le_sub_left (hmono (by omega : s+r*L ≤ m-1)) 1).trans (hstep s r hrd).2⟩

#print axioms gaussian_fixed_error_gate_profile
end
end GaloisForLFunctions.HTGeometry.PlateauConcentration.FixedError
