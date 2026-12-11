import GaloisForLFunctions.HTGeometry.Quantum.CircuitWindows.PlateauConcentration.FixedError.PhysicalProfile
import GaloisForLFunctions.HTGeometry.Quantum.CircuitWindows.PlateauConcentration.FixedError.WindowMargin
import GaloisForLFunctions.HTGeometry.Quantum.CircuitWindows.AccuracyScales.TenthPlateau.PlateauLaw

/-! # Occupation of hard windows relative to the actual maximum atom -/

open Set Filter MeasureTheory Topology
open scoped Matrix.Norms.L2Operator
namespace GaloisForLFunctions.HTGeometry.PlateauConcentration.FixedError
open SharpOccupation PrescribedTimes.ResonantDraws AccuracyScales.TenthPlateau
noncomputable section
local instance : IsProbabilityMeasure (volume : Measure UnitAddCircle) := ⟨UnitAddCircle.measure_univ⟩

/-- Lower limiting fraction of entire symmetric 1/10-hard windows, uniformly
over translated observation records. -/
def hardWindowFractionLower {K : ℕ} (H : selfAdjoint (Register K)) (s : ℕ) (R b : ℝ) : Prop :=
  ∀ o : ℝ→ℝ, ∀ γ < b, ∀ᶠ T : ℝ in atTop,
    γ < volume.real (tenthPlateauCore H s 0 R ∩ Icc (o T) (o T+T))/T

/-- A measured hard tier controls the lower fraction of entire hard windows at
every discounted budget. A finite margin gives the displayed radius. -/
theorem gaussian_window_tiers :
    ∀ᵐ ω ∂pathPauliDisorderLaw, ∀ k j : ℕ,
      let K := k+3
      let d : ℕ := 2^K-1
      let L := 35*2^K
      let u := pathPauliDisorderShell ω (k+1)
      let H : selfAdjoint (Register K) := ⟨pathHamiltonian u,isSelfAdjoint_pathHamiltonian _⟩
      let radius (η : ℝ) := 2*η/(1+circuitHamiltonianSpectralWidth H)
      let expo (r : ℕ) := ((d-r:ℕ):ℝ)/(d:ℝ)
      let α (η : ℝ) := 1-affordablePhaseMass k j (1/10+η) ω
      (∀ η > 0, ∀ s r : ℕ, r < d → s+r*L ≤ j →
        hardWindowFractionLower H s (radius η) ((α η)^(expo r))) ∧
      ∀ b ∈ Ioo 0 (α 0), ∃ R > 0, ∀ s r : ℕ, r < d → s+r*L ≤ j →
        hardWindowFractionLower H s R (b^(expo r)) := by
  filter_upwards [PhaseBoundary.gaussian_uniform_affordable_fraction] with ω ho k j
  intro K d L u H radius expo α
  let e := (qubitConfigFin K).trans (prefixPhaseEnergyEquiv k)
  let V := hermitianEigenbasisUnitary H.2.isHermitian
  let M (s : ℕ) (η : ℝ) := affordablePhaseMass k s (1/10+η) ω
  have hW := circuitHamiltonianSpectralWidth_nonneg H
  have hden : 0 < 1+circuitHamiltonianSpectralWidth H := by linarith only [hW]
  have hwin (η : ℝ) (hη : 0 < η) (s r : ℕ) (hr : r < d) (hs : s+r*L ≤ j) :
      hardWindowFractionLower H s (radius η) ((α η)^(expo r)) := by
    have hK : 2 ≤ K := by dsimp [K]; omega
    have hmon : M (s+r*L) η ≤ M j η := by
      apply measureReal_mono _ (measure_ne_top _ _)
      intro x hx
      obtain ⟨z,hz,C,hC,hfit⟩ := (mem_projectiveContinuousCircuitCaptureTarget_iff ..).mp hx
      exact (mem_projectiveContinuousCircuitCaptureTarget_iff ..).mpr ⟨z,hz,C,by omega,hfit⟩
    have htail := (spectral_plane_profile hK e V (1/10+η) s r hr).2
    have hM : 0 ≤ 1-M s η := sub_nonneg.mpr measureReal_le_one
    have hα : 0 ≤ α η := sub_nonneg.mpr measureReal_le_one
    have hD : 0 < (d:ℝ) := by exact_mod_cast (show 0 < d by omega)
    have hR : 0 < ((d-r:ℕ):ℝ) := by exact_mod_cast Nat.sub_pos_of_lt hr
    have hq : 0 ≤ expo r := div_nonneg hR.le hD.le
    have hτ : (α η)^(expo r) ≤ 1-M s η := by
      have hp := Real.rpow_le_rpow hα ((sub_le_sub_left hmon 1).trans htail) hq
      change (α η)^(expo r) ≤ ((1-M s η)^((d:ℝ)/((d-r:ℕ):ℝ)))^(expo r) at hp
      rwa [←Real.rpow_mul hM,show ((d:ℝ)/((d-r:ℕ):ℝ))*(expo r)=1 by
        dsimp only [expo]; field_simp,Real.rpow_one] at hp
    let A := (visitSet H s (1/10+η))ᶜ
    have hsub : A ⊆ tenthPlateauCore H s 0 (radius η) := by
      intro t ht u hu n hn
      have hwidth : circuitHamiltonianSpectralWidth H * |t+u-t| ≤ 2*η := by
        rw [add_sub_cancel_left]
        have h1 := (le_div_iff₀ hden).mp hu
        nlinarith only [h1,abs_nonneg u]
      have hnot := hard_center_window H s ht (t+u) hwidth
      by_contra! hsmall
      obtain ⟨z,hz,C,hC,hfit⟩ := hn
      exact hnot ⟨z,hz,C,hC.trans (by omega),hfit⟩
    intro o γ hγ
    have ht := hard_center_fraction H s (1/10+η) o (ho k s (1/10+η) o)
    filter_upwards [ht.eventually_const_lt (hγ.trans_le hτ),eventually_gt_atTop (0:ℝ)] with T hT hpos
    exact hT.trans_le (div_le_div_of_nonneg_right (measureReal_mono (inter_subset_inter_left _ hsub)
      (measure_ne_top_of_subset inter_subset_right measure_Icc_lt_top.ne)) hpos.le)
  refine ⟨hwin,?_⟩
  intro b hb
  have hb' : b < 1-volume.real (projectiveContinuousCircuitCaptureTarget e V j (1/10)) := by
    change b < 1-affordablePhaseMass k j (1/10) ω
    simpa only [α,add_zero] using hb.2
  obtain ⟨η,hη,hmass⟩ := exists_hard_mass_margin e V j (1/10) hb'
  refine ⟨radius η,div_pos (mul_pos two_pos hη) hden,?_⟩
  intro s r hr hs o γ hγ
  have he : 0 ≤ expo r := div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)
  exact hwin η hη s r hr hs o γ (hγ.trans_le (Real.rpow_le_rpow hb.1.le hmass.le he))

/-- At any explicit margin η, the hard mass at the predecessor of the true
maximum gives a lower occupation bound for entire windows of radius 2η/(1+W).
Every strict discount of the original maximum atom works at some positive
common window radius. -/
theorem gaussian_fixed_error_hard_windows :
    ∀ᵐ ω ∂pathPauliDisorderLaw, ∀ k : ℕ,
      let K := k+3
      let d : ℕ := 2^K-1
      let L := 35*2^K
      let u := pathPauliDisorderShell ω (k+1)
      let H : selfAdjoint (Register K) := ⟨pathHamiltonian u,isSelfAdjoint_pathHamiltonian _⟩
      let radius (η : ℝ) := 2*η/(1+circuitHamiltonianSpectralWidth H)
      let expo (r : ℕ) := ((d-r:ℕ):ℝ)/(d:ℝ)
      ∃ m > 0, IsRecurrentOrbitCircuitMaximumAt H (1/10) m ∧
        let α (η : ℝ) := 1-affordablePhaseMass k (m-1) (1/10+η) ω
        0 < α 0 ∧
        (∀ η > 0, ∀ s r : ℕ, r < d → s+r*L < m →
          hardWindowFractionLower H s (radius η) ((α η)^(expo r))) ∧
        ∀ b ∈ Ioo 0 (α 0), ∃ R > 0, ∀ s r : ℕ, r < d → s+r*L < m →
          hardWindowFractionLower H s R (b^(expo r)) := by
  filter_upwards [gaussian_fixed_error_gate_profile,gaussian_window_tiers,
    PhaseBoundary.gaussian_uniform_affordable_fraction] with ω hw htiers ho k
  intro K d L u H radius expo
  obtain ⟨m,F,hm0,hm,_,hocc,hfull,_,_,_⟩ := hw k
  refine ⟨m,hm0,hm,?_⟩
  intro α
  have hzero : F (m-1) = affordablePhaseMass k (m-1) (1/10) ω :=
    tendsto_nhds_unique (hocc (m-1) (fun _ => 0)) (ho k (m-1) (1/10) (fun _ => 0))
  have ha : 0 < α 0 := by
    change 0 < 1-affordablePhaseMass k (m-1) (1/10+0) ω
    rw [add_zero,←hzero]
    apply sub_pos.mpr (lt_of_le_of_ne (hfull _).2.1 ?_)
    intro hh
    have := (hfull (m-1)).2.2.mp hh
    omega
  obtain ⟨hwindow,hbuffer⟩ := htiers k (m-1)
  refine ⟨ha,fun η hη s r hr hs => hwindow η hη s r hr (show s+r*L ≤ m-1 by omega),?_⟩
  intro b hb
  obtain ⟨R,hR,h⟩ := hbuffer b hb
  exact ⟨R,hR,fun s r hr hs => h s r hr (show s+r*L ≤ m-1 by omega)⟩

#print axioms gaussian_fixed_error_hard_windows
end
end GaloisForLFunctions.HTGeometry.PlateauConcentration.FixedError
