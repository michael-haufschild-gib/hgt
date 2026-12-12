import GaloisForLFunctions.HTGeometry.Quantum.CircuitWindows.PlateauConcentration.MixedDistance.Cells
import GaloisForLFunctions.HTGeometry.Quantum.CircuitWindows.PlateauConcentration.RepairProfile

/-! # Two gate-count quantiles on the same eigenbasis

Each exceptional phase is paid for by one exact eigenline
rotation. All remaining phase errors enter through their maximum. -/

open MeasureTheory Set Matrix Filter
open scoped Matrix.Norms.L2Operator ENNReal
namespace GaloisForLFunctions.HTGeometry.PlateauConcentration.MixedDistance
noncomputable section
local instance : IsProbabilityMeasure (volume : Measure UnitAddCircle) :=
  ⟨UnitAddCircle.measure_univ⟩
variable {K q d : ℕ}
open private repair spectral_chord from GaloisForLFunctions.HTGeometry.Quantum.CircuitWindows.PlateauConcentration.RepairProfile
open DiagonalSynthesis.MultiplexedPhases
abbrev Reg (K : ℕ) := Fin K → Bool
variable (e : Reg K ≃ Fin (d+1)) (V : unitaryGroup (Reg K) ℂ)

def occupied (s : ℕ) (ε : ℝ) := volume.real (projectiveContinuousCircuitCaptureTarget e V s ε)

def repairCost (K q r : ℕ) : ℕ := q*r*(35*2^K)

theorem occupied_nonneg (s : ℕ) (ε : ℝ) : 0 ≤ occupied e V s ε := measureReal_nonneg

theorem occupied_mono {s t : ℕ} {ε η : ℝ} (hs : s ≤ t) (he : ε ≤ η) :
    occupied e V s ε ≤ occupied e V t η := by
  refine measureReal_mono ?_ (measure_ne_top _ _)
  intro z hz
  obtain ⟨a,ha,C,hC,hfit⟩ := (mem_projectiveContinuousCircuitCaptureTarget_iff ..).mp hz
  exact (mem_projectiveContinuousCircuitCaptureTarget_iff ..).mpr
    ⟨a,ha,C,hC.trans hs,hfit.trans he⟩

theorem full (hK : 2 ≤ K) (s : ℕ) (hs : 35*(2^K)^2 ≤ s) {ε : ℝ} (hε : 0 ≤ ε) :
    occupied e V s ε = 1 := by
  have h : projectiveContinuousCircuitCaptureTarget e V s ε = univ := by
    apply eq_univ_of_forall
    intro z
    have ha := (quadratic_eigenbasis_phases hK V
      (fun i => fourier 1 (RHTower.zeroAnchoredPhase d z (e i)))
      (fun _ => by rw [fourier_apply,Circle.norm_coe])).approx hε
    obtain ⟨a,hu,C,hC,hfit⟩ := ha
    exact (mem_projectiveContinuousCircuitCaptureTarget_iff ..).mpr
      ⟨a,hu,C,hC.trans hs,hfit⟩
  rw [occupied,h,probReal_univ]

theorem two_tails (hK : 2 ≤ K) (hq : 4 ≤ q) (s r : ℕ) (ε : ℝ) :
    (2:ℝ)^r * (occupied e V s ε *
      (1-occupied e V (s+repairCost K q r) (ε+16/q))) ≤ 1 := by
  let A := projectiveContinuousCircuitCaptureTarget e V s ε
  let B := projectiveContinuousCircuitCaptureTarget e V (s+repairCost K q r) (ε+16/q)
  have hb : volume.real Bᶜ = 1-volume.real B := by
    rw [measureReal_compl (isClosed_projectiveContinuousCircuitCaptureTarget ..).measurableSet,
      probReal_univ]
  change (2:ℝ)^r * (volume.real A*(1-volume.real B)) ≤ 1
  rw [←hb]
  by_contra! h
  obtain ⟨x,hx,y,hy,S,hs,hh⟩ := populations hq r A Bᶜ h
  let z (j : Fin d) := if j ∈ S then y j else x j
  have hr := repair hK e V S x z (fun j hj => (if_neg hj).symm)
    ((mem_projectiveContinuousCircuitCaptureTarget_iff ..).mp hx)
  obtain ⟨a,ha,C,hC,hfit⟩ := hr
  have hd : ‖projectiveSpectralMatrix e V y-projectiveSpectralMatrix e V z‖ ≤ 16/(q:ℝ) := by
    apply spectral_chord _ _ _ _ (by positivity)
    intro j
    by_cases hj : j ∈ S
    · rw [show z j=y j from if_pos hj,sub_self,norm_zero]
      positivity
    · rw [show z j=x j from if_neg hj,norm_sub_rev]
      exact hh j hj
  apply hy
  apply (mem_projectiveContinuousCircuitCaptureTarget_iff ..).mpr
  refine ⟨a,ha,C,hC.trans ?_,?_⟩
  · rw [Nat.add_comm s,repairCost]
    exact Nat.add_le_add_right (Nat.mul_le_mul_right _ hs.le) _
  · exact (norm_sub_le_norm_sub_add_norm_sub _ (projectiveSpectralMatrix e V z) _).trans
      ((add_le_add hd hfit).trans_eq (add_comm ..))

/-- Smallest nonnegative tolerance where half the phases are affordable,
interpreted as the infimum whether or not it is attained. -/
def threshold (s : ℕ) :=
  sInf {η : ℝ | 0 ≤ η ∧ 1/2 ≤ occupied e V s η}

theorem transfer {s : ℕ} {ε δ : ℝ} (hε : 0 ≤ ε) (hd : 0 ≤ δ)
    (h : δ < |ε-threshold e V s|) (ha : 1/2 ≤ occupied e V s (ε+δ)) :
    1/2 ≤ occupied e V s (ε-δ) := by
  let B := {η : ℝ | 0 ≤ η ∧ 1/2 ≤ occupied e V s η}
  have hm : ε+δ ∈ B := ⟨add_nonneg hε hd,ha⟩
  have hu : threshold e V s ≤ ε+δ := csInf_le (show BddBelow B from
    ⟨0,fun _ hz => hz.1⟩) hm
  have he : sInf B < ε-δ := by
    change threshold e V s < ε-δ
    by_contra! hh
    exact h.not_ge (abs_le.mpr ⟨by linarith only [hu],by linarith only [hh]⟩)
  obtain ⟨a,hA,hlt⟩ := exists_lt_of_csInf_lt ⟨_,hm⟩ he
  exact hA.2.trans (occupied_mono e V le_rfl hlt.le)

#print axioms full
#print axioms two_tails
#print axioms transfer

end
end GaloisForLFunctions.HTGeometry.PlateauConcentration.MixedDistance
