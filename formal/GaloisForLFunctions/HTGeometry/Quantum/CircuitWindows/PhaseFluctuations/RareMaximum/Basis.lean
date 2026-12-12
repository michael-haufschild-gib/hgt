import GaloisForLFunctions.HTGeometry.Quantum.CircuitWindows.PhaseFluctuations.RareMaximum.Chance
import GaloisForLFunctions.HTGeometry.Quantum.CircuitWindows.PhaseFluctuations.RareMaximum.Threshold
import GaloisForLFunctions.HTGeometry.Quantum.CircuitSynthesis.Diagonal.MultiplexedPhases.Eigenlines
import GaloisForLFunctions.HTGeometry.Quantum.AttainedOrbitCircuitMaximum

/-! # Rare maximum on the full spectral torus at one tenth

The same frame has a nearly quadratic hard phase and a typical
cost at most three times the register dimension. -/

open Matrix MeasureTheory Set
open scoped Matrix.Norms.L2Operator
namespace GaloisForLFunctions.HTGeometry.PhaseFluctuations.RareMaximum
open SharpOccupation.UnitaryBalls DiagonalSynthesis.MultiplexedPhases
open private circuit_approx_phase from GaloisForLFunctions.HTGeometry.Quantum.AttainedOrbitCircuitMaximum
noncomputable section
local instance : IsProbabilityMeasure (volume : Measure UnitAddCircle) := ⟨UnitAddCircle.measure_univ⟩
variable {K d : ℕ}

theorem anchored (e : Lab K ≃ Fin (d+1)) (V : unitaryGroup (Lab K) ℂ)
    (s : ℕ) (ε : ℝ) (z : UnitAddTorus (Lab K)) :
    HasProjectiveCircuitApproximation K ε s ((V:Op K)*packet z*star (V:Op K)) ↔
      anchorMap e z ∈ projectiveContinuousCircuitCaptureTarget e V s ε := by
  rw [absolute_packet]
  exact (circuit_approx_phase K s ε _ (Circle.norm_coe _)).trans
    (mem_projectiveContinuousCircuitCaptureTarget_iff ..).symm

private theorem signs (q : Form K) :
    ∃ z : UnitAddTorus (Lab K), packet z=diagonal (signEntry q) := by
  let z : UnitAddTorus (Lab K) := fun i => if (q i).1.1 then ((1/2:ℝ) : UnitAddCircle) else 0
  refine ⟨z,?_⟩
  unfold packet
  congr 1
  funext i
  cases h : (q i).1.1 <;> simp only [z,signEntry,h,Bool.false_eq_true,if_false,if_true,
    AddCircle.toCircle_zero,Circle.coe_one,coe_toCircle_half]

private theorem typical (hK : 128 ≤ K) (e : Lab K ≃ Fin (d+1)) (q : Form K)
    (V : unitaryGroup (Lab K) ℂ) (ht : ∀ D : Op K, ‖D‖ ≤ 1 → ‖(flat q)ᴴ*D*flat q‖ ≤ 1/32 →
      ‖(V:Op K)*D*star (V:Op K)-D‖ ≤ 99/1000) :
    1-1/(2:ℝ)^K ≤ volume.real (projectiveContinuousCircuitCaptureTarget e V (2^K*3) (1/10)) := by
  let A := projectiveContinuousCircuitCaptureTarget e V (2^K*3) (1/10)
  have hm : MeasurableSet A := (isClosed_projectiveContinuousCircuitCaptureTarget ..).measurableSet
  have hsub : (anchorMap e) ⁻¹' (Aᶜ) ⊆
      {z : UnitAddTorus (Lab K) | 1/32 < ‖(flat q)ᴴ*packet z*flat q‖} := by
    intro z hz
    change 1/32 < ‖(flat q)ᴴ*packet z*flat q‖
    change anchorMap e z ∉ projectiveContinuousCircuitCaptureTarget e V (2^K*3) (1/10) at hz
    apply lt_of_not_ge
    intro h
    apply hz
    apply (anchored e V (2^K*3) (1/10) z).mp
    obtain ⟨c,hc,C,hC,he⟩ := full_register_phases (by omega : 2 ≤ K)
      (fun i => ((z i).toCircle:ℂ)) (fun _ => Circle.norm_coe _)
    refine ⟨c,hc,C,hC,?_⟩
    change packet z = c • (C.eval:Op K) at he
    rw [←he]
    exact (ht _ (packet_contraction z) h).trans (by norm_num)
  have hp := (measureReal_mono (μ:=volume) hsub (measure_ne_top _ _)).trans (compression_tail hK q)
  rw [(anchor_preserving e).measureReal_preimage hm.compl.nullMeasurableSet,
    measureReal_compl hm,probReal_univ] at hp
  change 1-1/(2:ℝ)^K ≤ volume.real A
  linarith only [hp]

/-- The exceptional phase and typical budget apply to every spectral ordering. -/
theorem rare_basis (hK : 128 ≤ K) :
    ∃ V : unitaryGroup (Lab K) ℂ, ∀ {d : ℕ} (e : Lab K ≃ Fin (d+1)),
      (∃ z, z ∉ projectiveContinuousCircuitCaptureTarget e V (price K) (1/10)) ∧
      1-1/(2:ℝ)^K ≤ volume.real (projectiveContinuousCircuitCaptureTarget e V (2^K*3) (1/10)) ∧
      volume.real (projectiveContinuousCircuitCaptureTarget e V
        (nearHilbertContinuousCircuitBudget K) (1/10)) ≤ 1/(2:ℝ)^(2*2^K) := by
  obtain ⟨q⟩ := exists_form hK
  obtain ⟨V,hv,ht⟩ := hard_sign hK q
  refine ⟨V,fun {_} e => ⟨?_,typical hK e q V ht,universal_tail hK e V⟩⟩
  obtain ⟨z,hz⟩ := signs q
  refine ⟨anchorMap e z,?_⟩
  intro h
  obtain ⟨c,hc,C,hC,he⟩ := (anchored e V _ _ z).mpr h
  rw [hz] at he
  exact hv ⟨c,hc,C,hC,he.trans (by norm_num)⟩

#print axioms rare_basis
end
end GaloisForLFunctions.HTGeometry.PhaseFluctuations.RareMaximum
