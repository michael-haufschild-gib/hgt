import GaloisForLFunctions.HTGeometry.Quantum.CircuitWindows.PlateauConcentration.FixedError.RepairPlanes
import GaloisForLFunctions.HTGeometry.Quantum.CircuitWindows.PlateauConcentration.RepairProfile

/-! # Simultaneous eigenphase repairs at unchanged operator error -/

open Matrix Set MeasureTheory
open scoped Matrix.Norms.L2Operator

namespace GaloisForLFunctions.HTGeometry.PlateauConcentration.FixedError
open private repair from GaloisForLFunctions.HTGeometry.Quantum.CircuitWindows.PlateauConcentration.RepairProfile
noncomputable section
local instance : IsProbabilityMeasure (volume : Measure UnitAddCircle) := ⟨UnitAddCircle.measure_univ⟩

/-- Completing any r eigenphase directions forces growth of both cost tails,
with exponent d/(d−r) in projective dimension d. -/
theorem spectral_plane_profile {K d : ℕ} (hK : 2 ≤ K)
    (e : (Fin K → Bool) ≃ Fin (d+1)) (V : unitaryGroup (Fin K → Bool) ℂ)
    (ε : ℝ) (s r : ℕ) (hr : r < d) :
    let F (j : ℕ) := volume.real (projectiveContinuousCircuitCaptureTarget e V j ε)
    let L := 35*2^K
    let q := (d:ℝ)/((d-r:ℕ):ℝ)
    F s ≤ F (s+r*L)^q ∧ 1-F (s+r*L) ≤ (1-F s)^q := by
  intro F L q
  let A (j : ℕ) := projectiveContinuousCircuitCaptureTarget e V j ε
  have hA j : MeasurableSet (A j) := (isClosed_projectiveContinuousCircuitCaptureTarget e V j ε).measurableSet
  have hrot (S : Finset (Fin d)) (hS : S.card ≤ r) (x y : Fin d → UnitAddCircle)
      (hxy : ∀ j ∉ S, y j = x j) (hx : x∈A s) : y ∈ A (s+r*L) := by
    have h := repair hK e V S x y (fun j hj => (hxy j hj).symm)
      ((mem_projectiveContinuousCircuitCaptureTarget_iff ..).mp hx)
    obtain ⟨c,hc,C,hC,hfit⟩ := h
    apply (mem_projectiveContinuousCircuitCaptureTarget_iff ..).mpr
    exact ⟨c,hc,C,hC.trans ((Nat.add_le_add_right (Nat.mul_le_mul_right L hS) s).trans_eq (Nat.add_comm ..)),hfit⟩
  refine ⟨repair_plane_mass volume hr (hA s) (hA _) (fun S hS x hx y hxy => hrot S hS x y hxy hx),?_⟩
  have h := repair_plane_mass volume hr (hA (s+r*L)).compl (hA s).compl
    (fun S hS x hx y hyx hy => hx (hrot S hS y x (fun j hj => (hyx j hj).symm) hy))
  change volume.real (A (s+r*L))ᶜ ≤ (volume.real (A s)ᶜ)^q at h
  rw [measureReal_compl (hA _),measureReal_compl (hA _),probReal_univ] at h
  exact h

#print axioms spectral_plane_profile
end
end GaloisForLFunctions.HTGeometry.PlateauConcentration.FixedError
