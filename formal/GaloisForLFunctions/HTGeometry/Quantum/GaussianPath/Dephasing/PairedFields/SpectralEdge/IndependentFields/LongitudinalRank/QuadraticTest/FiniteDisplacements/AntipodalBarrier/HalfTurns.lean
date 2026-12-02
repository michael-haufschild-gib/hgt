import GaloisForLFunctions.HTGeometry.Quantum.GaussianPath.PrecisionReturns.Winding.Subperiods.Midpoint.FirstGap
import Mathlib.Topology.Order.IntermediateValue

/-! # Passing a half turn of an unwrapped energy gap -/

open Real Set
open scoped Matrix.Norms.L2Operator
namespace GaloisForLFunctions.HTGeometry.Dephasing.PairedFields.LongitudinalRank.QuadraticTest.FiniteDisplacements
open PrecisionReturns.Winding.Subperiods.Midpoint EmptyVisitFlux SharpOccupation
noncomputable section

private theorem half_in_interval {a b : ℝ} (h : a+1<b) :
    ∃ k : ℤ, (k:ℝ)+1/2∈Icc a b := by
  let k := ⌈a-1/2⌉
  refine ⟨k,?_,?_⟩
  · linarith only [Int.le_ceil (a-1/2)]
  · linarith only [Int.ceil_lt_add_one (a-1/2),h]

/-- Every continuous real gap that changes by more than one turn passes
a half-integer, with either orientation of the parameter interval. -/
theorem crosses_half_turn (f : ℝ→ℝ) {a b : ℝ} (hf : ContinuousOn f (uIcc a b))
    (h : 1 < |f b-f a|) : ∃ x∈uIcc a b, ∃ k : ℤ, f x=(k:ℝ)+1/2 := by
  have hh : ∃ k : ℤ, (k:ℝ)+1/2∈uIcc (f a) (f b) := by
    rcases le_total (f a) (f b) with he|he
    · rw [uIcc_of_le he]
      rw [abs_of_nonneg (sub_nonneg.mpr he)] at h
      exact half_in_interval (by linarith only [h])
    · rw [uIcc_comm,uIcc_of_le he]
      rw [abs_of_nonpos (sub_nonpos.mpr he)] at h
      exact half_in_interval (by linarith only [h])
  obtain ⟨k,hk⟩ := hh
  obtain ⟨x,hx,he⟩ := intermediate_value_uIcc hf hk
  exact ⟨x,hx,k,he⟩

/-- At a half-integer relative turn, every scalar phase is at operator
distance at least √2 from the physical propagator. -/
theorem half_turn_scalar_floor {N : ℕ} (H : selfAdjoint (Register N)) (i j : Fin N→Bool)
    (t : ℝ) (k : ℤ)
    (hk : t*(-H.2.isHermitian.eigenvalues i/(2*π))-t*(-H.2.isHermitian.eigenvalues j/(2*π))=(k:ℝ)+1/2) :
    sqrt 2≤orbitCircuitDistance H 0 t := by
  by_contra! h
  obtain ⟨e,hlo,hhi⟩ := exists_between (max_lt (sqrt_pos.mpr (by norm_num : (0:ℝ)<2)) h)
  have he : 0<e := (le_max_left ..).trans_lt hlo
  have hfit := (hasProjectiveCircuitApproximation_iff_infDist _ 0 e).mpr ((le_max_right ..).trans_lt hlo).le
  have hr := (physicalArc_spec he hhi).1
  obtain ⟨p,m,hm⟩ := (arc_iff_lifted hr.1.le).mp ((physical_visit H he hhi t).mpr hfit)
  let l := m i-m j-k
  have hl : (0:ℝ)<(l:ℝ) ∧ (l:ℝ)<1 := by
    dsimp only [l]
    push_cast
    constructor <;> linarith only [hk,(hm i).1,(hm i).2,(hm j).1,(hm j).2,hr.2]
  have hi : (0:ℤ)<l ∧ l<1 := by exact_mod_cast hl
  omega

#print axioms crosses_half_turn
#print axioms half_turn_scalar_floor
end
end GaloisForLFunctions.HTGeometry.Dephasing.PairedFields.LongitudinalRank.QuadraticTest.FiniteDisplacements
