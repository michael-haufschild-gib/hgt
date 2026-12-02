import GaloisForLFunctions.HTGeometry.Quantum.GaussianPath.Startup.BlockDilations.AdaptiveCuts.LogarithmicBuffers.Aggregate.Prescribed.Confidence
import GaloisForLFunctions.HTGeometry.Quantum.CircuitWindows.MaximumOccupation

/-! # Pairs of physical visits at a prescribed lag -/

open Filter MeasureTheory Topology Matrix
open scoped Matrix.Norms.L2Operator
namespace GaloisForLFunctions.HTGeometry.BlockDilations.AdaptiveCuts
noncomputable section
local instance : IsProbabilityMeasure pathPauliDisorderLaw := by unfold pathPauliDisorderLaw; infer_instance

/-- At every prescribed positive lag of size o(K^(10/9)) above a fixed
cutoff, the outer probability of even one pair of cheap visits tends to
zero. The origin, gate budgets and errors may all be chosen after seeing
the path. Taking an actual first low dip as origin is included. -/
theorem gaussian_prescribed_visit_pairs :
    ∃ κ>0, ∃ a>0, ∀ h : ℕ→ℝ, (∀ᶠ n in atTop, a≤h n) →
      Tendsto (fun n => h n/((n+2:ℕ):ℝ)^(10/9:ℝ)) atTop (𝓝 0) →
      Tendsto (fun n => pathPauliDisorderLaw.real {ω |
        let H := pathHamiltonian (pathPauliDisorderShell ω n)
        ∃ (v : ℝ) (r s : ℕ) (e f : ℝ), e+f≤5/16 ∧ ((r+s:ℕ):ℝ)≤κ*((n+2:ℕ):ℝ) ∧
          HasProjectiveCircuitApproximation (n+2) e r (unitaryEvolution H v) ∧
          HasProjectiveCircuitApproximation (n+2) f s (unitaryEvolution H (v+h n))}) atTop (𝓝 0) := by
  obtain ⟨κ,hκ,a,ha,hconf⟩ := gaussian_prescribed_date_confidence
  refine ⟨κ,hκ,a,ha,fun h hlo hratio => ?_⟩
  apply tendsto_order.mpr
  constructor
  · exact fun p hp => Eventually.of_forall fun _ => hp.trans_le measureReal_nonneg
  intro p hp
  obtain ⟨δ,hδ,hfloor⟩ := hconf (p/2) (by positivity)
  filter_upwards [hfloor,hlo,hratio.eventually_lt_const hδ] with n hn hmin hmax
  let K : ℝ := (n+2:ℕ)
  have hK : 0<K := Nat.cast_pos.mpr (by omega)
  have ht : h n≤δ*K^(10/9:ℝ) := ((div_lt_iff₀ (Real.rpow_pos_of_pos hK _)).mp hmax).le
  apply lt_of_le_of_lt _ (by linarith only [hp] : p/2<p)
  apply le_trans _ (hn (h n) ⟨hmin,ht⟩)
  apply measureReal_mono _ (measure_ne_top _ _)
  rintro ω ⟨v,r,s,e,f,hef,hcost,hv,hw⟩
  let G : selfAdjoint (Matrix (Fin (n+2)→Bool) (Fin (n+2)→Bool) ℂ) :=
    ⟨_,isSelfAdjoint_pathHamiltonian (pathPauliDisorderShell ω n)⟩
  obtain ⟨z,hz,C,hC,herr⟩ := affordable_add_time G (x:= -v) (y:=v+h n) (hv.neg_time G) hw
  rw [neg_add_cancel_left] at herr
  exact ⟨z,hz,C,hC.trans (Nat.le_floor hcost),herr.trans hef⟩

#print axioms gaussian_prescribed_visit_pairs
end
end GaloisForLFunctions.HTGeometry.BlockDilations.AdaptiveCuts
