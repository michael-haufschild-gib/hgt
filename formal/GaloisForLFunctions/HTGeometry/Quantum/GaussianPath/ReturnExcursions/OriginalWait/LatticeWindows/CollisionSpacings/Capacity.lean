import GaloisForLFunctions.HTGeometry.Quantum.GaussianPath.ReturnExcursions.OriginalWait.LatticeWindows.BoxCapacity

/-! # Winding capacity from the sum of transverse widths -/

open Finset Real
open scoped BigOperators
namespace GaloisForLFunctions.HTGeometry.PrecisionReturns.LatticeWindows.CollisionSpacings
noncomputable section

/-- An arc-width bound on the total transverse error permits an exponential
winding horizon, even when the individual widths are very different. -/
theorem sum_radius_capacity {m : ℕ} {r : ℝ} (hm : 0 < m) (rho : Fin m → ℝ)
    (hrho : ∀ i, 0 < rho i) (hs : ∑ i, rho i ≤ 2*r) (hr : 16*r ≤ 1) :
    AdmissibleBoxScales m ((4:ℝ)^m) rho := by
  let c := 4*((m:ℝ)+1)
  have hc : 0 < c := by dsimp only [c]; positivity
  have hm' : 1 ≤ (m:ℝ) := by exact_mod_cast hm
  have htotal : ∑ i, c*rho i ≤ (m:ℝ) := by
    rw [←Finset.mul_sum]
    refine (mul_le_mul_of_nonneg_left hs hc.le).trans ?_
    have h := mul_le_mul_of_nonneg_left hr (by positivity : 0 ≤ (m:ℝ)+1)
    dsimp only [c]
    linarith only [h,hm']
  have hlog : Real.log (∏ i, c*rho i) ≤ 0 := by
    rw [Real.log_prod (fun i _ => (mul_pos hc (hrho i)).ne')]
    refine (Finset.sum_le_sum (fun i _ => Real.log_le_sub_one_of_pos (mul_pos hc (hrho i)))).trans ?_
    simpa only [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul, mul_one, sub_nonpos] using htotal
  have hp : ∏ i, c*rho i ≤ 1 := by
    have hh := Real.exp_le_exp.mpr hlog
    simpa only [Real.exp_log (Finset.prod_pos (fun i _ => mul_pos hc (hrho i))), Real.exp_zero] using hh
  simp only [c,Finset.prod_mul_distrib,Finset.prod_const,Finset.card_univ,Fintype.card_fin] at hp
  apply (admissibleBoxScales_iff (by positivity) hrho).mpr
  rw [div_pow,one_pow,le_div_iff₀ (by positivity)]
  calc _ = (4:ℝ)^m*((m:ℝ)+1)^m*(∏ i, rho i) := by ring
       _ ≤ 1 := hp

#print axioms sum_radius_capacity
end
end GaloisForLFunctions.HTGeometry.PrecisionReturns.LatticeWindows.CollisionSpacings
