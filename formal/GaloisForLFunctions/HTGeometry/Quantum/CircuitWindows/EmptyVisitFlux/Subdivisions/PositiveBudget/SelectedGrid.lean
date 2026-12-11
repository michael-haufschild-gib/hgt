import GaloisForLFunctions.HTGeometry.Quantum.CircuitWindows.EmptyVisitFlux.Subdivisions.WindowGrid
import GaloisForLFunctions.HTGeometry.Quantum.CircuitWindows.EmptyVisitFlux.Subdivisions.PhysicalRadius
import GaloisForLFunctions.HTGeometry.Quantum.GaussianPath.PrecisionReturns.FirstVisit
import GaloisForLFunctions.HTGeometry.Quantum.CircuitWindows.SharpOccupation.BudgetOccupation

/-! # A common midpoint grid for every selected circuit-budget first visit -/

open Set
open scoped Matrix.Norms.L2Operator
namespace GaloisForLFunctions.HTGeometry.EmptyVisitFlux.Subdivisions.PositiveBudget
open SharpOccupation ReturnExcursions
noncomputable section

/-- A full date 2u supports a first visit whose midpoint window fails.
The observation origin can be chosen anywhere in its preceding interval. -/
def missedFirstWindows {K : ℕ} (H : selfAdjoint (Register K)) (R G : ℝ) : Set ℝ :=
  {u | ∃ (s : ℕ) (e a : ℝ), 0<e ∧ 2*u∈visitSet H s e ∧ a∈Icc (2*u-R) (2*u) ∧
    ¬ IsExcursionWindow H (nearHilbertContinuousCircuitBudget K)
      (PrecisionReturns.firstVisit H a s e/2-R) (2*R) G}

/-- A failure at any selected date yields a cheap common grid point. The
full date puts all selected first visits in the same preceding interval. -/
theorem missed_first_grid {K : ℕ} (H : selfAdjoint (Register K)) {R G L : ℝ}
    (hR : 0≤R) (hL : 2*R≤L)
    (hvisit : ∀ a : ℝ, ∃ t ∈ Icc a (a+G),
      HasProjectiveCircuitApproximation K (1/10) 0 (unitaryEvolution H.val t))
    {u : ℝ} (hbad : u∈missedFirstWindows H R G) :
    ∃ j : Fin (plateauGridCount (2*L) (midpointGridMesh H)),
      HasProjectiveCircuitApproximation K (3/20) (nearHilbertContinuousCircuitBudget K)
        (unitaryEvolution H.val (u+plateauGridPoint (-L) (midpointGridMesh H) j)) := by
  let P := nearHilbertContinuousCircuitBudget K
  obtain ⟨s,e,a,he,hu,ha,hbad⟩ := hbad
  let v := PrecisionReturns.firstVisit H a s e
  have hfirst := PrecisionReturns.firstVisit_isLeast H a s he
  have hsv : a ≤ v := hfirst.1.1
  have hvs : v ≤ 2*u := hfirst.2 ⟨ha.2,hu⟩
  have hW : 0 ≤ 2*R := mul_nonneg zero_le_two hR
  have hhit : ∃ y∈Icc (v/2-R) (v/2-R+2*R), orbitCircuitDistance H P y ≤ 1/8 := by
    by_contra! h
    exact hbad ⟨h,fun j hj => excursion_of_hard_window H hj hW hvisit h⟩
  obtain ⟨y,hy,hyd⟩ := hhit
  have hm : 0 < midpointGridMesh H := by unfold midpointGridMesh; positivity
  obtain ⟨j,hj⟩ := exists_plateauGrid_near hm (-L) (t:=y-u)
    (show y-u ∈ Icc (-L) (-L+2*L) from
      ⟨by linarith only [hy.1,hsv,ha.1,hL,hR],by linarith only [hy.2,hvs,hL,hR]⟩)
  let b := plateauGridPoint (-L) (midpointGridMesh H) j
  have ht : |y-(u+b)| ≤ midpointGridMesh H := by rwa [show y-(u+b)=(y-u)-b by ring]
  have herr := (orbitCircuitDistance_lipschitz H P).dist_le_mul y (u+b)
  simp only [Real.dist_eq] at herr
  have hprice : ‖H.val‖*midpointGridMesh H ≤ 1/40 := by
    rw [midpointGridMesh,mul_one_div,div_le_div_iff₀ (by positivity) (by norm_num)]
    linarith only
  have hx := herr.trans ((mul_le_mul_of_nonneg_left ht (norm_nonneg _)).trans hprice)
  refine ⟨j,(hasProjectiveCircuitApproximation_iff_infDist ..).mpr ?_⟩
  change orbitCircuitDistance H P (u+b) ≤ 3/20
  linarith only [(abs_le.mp hx).1,hyd]

#print axioms missed_first_grid
end
end GaloisForLFunctions.HTGeometry.EmptyVisitFlux.Subdivisions.PositiveBudget
