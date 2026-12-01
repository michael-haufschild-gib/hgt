import GaloisForLFunctions.HTGeometry.Quantum.GaussianPath.ReturnExcursions.AngularWindings.PhysicalTubes.Progressions.Replay
import GaloisForLFunctions.HTGeometry.Quantum.GaussianPath.ReturnExcursions.Iterated.PhysicalCharge
import GaloisForLFunctions.HTGeometry.Quantum.CircuitWindows.SharpOccupation.GeodesicPacking

/-! # Three dates on the clock of the first robust crossing -/

open Matrix Filter MeasureTheory Set Real
open scoped Matrix.Norms.L2Operator
namespace GaloisForLFunctions.HTGeometry.ReturnExcursions.AngularWindings.PhysicalTubes.Progressions
open SharpOccupation
noncomputable section
private abbrev Reg (K : ℕ) := Matrix (Fin K → Bool) (Fin K → Bool) ℂ

private theorem tenth_narrow : 4*physicalArc (1/10)<1 := by
  have hh := thirty_arcsin_twentieth_lt_arc.2.2.1
  unfold physicalArc
  rw [show (1/10:ℝ)/2=1/20 by norm_num,←mul_div_assoc,div_lt_one pi_pos]
  linarith only [hh,pi_pos]

/-- On every sufficiently long frozen prefix, no physical target can fit
three consecutive dates spaced by the original crossing time. This holds
simultaneously for every initial date and all target unitaries. -/
theorem gaussian_no_three_at_crossing :
    ∀ᵐ ω ∂pathPauliDisorderLaw, ∀ᶠ k : ℕ in atTop,
      let K := k+3
      let H : selfAdjoint (Reg K) := ⟨pathHamiltonian (pathPauliDisorderShell ω (k+1)),
        isSelfAdjoint_pathHamiltonian _⟩
      let P := nearHilbertContinuousCircuitBudget K
      let σ := Iterated.crossing H P 0
      ∀ a : ℝ, ∀ W : unitary (Reg K), ∃ j : ℕ, j≤2 ∧
        a+(j:ℝ)*σ∉laboratoryDates H W (1/10) := by
  obtain ⟨_,hω⟩ := Iterated.gaussian_cycle_windows
  filter_upwards [hω] with ω hw
  filter_upwards [hw] with k hk
  intro K H P σ a W
  by_contra! h
  have he : (1/10:ℝ)∈Ioo 0 (sqrt 2) := by
    constructor
    · norm_num
    · rw [Real.lt_sqrt (by norm_num)]
      norm_num
  have hcheap := (three_iff_scalar H he tenth_narrow a σ).mp ⟨W,h⟩
  obtain ⟨z,hz,C,hC,hfit⟩ := hcheap
  have hc : HasProjectiveCircuitApproximation K (1/10) P (unitaryEvolution H.val σ) :=
    ⟨z,hz,C,hC.trans (Nat.zero_le P),hfit⟩
  have hd := (hasProjectiveCircuitApproximation_iff_infDist _ _ _).mp hc
  change orbitCircuitDistance H P σ≤1/10 at hd
  have hh : orbitCircuitDistance H P σ=9/80 := ((hk 0 (Nat.zero_le _)).1 0).2.1
  linarith only [hd,hh]

/-- For any observation origin, the least lag after the original crossing
that permits three fits to one laboratory target is exactly the actual
first empty-circuit return. The target may depend on the lag and origin. -/
theorem first_common_three (k : ℕ) (ω : PathPauliDisorder) (a : ℝ) :
    let K := k+3
    let H : selfAdjoint (Reg K) := ⟨pathHamiltonian (pathPauliDisorderShell ω (k+1)),
      isSelfAdjoint_pathHamiltonian _⟩
    let σ := Iterated.crossing H (nearHilbertContinuousCircuitBudget K) 0
    IsLeast {h : ℝ | σ≤h ∧ ∃ W : unitary (Reg K), ∀ j : ℕ, j≤2 →
      a+(j:ℝ)*h∈laboratoryDates H W (1/10)} (PrecisionReturns.firstVisit H σ 0 (1/10)) := by
  intro K H σ
  have he : (1/10:ℝ)∈Ioo 0 (sqrt 2) := by
    constructor
    · norm_num
    · rw [Real.lt_sqrt (by norm_num)]; norm_num
  have hh := PrecisionReturns.firstVisit_isLeast H σ 0 he.1
  exact ⟨⟨hh.1.1,(three_iff_scalar H he tenth_narrow a _).mpr hh.1.2⟩,
    fun h hd => hh.2 ⟨hd.1,(three_iff_scalar H he tenth_narrow a h).mp hd.2⟩⟩

#print axioms first_common_three
#print axioms gaussian_no_three_at_crossing
end
end GaloisForLFunctions.HTGeometry.ReturnExcursions.AngularWindings.PhysicalTubes.Progressions
