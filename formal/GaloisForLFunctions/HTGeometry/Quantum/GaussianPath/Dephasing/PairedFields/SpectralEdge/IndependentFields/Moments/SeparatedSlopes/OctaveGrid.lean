import GaloisForLFunctions.HTGeometry.Quantum.GaussianPath.Dephasing.PairedFields.SpectralEdge.IndependentFields.Moments.PhysicalTail
import GaloisForLFunctions.HTGeometry.Quantum.GaussianPath.NoncontextualDynamics

/-! # A grid of dates covering an octave

Under a cap on the operator norm of the Hamiltonian the evolution moves
slowly, so a circuit fit at any date of [T/2,T] is a fit at the grid date
just below it at a slightly larger error. -/

open MeasureTheory Finset
open scoped Matrix.Norms.L2Operator
namespace GaloisForLFunctions.HTGeometry.Dephasing.PairedFields.SpectralEdge
noncomputable section

/-- Dates of spacing η from T/2 up to T. -/
def octaveDate (T η : ℝ) (j : Fin (⌊T/(2*η)⌋₊+1)) : ℝ := T/2+j.val*η

private theorem octaveDate_step {T η : ℝ} (hT : 0<T) (hη : 0<η) (j : Fin (⌊T/(2*η)⌋₊+1)) :
    (j.val:ℝ)*η ≤ T/2 := by
  have h₁ : (j.val:ℝ) ≤ (⌊T/(2*η)⌋₊:ℝ) := by exact_mod_cast Nat.lt_succ_iff.mp j.2
  have h₂ : ((⌊T/(2*η)⌋₊:ℕ):ℝ) ≤ T/(2*η) := Nat.floor_le (by positivity)
  calc (j.val:ℝ)*η ≤ T/(2*η)*η := mul_le_mul_of_nonneg_right (h₁.trans h₂) hη.le
    _ = T/2 := by field_simp

theorem octaveDate_mem {T η : ℝ} (hT : 0<T) (hη : 0<η) (j : Fin (⌊T/(2*η)⌋₊+1)) :
    T/2 ≤ |octaveDate T η j| ∧ |octaveDate T η j| ≤ T := by
  have h₀ : 0 ≤ (j.val:ℝ)*η := by positivity
  have hpos : 0 ≤ octaveDate T η j := by unfold octaveDate; linarith only [h₀,hT]
  rw [abs_of_nonneg hpos]
  unfold octaveDate
  constructor <;> linarith only [h₀,octaveDate_step hT hη j]

/-- A fit at a date of the octave is a fit at the grid date below it with
error larger by Bη, unless the operator norm exceeds B. -/
theorem octave_fit_subset (n s : ℕ) {T η B : ℝ} (hη : 0<η) (hB : 0 ≤ B) (ε : ℝ) :
    {ω | ∃ t ∈ Set.Icc (T/2) T, HasProjectiveCircuitApproximation (n+2) ε s
        (unitaryEvolution (pathHamiltonian (pathPauliDisorderShell ω n)) t)} ⊆
      {ω | B<‖pathHamiltonian (pathPauliDisorderShell ω n)‖} ∪
        (fun ω l => pathPauliDisorderShell ω n l) ⁻¹'
          (⋃ j, BlockDilations.affordableDraw n s (ε+B*η) (octaveDate T η j)) := by
  rintro ω ⟨u,hu,z,hz,C,hC,he⟩
  by_cases hH : B<‖pathHamiltonian (pathPauliDisorderShell ω n)‖
  · exact Or.inl hH
  right
  let j := ⌊(u-T/2)/η⌋₊
  have hu₀ : 0 ≤ (u-T/2)/η := div_nonneg (by linarith only [hu.1]) hη.le
  have hfl : (j:ℝ) ≤ (u-T/2)/η := Nat.floor_le hu₀
  have hlt : (u-T/2)/η<j+1 := Nat.lt_floor_add_one _
  have hratio : (u-T/2)/η ≤ T/(2*η) := by
    rw [show T/(2*η)=(T/2)/η by field_simp]
    exact div_le_div_of_nonneg_right (by linarith only [hu.2]) hη.le
  have hj : j<⌊T/(2*η)⌋₊+1 := Nat.lt_succ_of_le (Nat.floor_mono hratio)
  let y := octaveDate T η ⟨j,hj⟩
  have hyu : y ≤ u := by
    have h := (le_div_iff₀ hη).mp hfl
    change T/2+(j:ℝ)*η ≤ u
    linarith only [h]
  have huy : u-y ≤ η := by
    have h := (div_lt_iff₀ hη).mp hlt
    change u-(T/2+(j:ℝ)*η) ≤ η
    linarith only [h]
  apply Set.mem_iUnion.mpr
  refine ⟨⟨j,hj⟩,z,hz,C,hC,?_⟩
  apply (norm_sub_le_norm_sub_add_norm_sub _
    (unitaryEvolution (pathHamiltonian (pathPauliDisorderShell ω n)) u) _).trans
  have hdiff := norm_unitaryEvolution_time_sub_le
    (isSelfAdjoint_pathHamiltonian (pathPauliDisorderShell ω n)) y u
  rw [abs_of_nonpos (sub_nonpos.mpr hyu)] at hdiff
  have hstep := hdiff.trans (mul_le_mul (le_of_not_gt hH) (by linarith only [huy] : -(y-u) ≤ η)
    (by linarith only [hyu]) hB)
  linarith only [hstep,he]

end
end GaloisForLFunctions.HTGeometry.Dephasing.PairedFields.SpectralEdge
