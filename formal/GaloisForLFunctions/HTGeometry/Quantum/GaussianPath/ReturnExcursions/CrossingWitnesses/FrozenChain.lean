import GaloisForLFunctions.HTGeometry.Quantum.GaussianPath.ReturnExcursions.CrossingWitnesses.ScalarLine
import GaloisForLFunctions.HTGeometry.Quantum.GaussianPath.ReturnExcursions.CrossingWitnesses.DualLine
import GaloisForLFunctions.HTGeometry.Quantum.GaussianPath.ReturnExcursions.CrossingWitnesses.EnergyReadings
import GaloisForLFunctions.HTGeometry.Quantum.GaussianPath.ReturnExcursions.Iterated.PhysicalCharge
import GaloisForLFunctions.HTGeometry.Quantum.GaussianPath.ReturnExcursions.ExteriorCharacters.FirstReturn

/-! # A signed energy reading separating the original crossing from every fit -/

open Matrix Finset Filter MeasureTheory Complex
open scoped Matrix.Norms.L2Operator ComplexConjugate
namespace GaloisForLFunctions.HTGeometry.ReturnExcursions.CrossingWitnesses
open AngularWindings.PhysicalTubes PrecisionReturns PhaseBoundary.FiniteCertificates.BudgetComparisons
noncomputable section
private abbrev Mat (I : Type*) := Matrix I I ℂ

def energyReading {I : Type*} [Fintype I] (E : I → ℝ) (b : I → ℂ) (t : ℝ) :=
  ∑ i, Complex.exp (-(Complex.I*((t:ℂ)*(E i:ℂ))))*b i

private theorem crossing_separation {K P : ℕ} (H : selfAdjoint (Mat (Fin K → Bool)))
    {t : ℝ} (hh : orbitCircuitDistance H P t=9/80) (C : TwoQubitCircuit K)
    (hc : C.gateCount≤P) (z : ℂ) (hz : ‖z‖=1) :
    9/80≤‖unitaryEvolution H.val t-z • C.eval.val‖ := by
  rw [←hh]
  apply (hasProjectiveCircuitApproximation_iff_infDist (unitaryEvolution H.val t) P _).mp
  exact ⟨z,hz,C,hc,le_rfl⟩

/-- Each cheap circuit has a contractive linear witness which vanishes
on all its scalar multiples. Its energy reading starts high at the
original crossing and stays low at every fit of that same circuit. -/
theorem gaussian_crossing_witness :
    ∀ᵐ ω ∂pathPauliDisorderLaw, ∀ᶠ k : ℕ in atTop,
      let K := k+3
      let H := generator (pathPauliDisorderShell ω (k+1))
      let P := nearHilbertContinuousCircuitBudget K
      let σ := Iterated.crossing H P 0
      let V := H.2.isHermitian.eigenvectorUnitary
      ∀ C : TwoQubitCircuit K, C.gateCount≤P →
        ∃ L : Mat (Fin K → Bool) →L[ℂ] ℂ, ‖L‖≤1 ∧ L C.eval.val=0 ∧
          let b := weights V L
          let read := energyReading H.2.isHermitian.eigenvalues b
          (∑ i, ‖b i‖)≤1 ∧ 11/100<‖read σ‖ ∧
          ∀ t∈laboratoryDates H C.eval (1/10), ‖read t‖≤1/10 := by
  obtain ⟨_,hω⟩ := Iterated.gaussian_cycle_windows
  filter_upwards [hω] with ω hω'
  filter_upwards [hω'] with k hk
  intro K H P σ V C hC
  have hσ : orbitCircuitDistance H P σ=9/80 := ((hk 0 (Nat.zero_le _)).1 0).2.1
  let U : unitary (Mat (Fin K → Bool)) :=
    ⟨unitaryEvolution H.val σ,unitaryEvolution_mem_unitary H.2 _⟩
  have hf (z : ℂ) (hz : ‖z‖=1) : 9/80≤‖U.val-z • C.eval.val‖ :=
    crossing_separation H hσ C hC z hz
  let d := Real.sqrt ((9/80:ℝ)^2-(9/80:ℝ)^4/4)
  have hd (c : ℂ) : d≤‖U.val-c • C.eval.val‖ :=
    (Real.sqrt_le_iff.mpr ⟨norm_nonneg _,scalar_line_gap U C.eval (by norm_num) hf c⟩)
  obtain ⟨L,hL,hkill,hlarge⟩ := line_reading _ _ hd
  refine ⟨L,hL,hkill,weights_norm V L hL,?_,?_⟩
  · change 11/100 < ‖∑ i, _‖
    rw [weights_orbit]
    exact lt_of_lt_of_le (by dsimp [d]; rw [Real.lt_sqrt (by norm_num)]; norm_num) hlarge
  · rintro t ⟨z,_,hfit⟩
    change ‖∑ i, _‖ ≤ 1/10
    rw [weights_orbit]
    have he : L (unitaryEvolution H.val t-z • C.eval.val)=L (unitaryEvolution H.val t) := by
      rw [map_sub,map_smul,hkill,smul_zero,sub_zero]
    rw [←he]
    exact (L.le_opNorm _).trans ((mul_le_mul hL hfit (norm_nonneg _) zero_le_one).trans_eq (one_mul _))

#print axioms gaussian_crossing_witness

/-- A single-copy energy packet vanishes exactly at the original crossing
and exceeds 3/250 at every fit of the specified circuit. All circuits
share the same initial zero and the same physical frequencies. -/
theorem gaussian_zero_at_crossing :
    ∀ᵐ ω ∂pathPauliDisorderLaw, ∀ᶠ k : ℕ in atTop,
      let K := k+3
      let H := generator (pathPauliDisorderShell ω (k+1))
      let P := nearHilbertContinuousCircuitBudget K
      let σ := Iterated.crossing H P 0
      ∀ C : TwoQubitCircuit K, C.gateCount≤P →
        ∃ L : Mat (Fin K → Bool) →L[ℂ] ℂ, ‖L‖≤1 ∧ 14/125<‖L C.eval.val‖ ∧
          let b := weights H.2.isHermitian.eigenvectorUnitary L
          (∑ i, ‖b i‖)≤1 ∧
          energyReading H.2.isHermitian.eigenvalues b σ=0 ∧
          ∀ t∈laboratoryDates H C.eval (1/10), 3/250<‖energyReading H.2.isHermitian.eigenvalues b t‖ := by
  obtain ⟨_,hω⟩ := Iterated.gaussian_cycle_windows
  filter_upwards [hω] with ω hω'
  filter_upwards [hω'] with k hk
  intro K H P σ C hC
  have hσ : orbitCircuitDistance H P σ=9/80 := ((hk 0 (Nat.zero_le _)).1 0).2.1
  let U : unitary (Mat (Fin K → Bool)) :=
    ⟨unitaryEvolution H.val σ,unitaryEvolution_mem_unitary H.2 _⟩
  have hf (z : ℂ) (hz : ‖z‖=1) : 9/80≤‖C.eval.val-z • U.val‖ := by
    rw [reverse_phase _ _ z hz]
    exact crossing_separation H hσ C hC (conj z) ((Complex.norm_conj z).trans hz)
  let d := Real.sqrt ((9/80:ℝ)^2-(9/80:ℝ)^4/4)
  have hd (c : ℂ) : d≤‖C.eval.val-c • U.val‖ :=
    Real.sqrt_le_iff.mpr ⟨norm_nonneg _,scalar_line_gap C.eval U (by norm_num) hf c⟩
  obtain ⟨L,hL,hzero,hlarge⟩ := line_reading _ _ hd
  let V := H.2.isHermitian.eigenvectorUnitary
  have hthreshold : 14/125<d := by dsimp [d]; rw [Real.lt_sqrt (by norm_num)]; norm_num
  refine ⟨L,hL,hthreshold.trans_le hlarge,weights_norm V L hL,(weights_orbit H L σ).trans hzero,?_⟩
  rintro t ⟨z,hz,hfit⟩
  have hdiff := (L.le_opNorm _).trans ((mul_le_mul hL hfit (norm_nonneg _) zero_le_one).trans_eq (one_mul _))
  rw [map_sub,map_smul,smul_eq_mul] at hdiff
  have htri := norm_sub_le_norm_sub_add_norm_sub (z*L C.eval.val) (L (unitaryEvolution H.val t)) 0
  rw [sub_zero,sub_zero,norm_sub_rev (z*L C.eval.val),norm_mul,hz,one_mul] at htri
  change 3/250<‖∑ i, _‖
  rw [weights_orbit]
  linarith only [hlarge,hthreshold,htri,hdiff]

#print axioms gaussian_zero_at_crossing
end
end GaloisForLFunctions.HTGeometry.ReturnExcursions.CrossingWitnesses
