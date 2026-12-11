import GaloisForLFunctions.HTGeometry.Quantum.GaussianPath.SpectralJets.OrderedCrossings.ChargeSpread
import GaloisForLFunctions.HTGeometry.Quantum.GaussianPath.SpectralJets.OrderedCrossings.MovingParameters
import GaloisForLFunctions.HTGeometry.Quantum.GaussianPath.SpectralJets.BoundaryField.NestedPrefixes.SingleObservation.CircuitWindows.OriginalCrossingWaitBoundary
import GaloisForLFunctions.HTGeometry.Quantum.GaussianPath.Startup.BlockDilations.PolynomialWindow.DateTail

/-! # Quantitative spread of the real ordered energy readings of a Gaussian chain -/

open Finset MeasureTheory Set
open private measure_pi_gaussian_shifted_cube_lower from GaloisForLFunctions.HTGeometry.Quantum.GaussianPath.SpectralJets.BoundaryField.NestedPrefixes.SingleObservation.CircuitWindows.OriginalCrossingWaitBoundary
namespace GaloisForLFunctions.HTGeometry.SpectralJets.OrderedCrossings
open BoundaryField.NestedPrefixes.SingleObservation
noncomputable section

/-- Normalize the diagonal witnesses to a half-unit coefficient box,
then retain half the contrast on a full-dimensional Gaussian cube. -/
theorem gaussian_charge_spread (n : ℕ) (c : Fin (2^(n+2))→ℝ) (z : ℝ)
    (j k : Fin (2^(n+2))) (hjk : j.val+1=k.val) :
    let p := Fintype.card (PathLabel n)
    let B := (n+1:ℕ)*(2^(n+1):ℝ)^2+1
    let X := |c k-c j|/(16*((n+1:ℕ):ℝ)^2*B)
    let δ := min (1/2) (X/(2*p*(∑ i,|c i|)))
    ((2*gaussianDensityFloor)*δ)^p ≤ pathPauliDisorderLaw.real
      {ω | (∀ l, |pathPauliDisorderShell ω n l|≤1) ∧ X/2≤|∑ i,c i*orderedLevels (pathPauliDisorderShell ω n) i-z|} := by
  classical
  letI : IsProbabilityMeasure pathPauliDisorderLaw := by unfold pathPauliDisorderLaw; infer_instance
  intro p B X δ
  have hB : 0<B := by dsimp only [B]; positivity
  have hM : 0≤∑ i,|c i| := sum_nonneg fun _ _ => abs_nonneg _
  have hX : 0≤X := by dsimp only [X]; positivity
  have hδ : 0≤δ := le_min (by norm_num) (div_nonneg hX (by positivity))
  obtain ⟨v,hv,hcharge⟩ := charge_spread n c (B*z) j k hjk
  let u : PathShell n := WithLp.toLp 2 (fun i => (1/B)*v i)
  have hu (i) : |u i|≤1/2 := by
    change |(1/B)*v i|≤1/2
    rw [abs_mul,abs_of_pos (one_div_pos.mpr hB)]
    calc _ ≤ (1/B)*(B/2) := mul_le_mul_of_nonneg_left (hv i) (one_div_pos.mpr hB).le
         _ = _ := by field_simp
  have he (i) : orderedLevels u i=(1/B)*orderedLevels v i :=
    congrFun (ordered_scale v (one_div_pos.mpr hB)) i
  have hz : X≤|∑ i,c i*orderedLevels u i-z| := by
    have hsum : ∑ i,c i*orderedLevels u i-z=(1/B)*(∑ i,c i*orderedLevels v i-B*z) := by
      simp_rw [he,mul_left_comm (c _) (1/B)]
      rw [←mul_sum,mul_sub]
      field_simp
    rw [hsum,abs_mul,abs_of_pos (one_div_pos.mpr hB)]
    have hh := mul_le_mul_of_nonneg_left hcharge (one_div_pos.mpr hB).le
    calc X = (1/B)*(|c k-c j|/(16*((n+1:ℕ):ℝ)^2)) := by dsimp only [X]; ring
         _ ≤ _ := hh
  let Q : Set (PathLabel n→ℝ) := Set.univ.pi fun i => Icc (u i-δ) (u i+δ)
  let params (ω : PathPauliDisorder) (i : PathLabel n) := pathPauliDisorderShell ω n i
  have hsubset : params ⁻¹' Q ⊆ {ω | (∀ l, |pathPauliDisorderShell ω n l|≤1) ∧ X/2≤|∑ i,c i*orderedLevels (pathPauliDisorderShell ω n) i-z|} := by
    intro ω hω
    have hclose (i) : |pathPauliDisorderShell ω n i-u i|≤δ := by
      have hi := hω i (Set.mem_univ i)
      change u i-δ≤pathPauliDisorderShell ω n i ∧ pathPauliDisorderShell ω n i≤u i+δ at hi
      exact abs_le.mpr ⟨by linarith only [hi.1],by linarith only [hi.2]⟩
    constructor
    · intro i
      have ht := abs_add_le (pathPauliDisorderShell ω n i-u i) (u i)
      rw [sub_add_cancel] at ht
      linarith only [ht,hclose i,hu i,(min_le_left (1/2:ℝ) (X/(2*p*(∑ i,|c i|))))]
    have hmove : |∑ i,c i*orderedLevels u i-∑ i,c i*orderedLevels (pathPauliDisorderShell ω n) i|≤
        (∑ i,|c i|)*(p*δ) := by
      rw [←sum_sub_distrib,sum_mul]
      apply (abs_sum_le_sum_abs ..).trans
      apply sum_le_sum
      intro i _
      rw [←mul_sub,abs_mul,abs_sub_comm]
      exact mul_le_mul_of_nonneg_left (ordered_box _ _ hclose i) (abs_nonneg _)
    have hδ' : δ*(2*p*(∑ i,|c i|))≤X := by
      rcases eq_or_lt_of_le (mul_nonneg (by positivity : 0≤2*(p:ℝ)) hM) with hh|hh
      · rw [←hh,mul_zero]; exact hX
      · exact (le_div_iff₀ hh).mp (min_le_right ..)
    have htri := abs_add_le (∑ i,c i*orderedLevels u i-∑ i,c i*orderedLevels (pathPauliDisorderShell ω n) i)
      (∑ i,c i*orderedLevels (pathPauliDisorderShell ω n) i-z)
    rw [sub_add_sub_cancel] at htri
    change X/2≤_
    linarith only [hz,hmove,hδ',htri]
  have hm := BlockDilations.prefix_measure n
  have hq : MeasurableSet Q := MeasurableSet.pi Set.countable_univ (fun _ _ => measurableSet_Icc)
  have hprob := measure_pi_gaussian_shifted_cube_lower (fun i => u i) hδ
    (fun i => by linarith only [(abs_le.mp (hu i)).1,(min_le_left (1/2:ℝ) (X/(2*p*(∑ i,|c i|))))])
    (fun i => by linarith only [(abs_le.mp (hu i)).2,(min_le_left (1/2:ℝ) (X/(2*p*(∑ i,|c i|))))])
  refine hprob.trans (le_trans ?_ (measureReal_mono hsubset))
  exact le_of_eq (congrArg ENNReal.toReal (hm.measure_preimage hq.nullMeasurableSet)).symm

#print axioms gaussian_charge_spread
end
end GaloisForLFunctions.HTGeometry.SpectralJets.OrderedCrossings
