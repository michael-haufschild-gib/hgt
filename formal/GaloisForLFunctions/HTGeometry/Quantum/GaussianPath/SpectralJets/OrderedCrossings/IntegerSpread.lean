import GaloisForLFunctions.HTGeometry.Quantum.GaussianPath.SpectralJets.OrderedCrossings.GaussianSpread
import GaloisForLFunctions.HTGeometry.Quantum.GaussianPath.SpectralJets.OrderedCrossings.ChargeOscillation
import GaloisForLFunctions.HTGeometry.Quantum.GaussianPauliPrefixPhaseLaw
import GaloisForLFunctions.HTGeometry.Quantum.CircuitWindows.FluxOccupation.PathGaps

/-! # Uniform witnesses for integer relations at simple spectra in the unit box -/

open Finset Set MeasureTheory
namespace GaloisForLFunctions.HTGeometry.SpectralJets.OrderedCrossings
noncomputable section

/-- A true Gaussian prefix with all couplings in the unit box detects each
nonzero balanced integer charge. Every pivot gap there is nonzero. -/
theorem integer_witness (k : ℕ) (c : Fin (2^(k+3))→ℤ) (hc : c≠0) (hz : ∑ i,c i=0) :
    let n := k+1
    let B := (n+1:ℕ)*(2^(n+1):ℝ)^2+1
    let p := Fintype.card (PathLabel n)
    ∃ ω : PathPauliDisorder, let u := pathPauliDisorderShell ω n
      (∀ i, |u i|≤1) ∧ Function.Injective (orderedLevels u) ∧
      (∀ i, |orderedLevels u i|≤p) ∧
        1/(32*((n+1:ℕ):ℝ)^2*B)≤|∑ i,(c i:ℝ)*orderedLevels u i| := by
  classical
  intro n B p
  obtain ⟨i,j,hij,hstep⟩ := integer_jump c hc hz
  let d (v) := (c v:ℝ)
  let X := |d j-d i|/(16*((n+1:ℕ):ℝ)^2*B)
  let δ := min (1/2) (X/(2*(p:ℝ)*(∑ v,|d v|)))
  let U := {ω : PathPauliDisorder | (∀ l, |pathPauliDisorderShell ω n l|≤1) ∧
    X/2≤|∑ a,d a*orderedLevels (pathPauliDisorderShell ω n) a-0|}
  have hstep' : 1≤|d j-d i| := by dsimp only [d]; exact_mod_cast hstep
  have hM : 0<∑ v,|d v| := by
    obtain ⟨q,hq⟩ : ∃ q,c q≠0 := by by_contra! h; exact hc (funext h)
    exact (abs_pos.mpr (by dsimp only [d]; exact_mod_cast hq)).trans_le
      (single_le_sum (f:=fun v => |d v|) (fun _ _ => abs_nonneg _) (mem_univ q))
  have hB : 0<B := by dsimp only [B]; positivity
  have hp : 0<(p:ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  have hX : 0<X := div_pos (zero_lt_one.trans_le hstep') (by positivity)
  have hδ : 0<δ := lt_min (by norm_num) (div_pos hX (by positivity))
  have hprob : ((2*gaussianDensityFloor)*δ)^p≤pathPauliDisorderLaw.real U :=
    gaussian_charge_spread n d 0 i j hij
  have hU : pathPauliDisorderLaw U≠0 := by
    intro hzero
    have hpos := (pow_pos (mul_pos (mul_pos (by norm_num : 0<(2:ℝ)) gaussianDensityFloor_pos) hδ) p).trans_le hprob
    simpa only [measureReal_def,hzero,ENNReal.toReal_zero,lt_self_iff_false] using hpos
  obtain ⟨ω,hω,hmax⟩ := Measure.exists_mem_of_measure_ne_zero_of_ae hU
    (ae_restrict_of_ae (s:=U) gaussian_path_all_prefixes_maximally_projective)
  let u := pathPauliDisorderShell ω n
  let E := (isSelfAdjoint_pathHamiltonian u).isHermitian.eigenvalues
  obtain ⟨hu,hread⟩ := hω
  refine ⟨ω,hu,?_,?_,?_⟩
  · exact (((hmax k).injective.comp (qubitConfigFin (n+2)).symm.injective).comp (Tuple.sort _).injective)
  · intro a
    let q := (qubitConfigFin (n+2)).symm
    change |E (q (Tuple.sort (E ∘ q) a))|≤p
    refine (FluxOccupation.path_abs_energy u _).trans ?_
    simpa only [sum_const,card_univ,nsmul_eq_mul,mul_one] using sum_le_sum (s:=univ) (fun l _ => hu l)
  · rw [sub_zero] at hread
    refine le_trans ?_ hread
    have hden : 0<16*((n+1:ℕ):ℝ)^2*B := by positivity
    change 1/(32*((n+1:ℕ):ℝ)^2*B)≤(|d j-d i|/(16*((n+1:ℕ):ℝ)^2*B))/2
    calc _ = (1/(16*((n+1:ℕ):ℝ)^2*B))/2 := by ring
         _ ≤ _ := div_le_div_of_nonneg_right (div_le_div_of_nonneg_right hstep' hden.le) (by norm_num)

#print axioms integer_witness
end
end GaloisForLFunctions.HTGeometry.SpectralJets.OrderedCrossings
