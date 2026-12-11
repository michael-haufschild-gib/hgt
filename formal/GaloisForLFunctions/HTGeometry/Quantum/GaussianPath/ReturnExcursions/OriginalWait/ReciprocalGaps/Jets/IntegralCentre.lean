import GaloisForLFunctions.HTGeometry.Quantum.GaussianPath.ReturnExcursions.OriginalWait.ReciprocalGaps.Jets.GaussianRank
import GaloisForLFunctions.HTGeometry.Quantum.CircuitWindows.AccuracyScales.TenthPlateau.CutConditionedTransport

/-! # An exactly recurrent bounded physical centre with nonzero reciprocal detector -/

namespace GaloisForLFunctions.HTGeometry.ReturnExcursions.OriginalWait.ReciprocalGaps.Jets
noncomputable section
open SpectralJets Matrix MvPolynomial Finset Real Filter Topology
open PrescribedTimes AccuracyScales.TenthPlateau
open scoped Classical Matrix.Norms.L2Operator
open private base base_gap code code_injective from GaloisForLFunctions.HTGeometry.Quantum.GaussianPath.ReturnExcursions.OriginalWait.ReciprocalGaps.Onsite
open private longitudinal from GaloisForLFunctions.HTGeometry.Quantum.GaussianPath.ReturnExcursions.OriginalWait.ReciprocalGaps.Gaussian

/-- A dyadic longitudinal reference lies in the unit coupling cube. Its detector is
nonzero, every evolution costs at most one gate per bond, and every integer lap is exact. -/
theorem integral_centre (n : ℕ) :
    let K := n+2
    let D := 2^K
    ∃ u : PathShell n, (∀ i, |u i|≤1) ∧
      eval₂Hom GaussianInt.toComplex (fun i => (u (pathCoeffEquiv n i):ℂ)) (pathReciprocalDetector n)≠0 ∧
      (∀ t, Realizes (n+1) (unitaryEvolution (pathHamiltonian u) t)) ∧
      ∀ m : ℤ, unitaryEvolution (pathHamiltonian u) (2*π*D*(m:ℝ))=1 := by
  intro K D
  let o : Bits K := fun _ => false
  let h := fun i : Fin K => (2:ℝ)^i.val/(D:ℝ)
  have hd : 0 < D := Nat.two_pow_pos _
  have hd' : (D:ℝ)≠0 := by exact_mod_cast hd.ne'
  have hbase (j : Bits K) : onsite h j=onsite (base o) j/(D:ℝ) := by
    simp only [onsite,h,base,o,spin,Bool.false_eq_true,if_false,one_mul,mul_div_assoc,Finset.sum_div]
  have hi : Function.Injective (onsite h) := by
    intro j l he
    rw [hbase,hbase,div_left_inj' hd'] at he
    apply code_injective o
    have hh : (code o j:ℝ)=code o l := by linarith only [base_gap o j,base_gap o l,he]
    exact_mod_cast hh
  let u := Doublets.longitudinalShell h
  have hoff : ∀ l : PathLabel n, ¬IsDiagLabel l → u l=0 := by
    rintro (⟨i,a⟩|⟨i,ab⟩) ha
    · exact if_neg ha
    · rfl
  refine ⟨u,?_,simple_onsite_detector n h hi,fun t => realizes_one_gate_per_bond_of_isDiag u hoff t,?_⟩
  · rintro (⟨i,a⟩|⟨j,ab⟩)
    · change |if a=2 then h i else 0|≤1
      split
      · rw [abs_of_nonneg (by dsimp only [h]; positivity)]
        apply (div_le_one (by exact_mod_cast hd)).mpr
        exact_mod_cast Nat.pow_le_pow_right (by decide : 0 < 2) i.isLt.le
      · norm_num
    · change |(0:ℝ)|≤1; norm_num
  · intro m
    rw [longitudinal h,unitaryEvolution_diagonal_phase]
    let Z (j : Bits K) : ℤ := ∑ i : Fin K, (if j i then -1 else 1)*2^i.val
    have hZ (j) : onsite (base o) j=(Z j:ℝ) := by
      simp only [Z,onsite,Int.cast_sum,Int.cast_mul,Int.cast_pow,Int.cast_ofNat,base,o,spin,
        Bool.false_eq_true,if_false,one_mul]
      apply sum_congr rfl
      intro i _
      cases hji : j i <;> simp
    have hphase (j : Bits K) : Complex.exp (((-(2*π*(D:ℝ)*(m:ℝ)*onsite h j):ℝ):ℂ)*Complex.I)=1 := by
      rw [hbase,hZ]
      have hmul : 2*π*(D:ℝ)*(m:ℝ)*((Z j:ℝ)/D)=2*π*m*(Z j:ℝ) := by field_simp [hd']
      rw [hmul]
      convert Complex.exp_int_mul_two_pi_mul_I (-m*Z j) using 2
      push_cast
      ring
    simpa only [hphase] using (Matrix.diagonal_one : Matrix.diagonal (fun _ : Bits K => (1:ℂ))=1)

#print axioms integral_centre
end
end GaloisForLFunctions.HTGeometry.ReturnExcursions.OriginalWait.ReciprocalGaps.Jets
