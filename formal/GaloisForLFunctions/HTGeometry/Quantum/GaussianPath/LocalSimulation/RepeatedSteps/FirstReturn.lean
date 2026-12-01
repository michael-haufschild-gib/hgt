import GaloisForLFunctions.HTGeometry.Quantum.GaussianPath.LocalSimulation.RepeatedSteps.FiniteRecords
import GaloisForLFunctions.HTGeometry.Quantum.GaussianPath.SpectralJets.SelectedDates.AlgebraicCurves.Outside.Card
import GaloisForLFunctions.HTGeometry.Quantum.GaussianPath.ReturnExcursions.Iterated.PhysicalCharge

/-! # Repeatable simulation at the original empty-circuit return -/

open Filter MeasureTheory Matrix Real
open scoped Matrix.Norms.L2Operator
namespace GaloisForLFunctions.HTGeometry.LocalPatches.RepeatedSteps
open SpectralJets.SelectedDates.AlgebraicCurves PrecisionReturns ReturnExcursions
noncomputable section
private abbrev Reg (K : ℕ) := Matrix (Fin K → Bool) (Fin K → Bool) ℂ

/-- The first empty-circuit return itself fits at error one tenth.
One finite record length excludes every smaller step circuit, at every
starting date, even with a freely chosen initial unitary. -/
theorem gaussian_first_return_repeated_step :
    ∀ᵐ ω ∂pathPauliDisorderLaw, ∀ᶠ k : ℕ in atTop, let K := k+3
      let H : selfAdjoint (Reg K) := ⟨pathHamiltonian (pathPauliDisorderShell ω (k+1)),
        isSelfAdjoint_pathHamiltonian _⟩
      let σ := Iterated.crossing H (nearHilbertContinuousCircuitBudget K) 0
      let v := firstVisit H σ 0 (1/10)
      HasProjectiveCircuitApproximation K (1/10) 0 (unitaryEvolution H.val v) ∧
      ∃ N : ℕ, ∀ C : TwoQubitCircuit K, 16*C.gateCount<2^K-2 → ∀ a : ℝ, ∀ B : unitary (Reg K),
        ∃ n≤N, ∀ z : ℂ, ‖z‖=1 → 1/10<‖unitaryEvolution H.val (a+(n:ℝ)*v)-z • (C.eval.val^n*B.val)‖ := by
  obtain ⟨_,hcycle⟩ := Iterated.gaussian_cycle_windows
  have hs : (1/10:ℝ)<sqrt 2 := by
    rw [Real.lt_sqrt (by norm_num)]; norm_num
  filter_upwards [gaussian_first_scalar_independent_ratios ℚ (1/10) (by norm_num) hs,hcycle]
    with ω hi hw
  filter_upwards [hw] with k hk
  intro K H σ v
  have hhi := ((hk 0 (Nat.zero_le _)).1 0)
  have hσ : 0<σ := hhi.1
  have hdist : orbitCircuitDistance H (nearHilbertContinuousCircuitBudget K) σ=9/80 := hhi.2.1
  have hout : 1/10<orbitCircuitDistance H 0 σ := by
    by_contra! hh
    obtain ⟨z,hz,C,hC,hfit⟩ := (hasProjectiveCircuitApproximation_iff_infDist _ 0 (1/10:ℝ)).mpr hh
    have hcheap : HasProjectiveCircuitApproximation K (1/10) (nearHilbertContinuousCircuitBudget K)
        (unitaryEvolution H.val σ) := ⟨z,hz,C,hC.trans (Nat.zero_le _),hfit⟩
    have hc := (hasProjectiveCircuitApproximation_iff_infDist ..).mp hcheap
    change orbitCircuitDistance H _ σ≤1/10 at hc
    linarith only [hdist,hc]
  obtain ⟨i,r,hir,_,hfree⟩ := hi k σ hσ hout
  refine ⟨(firstVisit_isLeast H σ 0 (by norm_num : (0:ℝ)<1/10)).1.2,?_⟩
  let s := (2^K-3)/16
  have hd : 3≤(2:ℕ)^K :=
    (by norm_num : 3≤2^3).trans (Nat.pow_le_pow_right (by decide) (by dsimp [K]; omega))
  have hau (C : TwoQubitCircuit K) (hC : C.gateCount ≤ s) :
      ¬ ∀ n : ℕ, ∃ z : ℂ, ‖z‖=1 ∧ ‖unitaryEvolution H.val ((n:ℝ)*v)-z • (C.eval.val^n)‖≤2*(1/10) := by
    intro hall
    have h := repeated_gate_floor H v C r (fun j : Outside i r => j.val) hfree
      (by norm_num : 2*(1/10:ℝ)<1/2) hall
    rw [card_outside i r hir,Fintype.card_fun,Fintype.card_fin,Fintype.card_bool] at h
    change 2^K-2≤C.gateCount*16 at h
    dsimp only [s] at hC
    omega
  obtain ⟨N,hN⟩ := finite_record (fun n : ℕ => unitaryEvolution H.val ((n:ℝ)*v))
    (by simp [unitaryEvolution]) s (1/10) hau
  refine ⟨N,fun C hC a B => ?_⟩
  let A : unitary (Reg K) := ⟨unitaryEvolution H.val a,unitaryEvolution_mem_unitary H.2 a⟩
  obtain ⟨n,hn,hm⟩ := hN C (by dsimp only [s]; omega) (B*A⁻¹)
  refine ⟨n,hn,fun z hz => (hm z hz).trans_eq ?_⟩
  have hU := unitaryEvolution_sub_mul H (a+(n:ℝ)*v) a
  rw [add_sub_cancel_left] at hU
  change unitaryEvolution H.val ((n:ℝ)*v)*A.val=_ at hU
  rw [←CStarRing.norm_mul_mem_unitary
    (unitaryEvolution H.val ((n:ℝ)*v)-z • (C.eval.val^n*(B*A⁻¹).val)) A.2,
    sub_mul,Matrix.smul_mul,hU,Matrix.mul_assoc (C.eval.val^n)]
  have hBA : (B*A⁻¹).val*A.val=B.val :=
    congrArg Subtype.val (show (B*A⁻¹)*A=B by rw [mul_assoc,inv_mul_cancel,mul_one])
  rw [hBA]

#print axioms gaussian_first_return_repeated_step
end
end GaloisForLFunctions.HTGeometry.LocalPatches.RepeatedSteps
