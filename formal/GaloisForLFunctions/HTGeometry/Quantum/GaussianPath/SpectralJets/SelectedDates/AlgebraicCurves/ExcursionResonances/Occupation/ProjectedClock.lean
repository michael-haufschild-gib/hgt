import GaloisForLFunctions.HTGeometry.Quantum.GaussianPath.SpectralJets.SelectedDates.AlgebraicCurves.ExcursionResonances.FirstWait
import GaloisForLFunctions.HTGeometry.Quantum.GaussianPath.SpectralJets.SelectedDates.AlgebraicCurves.ExcursionResonances.SeparatingEnds
import GaloisForLFunctions.HTGeometry.Quantum.GaussianPath.AdaptiveSampling.Weyl

/-! # Haar phases away from the closing pair on the actual first-wait clock -/

open Finset Set Filter Topology MeasureTheory
open scoped Matrix.Norms.L2Operator
namespace GaloisForLFunctions.HTGeometry.SpectralJets.SelectedDates.AlgebraicCurves.ExcursionResonances
open PrecisionReturns AdaptiveSampling EntrySensitivity.PrescribedCharacters
open private deletion_of_test from GaloisForLFunctions.HTGeometry.Quantum.GaussianPath.AdaptiveSampling.Aliasing
noncomputable section

/-- Remove the observed moving endpoint from the phases anchored at the other.
Every positive multiple of the elapsed clock is free on the remaining levels. -/
theorem outside_free {I : Type*} [Fintype I] [DecidableEq I] (E : I → ℝ) (i j : I) (hij : i≠j)
    (τ : ℝ) (hres : ∀ m : I → ℤ, (∑ p, m p)=0 →
      (∃ l : ℤ, τ*(∑ p, (m p:ℝ)*E p)=2*Real.pi*l) → ∀ p, m p=m i*pairCharge i j p)
    (L : ℕ) (hL : 0<L) :
    FreeAtStep (fun p : {p : {z // z≠j} // p≠⟨i,hij⟩} => E p.val.val-E j) ((L:ℝ)*τ) := by
  apply deletion_of_test (projectiveFrequency E j) ((L:ℝ)*τ) ⟨i,hij⟩
  intro w l hw he
  let m := extendRow j w
  let n (p : I) := (L:ℤ)*m p
  have hn : ∑ p, n p=0 := by simp only [n,m,←mul_sum,extendRow_sum,mul_zero]
  have hv : (∑ p, (n p:ℝ)*E p)=(L:ℝ)*finiteTorusCharacterDetuning w (projectiveFrequency E j) := by
    simp only [n,Int.cast_mul,Int.cast_natCast,mul_assoc,←mul_sum]
    exact congrArg ((L:ℝ)*·) (extendRow_value j w E)
  have H := hres n hn ⟨l,by rw [hv,←mul_assoc,mul_comm τ (L:ℝ),he,mul_comm]⟩
  have hni : n i=0 := by simp only [n,m,extendRow,dif_pos hij,hw,mul_zero]
  funext p
  have hnp : (L:ℤ)*w p=0 := by
    have hp := H p.val
    rw [hni,zero_mul] at hp
    simpa only [n,m,extendRow_off] using hp
  exact (mul_eq_zero.mp hnp).resolve_left (Int.natCast_ne_zero.mpr hL.ne')

/-- If the full clock is resonant, its closing gap moves by a rational
number of turns. A nonzero integer multiple of that gap is the only
possible obstruction to full equidistribution. -/
theorem free_or_rational {I : Type*} [Fintype I] [DecidableEq I] (E : I → ℝ) (i j : I) (τ : ℝ)
    (hres : ∀ m : I → ℤ, (∑ p, m p)=0 →
      (∃ l : ℤ, τ*(∑ p, (m p:ℝ)*E p)=2*Real.pi*l) → ∀ p, m p=m i*pairCharge i j p) :
    FreeAtStep (projectiveFrequency E j) τ ∨ ∃ q : ℚ, τ*(E i-E j)/(2*Real.pi)=(q:ℝ) := by
  classical
  by_cases hf : FreeAtStep (projectiveFrequency E j) τ
  · exact Or.inl hf
  right
  unfold FreeAtStep at hf
  push Not at hf
  obtain ⟨w,l,hw,hne⟩ := hf
  let m := extendRow j w
  have hval : (∑ p, (m p:ℝ)*E p)=finiteTorusCharacterDetuning w (projectiveFrequency E j) := extendRow_value j w E
  have hm := hres m (extendRow_sum j w) ⟨l,by rw [hval,hw,mul_comm]⟩
  have hmi : m i≠0 := by
    intro h
    apply extendRow_ne j w hne
    funext p
    change m p=0
    simpa only [h,zero_mul] using hm p
  have hrow : (∑ p, (m p:ℝ)*E p)=(m i:ℝ)*(E i-E j) := by
    rw [←pair_action i j E,mul_sum]
    apply sum_congr rfl
    intro p _
    rw [←mul_assoc,←Int.cast_mul,←hm]
  refine ⟨(l:ℚ)/(m i:ℚ),?_⟩
  rw [←hval,hrow] at hw
  push_cast
  apply (div_eq_div_iff two_pi_pos.ne' (Int.cast_ne_zero.mpr hmi)).mpr
  linear_combination hw

/-- Almost surely, after the first robust crossing the first actual scalar
wait and every integer multiple thereof sample the full Haar law on all
levels outside the closing pair, from every origin. -/
theorem gaussian_first_wait_outside_haar :
    ∀ᵐ ω ∂pathPauliDisorderLaw, ∀ᶠ k : ℕ in atTop, let K := k+3
      let u := pathPauliDisorderShell ω (k+1)
      let H : selfAdjoint (Register K) := ⟨pathHamiltonian u,isSelfAdjoint_pathHamiltonian u⟩
      let P := nearHilbertContinuousCircuitBudget K
      let E := H.2.isHermitian.eigenvalues
      ∃ σ>0, orbitCircuitDistance H P σ=9/80 ∧ (∀ t∈Ico 0 σ, orbitCircuitDistance H P t<9/80) ∧
        let v := firstVisit H σ 0 (1/10)
        ∃ (i j : Fin K → Bool) (hij : i≠j),
          (∃ q : ℤ, v*(E i-E j)=2*Real.pi*((q:ℝ)+SharpOccupation.physicalArc (1/10))) ∧
          ∀ L : ℕ, 0<L → ∀ a : ℝ,
            let f (p : {p : {z // z≠j} // p≠⟨i,hij⟩}) := E p.val.val-E j
            Tendsto (integerClockPrefixLaw (fun n : ℕ =>
              finiteClockPhasePoint f (a+(n:ℝ)*((L:ℝ)*(v-σ))))) atTop (𝓝 (finiteTorusHaarProbabilityMeasure _)) := by
  filter_upwards [gaussian_first_wait_resonances] with ω hw
  filter_upwards [hw] with k hk
  intro K u H P E
  obtain ⟨σ,hp,hc,hbefore,i,j,hij,hgap,hres⟩ := hk
  exact ⟨σ,hp,hc,hbefore,i,j,hij,hgap,fun L hL a => affine_phaseLaw _ _ _
    (outside_free E i j hij _ hres L hL)⟩

#print axioms gaussian_first_wait_outside_haar
end
end GaloisForLFunctions.HTGeometry.SpectralJets.SelectedDates.AlgebraicCurves.ExcursionResonances
