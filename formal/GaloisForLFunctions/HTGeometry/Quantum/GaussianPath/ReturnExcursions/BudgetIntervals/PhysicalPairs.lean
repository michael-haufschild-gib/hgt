import GaloisForLFunctions.HTGeometry.Quantum.GaussianPath.ReturnExcursions.BudgetIntervals.EarlyProbability
import GaloisForLFunctions.HTGeometry.Quantum.GaussianPath.LocalSimulation.PhysicalSpeed.ExponentialDates
import GaloisForLFunctions.HTGeometry.Quantum.GaussianPath.ReturnExcursions.Iterated.SubcriticalWait

/-! # The lower tail of the actual first wait from scale-invariant budget comparisons -/

open Filter Finset MeasureTheory Real Set
namespace GaloisForLFunctions.HTGeometry.ReturnExcursions.BudgetIntervals
open PrescribedTimes PrescribedTimes.ShortWindows
noncomputable section

/-- Every polynomial starting budget leaves room for all M³ blocks of
M further gates below half the near-Hilbert crossing budget. -/
theorem polynomial_budget_room (c : ℕ) : ∀ᶠ K : ℕ in atTop,
    K^c+(blockGates K)^4 ≤ nearHilbertContinuousCircuitBudget K/2 := by
  obtain ⟨N,hN⟩ := eventually_atTop.mp
    (Iterated.eventually_half_budget (SharpOccupation.polynomial_subcritical 1))
  filter_upwards [eventually_ge_atTop (5*(N+10)),
    Iterated.eventually_half_budget (SharpOccupation.polynomial_subcritical (c+1))] with K hK hpoly
  let d := K/5
  let m := blockGates K
  have hd : 10 ≤ d := by dsimp [d]; omega
  have hKd : K+1 ≤ 5*(d+1) := by dsimp [d]; omega
  have hbase := hN d (by dsimp [d]; omega)
  change d^1 ≤ (2^d/(64*(d+1)))/2 at hbase
  rw [pow_one,Nat.le_div_iff_mul_le (by decide),Nat.le_div_iff_mul_le (by positivity)] at hbase
  have hcoef : 256*(K+1) ≤ m := by
    change 256*(K+1) ≤ 2^d
    nlinarith only [hKd,hbase,Nat.mul_le_mul_right (d+1) hd]
  have hpow : m^4*m ≤ 2^K := by
    change (2^(K/5))^4*2^(K/5) ≤ 2^K
    rw [←pow_mul,←pow_add]
    exact Nat.pow_le_pow_right (by decide) (by omega)
  have hroom : 2*m^4 ≤ nearHilbertContinuousCircuitBudget K/2 := by
    apply (Nat.le_div_iff_mul_le (by decide)).mpr
    apply (Nat.le_div_iff_mul_le (by positivity : 0 < 64*(K+1))).mpr
    calc
      _ = m^4*(256*(K+1)) := by ring
      _ ≤ m^4*m := Nat.mul_le_mul_left _ hcoef
      _ ≤ _ := hpow
  have hdouble : 2*K^c ≤ nearHilbertContinuousCircuitBudget K/2 := by
    have h := Nat.mul_le_mul_right (K^c) (show 2 ≤ K by omega)
    rw [pow_succ] at hpoly
    exact h.trans ((Nat.mul_comm K (K^c)).trans_le hpoly)
  change K^c+m^4 ≤ nearHilbertContinuousCircuitBudget K/2
  omega

/-- The strict comparison between two original first waits is unchanged
by multiplying every physical coupling by the same positive number. -/
theorem relative_gain_scale (n P s t : ℕ) (x : PrefixIndex n → ℝ) {a : ℝ} (ha : 0 < a) (r : ℝ) :
    crossingWait n P s (a • x) < r*crossingWait n P t (a • x) ↔
      crossingWait n P s x < r*crossingWait n P t x := by
  rw [←smul_crossingWait n P s ha x,←smul_crossingWait n P t ha x,mul_left_comm r a,
    mul_lt_mul_iff_right₀ ha]

/-- An early return on the original chain forces almost equal first waits
at most of the larger return budgets. The only discarded draws have a
physical half-budget return within one unit of the first crossing. -/
theorem gaussian_original_early_return_comparisons :
    ∀ᶠ k : ℕ in atTop, let K := k+3
      let m := blockGates K
      let P := nearHilbertContinuousCircuitBudget K
      let Δ (s : ℕ) (ω : PathPauliDisorder) := crossingWait (k+1) P s (prefixPoint k ω)
      let μ := pathPauliDisorderLaw
      let err := 2*(Fintype.card (ChainLabel K):ℝ)*exp (-((2:ℝ)^((1/2:ℝ)*(K:ℝ)))^2/2)
      ∀ s, s+m^4 ≤ P/2 →
        μ.real {ω | Δ s ω ≤ (2:ℝ)^m} ≤ μ.real {ω |
          (advances (fun i => Δ (s+i*m) ω) (1+1/(m:ℝ)) (m^3)).card ≤ m^2}+err ∧
        ((m^3-m^2:ℕ):ℝ)*μ.real {ω | Δ s ω ≤ (2:ℝ)^m} ≤
          (∑ i ∈ range (m^3), μ.real {ω | Δ (s+i*m) ω < (1+1/(m:ℝ))*Δ (s+(i+1)*m) ω})+
            (m:ℝ)^3*err := by
  have htail := LocalPatches.PhysicalSpeed.gaussian_early_exponential_onset_or_return
    (γ:=0) (β:=1/2) (by norm_num)
  filter_upwards [htail] with k hk
  intro K m P Δ μ err s hs
  let B := {ω | Δ (P/2) ω ≤ 1}
  let r := 1+1/(m:ℝ)
  let A (i : ℕ) := {ω | Δ (s+i*m) ω < r*Δ (s+(i+1)*m) ω}
  let F (i : ℕ) := {ω | max 1 (Δ (s+i*m) ω) < r*max 1 (Δ (s+(i+1)*m) ω)}
  letI : IsProbabilityMeasure pathPauliDisorderLaw := by unfold pathPauliDisorderLaw; infer_instance
  simp only [zero_mul,rpow_zero] at hk
  have hB : μ.real B ≤ err :=
    (measureReal_mono (μ:=μ) (fun ω (h : ω ∈ B) => Or.inr ⟨P/2,le_rfl,h⟩)).trans hk
  have hfloor (ω : PathPauliDisorder) (hb : ω∉B) (i : ℕ) (hi : i ≤ m^3) :
      1 ≤ Δ (s+i*m) ω := by
    have hj : i*m ≤ m^4 := by simpa only [pow_succ m 3] using Nat.mul_le_mul_right m hi
    have hend : 1 < Δ (P/2) ω := lt_of_not_ge hb
    exact hend.le.trans (crossingWait_antitone (by omega) (prefixPoint k ω))
  constructor
  · let S := {ω | (advances (fun i => Δ (s+i*m) ω) r (m^3)).card ≤ m^2}
    have hsub : {ω | Δ s ω ≤ (2:ℝ)^m} ⊆ S ∪ B := by
      intro ω h
      by_cases hb : ω ∈ B
      · exact Or.inr hb
      · apply Or.inl
        have he : advances (waitAt (k+1) P s m (prefixPoint k ω)) r (m^3) =
            advances (fun i => Δ (s+i*m) ω) r (m^3) := by
          apply Finset.filter_congr
          intro i hi
          have hl := mem_range.mp hi
          change (r*max 1 (Δ (s+(i+1)*m) ω) ≤ max 1 (Δ (s+i*m) ω)) ↔ _
          rw [max_eq_right (hfloor ω hb i hl.le),max_eq_right (hfloor ω hb (i+1) hl)]
        have hsmall := early_first_wait_few_advances (k+1) P s m (show 0 < m by
          dsimp only [m,blockGates]; positivity) (prefixPoint k ω) h
        change (advances (waitAt (k+1) P s m (prefixPoint k ω)) r (m^3)).card ≤ m^2 at hsmall
        rwa [he] at hsmall
    exact ((measureReal_mono (μ:=μ) hsub).trans (measureReal_union_le _ _)).trans (add_le_add le_rfl hB)
  have hrow (i : ℕ) (hi : i ∈ range (m^3)) : μ.real (F i) ≤ μ.real (A i)+err := by
    have hsub : F i ⊆ A i ∪ B := by
      intro ω h
      by_cases hb : ω ∈ B
      · exact Or.inr hb
      · have hl := mem_range.mp hi
        apply Or.inl
        simpa only [F,A,mem_setOf_eq,max_eq_right (hfloor ω hb i hl.le),
          max_eq_right (hfloor ω hb (i+1) hl)] using h
    exact ((measureReal_mono hsub).trans (measureReal_union_le _ _)).trans (add_le_add le_rfl hB)
  have h := gaussian_early_return_budget_intervals k s
  change ((m^3-m^2:ℕ):ℝ)*μ.real {ω | Δ s ω ≤ (2:ℝ)^m} ≤ ∑ i ∈ range (m^3), μ.real (F i) at h
  apply h.trans
  have hh := Finset.sum_le_sum hrow
  simpa only [Finset.sum_add_distrib,Finset.sum_const,card_range,nsmul_eq_mul,Nat.cast_pow] using hh

#print axioms polynomial_budget_room
#print axioms relative_gain_scale
#print axioms gaussian_original_early_return_comparisons
end
end GaloisForLFunctions.HTGeometry.ReturnExcursions.BudgetIntervals
