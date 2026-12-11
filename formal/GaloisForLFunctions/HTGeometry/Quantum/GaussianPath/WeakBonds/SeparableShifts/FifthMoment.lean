import GaloisForLFunctions.HTGeometry.Quantum.GaussianPath.WeakBonds.SeparableShifts.OriginalWait

/-! # A doubly exponential fifth-moment floor for the original excursion -/

namespace GaloisForLFunctions.HTGeometry.WeakBonds.SeparableShifts
noncomputable section
open MeasureTheory Filter Set Real PrescribedTimes

/-- At half-budget the pair minimum equals the minimum over the onset
and the entire family of original first waits. -/
theorem joint_minimum (n P : ℕ) (x : PrefixIndex n → ℝ) :
    let σ := crossingOrigin n P (9/80) x
    IsLeast (insert σ (Set.range fun j : Fin (P/2+1) => crossingWait n P j.val x))
      (min σ (crossingWait n P (P/2) x)) := by
  intro σ
  constructor
  · rcases le_total σ (crossingWait n P (P/2) x) with h | h
    · rw [min_eq_left h]
      exact Set.mem_insert _ _
    · rw [min_eq_right h]
      exact Or.inr ⟨⟨P/2,Nat.lt_succ_self _⟩,rfl⟩
  · rintro y (rfl | ⟨j,rfl⟩)
    · exact min_le_left ..
    · exact (min_le_right ..).trans (crossingWait_antitone (Nat.le_of_lt_succ j.isLt) x)

/-- The smaller of the original onset and each original half-budget wait already
has a doubly exponential fifth-moment lower bound. The moment is extended valued. -/
theorem original_excursion_fifth_moment :
    ∃ C > (0:ℝ), ∀ᶠ k : ℕ in atTop,
      let n := k+1
      let K := n+2
      let P := nearHilbertContinuousCircuitBudget K
      let T := (2:ℝ)^(2^(6*(K/24)):ℕ)
      ∀ j ≤ P/2, ENNReal.ofReal (exp (-C*(K:ℝ)^2)*sqrt T) ≤
        ∫⁻ ω, ENNReal.ofReal ((min (crossingOrigin n P (9/80)
          (fun i => pathPauliDisorderShell ω n (pathCoeffEquiv n i)))
          (crossingWait n P j (fun i => pathPauliDisorderShell ω n (pathCoeffEquiv n i))))^5)
          ∂pathPauliDisorderLaw := by
  letI : IsProbabilityMeasure pathPauliDisorderLaw := by unfold pathPauliDisorderLaw; infer_instance
  obtain ⟨C,hC,hlaw⟩ := square_root_seam_original_wait
  refine ⟨C,hC,?_⟩
  filter_upwards [hlaw] with k hk
  intro n K P T j hj
  have hT : 1≤T := one_le_pow₀ (by norm_num)
  obtain ⟨E,hE,hprice,hclock⟩ := hk T ⟨hT,le_rfl⟩
  have hT₀ := zero_le_one.trans hT
  have hpow : T^5=(sqrt T)^10 := by
    rw [show 10=2*5 by norm_num,pow_mul,Real.sq_sqrt hT₀]
  have hp : exp (-C*(K:ℝ)^2)*sqrt T ≤ T^5*pathPauliDisorderLaw.real E := by
    apply (mul_le_mul_of_nonneg_right hprice (sqrt_nonneg T)).trans_eq
    rw [hpow]
    ring
  calc
    _ ≤ ENNReal.ofReal (T^5*pathPauliDisorderLaw.real E) := ENNReal.ofReal_le_ofReal hp
    _ = ∫⁻ ω, E.indicator (fun _ => ENNReal.ofReal (T^5)) ω ∂pathPauliDisorderLaw := by
      rw [lintegral_indicator hE,lintegral_const,Measure.restrict_apply MeasurableSet.univ,
        Set.univ_inter,ENNReal.ofReal_mul (pow_nonneg hT₀ _),
        ofReal_measureReal (measure_ne_top pathPauliDisorderLaw E)]
    _ ≤ _ := by
      apply lintegral_mono_ae
      filter_upwards [hclock] with ω hω
      by_cases he : ω∈E
      · rw [Set.indicator_of_mem he]
        exact ENNReal.ofReal_le_ofReal (pow_le_pow_left₀ hT₀
          (le_min (hω he).2.1.le ((hω he).2.2 j hj).le) _)
      · rw [Set.indicator_of_notMem he]
        exact bot_le

#print axioms joint_minimum
#print axioms original_excursion_fifth_moment
end
end GaloisForLFunctions.HTGeometry.WeakBonds.SeparableShifts
