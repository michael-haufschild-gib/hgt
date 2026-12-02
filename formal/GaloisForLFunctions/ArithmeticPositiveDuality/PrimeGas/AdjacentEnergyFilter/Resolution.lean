import GaloisForLFunctions.ArithmeticPositiveDuality.PrimeGas.AdjacentEnergyFilter.Spectrum

/-! # Uniform recovery of single adjacent pairs by nonnegative polynomial filters -/

noncomputable section
namespace GaloisForLFunctions.ArithmeticPositiveDuality.PrimeGas.AdjacentEnergyFilter

open Set OccupationRefinement.NormalizedTrace OccupationRefinement.PolynomialReadout

/-- One filter resolves a specified pair throughout a half-plane, with error at most ε times |s|. -/
theorem approximate_pair (a ε : Ioi (0:ℝ)) (p : ℕ+) :
    ∃ Q : Polynomial ℝ, Q.eval (energy p) = 1 ∧ ∀ s : Positive, a.val ≤ s.val.re →
      ‖trace (Q^2) s - pair s.val p‖ ≤ ε.val * ‖s.val‖ := by
  classical
  let b : TraceTemperature := ⟨1+a.val,lt_add_of_pos_right _ a.property⟩
  obtain ⟨Q,hp,small⟩ := isolate b p ε
  refine ⟨Q,hp,fun s ha => ?_⟩
  have ht : HasSum (entry (Q^2) s.val) (trace (Q^2) s) := by
    rw [trace_eq]; exact (entry_summable _ _).hasSum
  let atom := fun n : ℕ+ => if n=p then pair s.val p else 0
  have h₀ : HasSum atom (pair s.val p) := hasSum_ite_eq _ _
  have err := ht.sub h₀
  let off := fun n : ℕ+ => if n=p then 0 else boltzmann b.val n*(Q.eval (energy n))^2
  have dom := (off_atom_summable b p Q).mul_right ‖s.val‖
  have bound (n : ℕ+) : ‖entry (Q^2) s.val n - atom n‖ ≤ off n * ‖s.val‖ := by
    by_cases eqn : n=p
    · subst n
      simp [entry,atom,off,hp]
    · simp only [entry,atom,off,if_neg eqn,sub_zero,Polynomial.eval_pow,norm_mul,Complex.norm_real,
        Real.norm_eq_abs,abs_of_nonneg (sq_nonneg (Q.eval (energy n)))]
      calc
        _ ≤ (Q.eval (energy n))^2 * (‖s.val‖*boltzmann b.val n) :=
          mul_le_mul_of_nonneg_left (pair_bound a s ha n) (sq_nonneg _)
        _ = _ := by ring
  calc
    _ = ‖∑' n, (entry (Q^2) s.val n - atom n)‖ := congrArg norm err.tsum_eq.symm
    _ ≤ ∑' n, ‖entry (Q^2) s.val n - atom n‖ := norm_tsum_le_tsum_norm err.summable.norm
    _ ≤ ∑' n, off n * ‖s.val‖ := err.summable.norm.tsum_le_tsum bound dom
    _ = leakage b p Q * ‖s.val‖ := tsum_mul_right
    _ ≤ _ := mul_le_mul_of_nonneg_right small.le (norm_nonneg _)

/-- Minimum real part of the first adjacent contrast on Re(s) ≥ a. -/
def gap (a : Ioi (0:ℝ)) := 1-boltzmann a.val 2

theorem gap_pos (a : Ioi (0:ℝ)) : 0 < gap a := by
  apply sub_pos.mpr
  rw [boltzmann,neg_mul,Real.exp_lt_one_iff]
  exact neg_neg_of_pos (mul_pos a.property (Real.log_pos (by norm_num : (1:ℝ)<(2:ℕ+).val)))

theorem first_real (a : Ioi (0:ℝ)) (s : Positive) (ha : a.val ≤ s.val.re) :
    gap a ≤ (pair s.val 1).re := by
  rw [pair_one,Complex.sub_re,Complex.one_re]
  apply sub_le_sub_left
  exact (Complex.re_le_norm _).trans ((norm_heat _ _).le.trans (boltzmann_antitone _ ha))

/-- One real polynomial gives a uniform positive real part on every bounded positive-half-plane window. -/
theorem positive_filter (a M : Ioi (0:ℝ)) :
    ∃ Q : Polynomial ℝ, Q.eval 0 = 1 ∧ ∀ s : Positive, a.val ≤ s.val.re → ‖s.val‖ ≤ M.val →
      gap a / 2 ≤ (trace (Q^2) s).re := by
  let ε := gap a / 2 / M.val
  have he : 0 < ε := div_pos (half_pos (gap_pos a)) M.property
  obtain ⟨Q,hQ,close⟩ := approximate_pair a ⟨ε,he⟩ 1
  refine ⟨Q,by simpa [energy] using hQ,fun s ha hM => ?_⟩
  have d := (Complex.abs_re_le_norm (trace (Q^2) s-pair s.val 1)).trans (close s ha)
  have gain : ε*‖s.val‖ ≤ gap a/2 := by
    calc
      _ ≤ ε*M.val := mul_le_mul_of_nonneg_left hM he.le
      _ = _ := div_mul_cancel₀ _ M.property.ne'
  have lower := (abs_le.mp (d.trans gain)).1
  rw [Complex.sub_re] at lower
  linarith only [lower,first_real a s ha]

/-- A positive perturbation 1+δQ² gives a quantitative nonzero trace at every original zero
in the same rectangle, for all positive δ with Q fixed. -/
theorem perturb_at_zeros (a T : Ioi (0:ℝ)) :
    ∃ Q : Polynomial ℝ, Q.eval 0 = 1 ∧ ∀ s : OpenStrip,
      a.val ≤ s.val.re → |s.val.im| ≤ T.val → riemannZeta s.val = 0 → ∀ δ : Ioi (0:ℝ),
      δ.val*(gap a/2) ≤ (trace (1+Polynomial.C δ.val*Q^2) ⟨s.val,s.property.1⟩).re := by
  let M : Ioi (0:ℝ) := ⟨1+T.val,show (0:ℝ) < 1+T.val from add_pos zero_lt_one (show 0 < T.val from T.property)⟩
  obtain ⟨Q,hQ,positive⟩ := positive_filter a M
  refine ⟨Q,hQ,fun s ha hi hz δ => ?_⟩
  have hM : ‖s.val‖ ≤ M.val := by
    have h := Complex.norm_le_abs_re_add_abs_im s.val
    rw [abs_of_pos s.property.1] at h
    exact h.trans (add_le_add s.property.2.le hi)
  rw [trace_perturb,(trace_one_zero_iff s).mpr hz,zero_add,Complex.re_ofReal_mul]
  exact mul_le_mul_of_nonneg_left (positive ⟨s.val,s.property.1⟩ ha hM) δ.property.le

#print axioms approximate_pair
#print axioms positive_filter
#print axioms perturb_at_zeros

end GaloisForLFunctions.ArithmeticPositiveDuality.PrimeGas.AdjacentEnergyFilter
