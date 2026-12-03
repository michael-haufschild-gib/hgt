import GaloisForLFunctions.ArithmeticPositiveDuality.PrimeGas.TemperatureMixtures.PairComposition.Lower

/-! # Classification of factor pairs that detect a shared temperature -/

noncomputable section
namespace GaloisForLFunctions.ArithmeticPositiveDuality.PrimeGas.TemperatureMixtures.PairComposition

abbrev Excited := {n : ℕ+ // 2 ≤ n}

theorem excited_power (i : Excited) : 1 ≤ exponent i.val :=
  exponent_two ▸ exponent_mono.monotone i.property

/-- Correlation of the thermal weights is exactly the excess at the outgoing pair. -/
theorem excess_weights (μ : Law) (i j : ℕ+) :
    excess μ (exponent i) (exponent j) = weight μ (i*j)-weight μ i*weight μ j := by
  rw [excess, weight, exponent_mul]; rfl

theorem pair_bounds (μ : Law) (i j : Excited) :
    defect μ * (2*Real.sqrt (defect μ))^(exponent i.val+exponent j.val-2) ≤
      weight μ (i.val*j.val)-weight μ i.val*weight μ j.val ∧
    weight μ (i.val*j.val)-weight μ i.val*weight μ j.val ≤ exponent i.val*exponent j.val*defect μ := by
  rw [← excess_weights]
  exact ⟨sharp_lower μ (excited_power i) (excited_power j), linear_upper μ (excited_power i) (excited_power j)⟩

private theorem equal_pair_iff (μ : Law) (s : ℂ) (i j : ℕ+) :
    joint μ s i j = independent μ s i j ↔ excess μ (exponent i) (exponent j) = 0 := by
  have pos : (0:ℝ) < (i.val.totient : ℝ) := by exact_mod_cast Nat.totient_pos.mpr i.pos
  have nz : channel s (i*j) i ≠ 0 := mul_ne_zero (Complex.ofReal_ne_zero.mpr
    (Real.sqrt_pos.mpr pos).ne') (Complex.exp_ne_zero _)
  rw [joint, independent, ← Complex.ofReal_mul, mul_left_inj' nz, Complex.ofReal_inj,
    excess_weights, sub_eq_zero]

/-- Either vacuum factor hides all mixing. Every other single output decides global independence. -/
theorem classify (μ : Law) (s : ℂ) (i j : ℕ+) :
    joint μ s i j = independent μ s i j ↔ i = 1 ∨ j = 1 ∨ μ = single (center μ) := by
  rw [equal_pair_iff]
  by_cases hi : i=1
  · simp [hi, excess_weights, PartitionRange.weight_one]
  by_cases hj : j=1
  · simp [hj, excess_weights, PartitionRange.weight_one]
  have excited (n : ℕ+) (hn : n ≠ 1) : 2 ≤ n := by
    change 2 ≤ n.val
    have h : n.val ≠ 1 := fun e => hn (Subtype.ext e)
    have := n.pos
    omega
  simpa only [hi, hj, false_or] using zero_iff μ
    (excited_power ⟨i, excited i hi⟩) (excited_power ⟨j, excited j hj⟩)

theorem one_pair_iff_all (μ : Law) (s : ℂ) (i j : Excited) :
    joint μ s i.val j.val = independent μ s i.val j.val ↔
      ∀ k l, joint μ s k l = independent μ s k l := by
  rw [equal_pair_iff, zero_iff μ (excited_power i) (excited_power j), joint_iff, defect_zero_iff]

/-- A single outgoing probability is strictly larger for a shared draw exactly when the law is mixed. -/
theorem probability_increases_iff (μ : Law) (s : ℂ) (i j : Excited) :
    ‖independent μ s i.val j.val‖^2 < ‖joint μ s i.val j.val‖^2 ↔ μ ≠ single (center μ) := by
  have pos : (0:ℝ) < (i.val.val.totient : ℝ) := by exact_mod_cast Nat.totient_pos.mpr i.val.pos
  have ch : 0 < ‖channel s (i.val*j.val) i.val‖ := norm_pos_iff.mpr (mul_ne_zero
    (Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr pos).ne') (Complex.exp_ne_zero _))
  rw [sq_lt_sq₀ (norm_nonneg _) (norm_nonneg _), independent, joint, ← Complex.ofReal_mul,
    norm_mul, norm_mul, Complex.norm_real, Complex.norm_real,
    Real.norm_of_nonneg (mul_nonneg (weight_mem μ _).1 (weight_mem μ _).1),
    Real.norm_of_nonneg (weight_mem μ _).1, mul_lt_mul_iff_left₀ ch, ← sub_pos, ← excess_weights]
  have low := sharp_lower μ (excited_power i) (excited_power j)
  have nonneg := (mul_nonneg (defect_nonneg μ) (Real.rpow_nonneg
    (mul_nonneg (by norm_num : (0:ℝ) ≤ 2) (Real.sqrt_nonneg _)) _)).trans low
  have criterion := zero_iff μ (excited_power i) (excited_power j)
  exact ⟨fun h pure => h.ne' (criterion.mpr pure),
    fun mixed => lt_of_le_of_ne nonneg (fun e => mixed (criterion.mp e.symm))⟩

/-- Sharing the temperature preserves the cyclic-order multiplicity relative to the vacuum output. -/
theorem joint_odds (μ : Law) (s : ℂ) (i j : ℕ+) :
    ‖joint μ s i j‖^2 = (i.val.totient : ℝ)*‖joint μ s 1 (i*j)‖^2 := by
  have one : ((1:ℕ+):ℕ).totient = 1 := Nat.totient_one
  simp only [joint, one_mul, norm_mul, mul_pow, channel_norm_sq, one, Nat.cast_one]
  ring

/-- Relative counts at two outputs of the same independently prepared shell detect every mixed law. -/
theorem independent_odds (μ : Law) (s : ℂ) (i j : Excited) :
    ‖independent μ s i.val j.val‖^2 <
      (i.val.val.totient : ℝ)*‖independent μ s 1 (i.val*j.val)‖^2 ↔ μ ≠ single (center μ) := by
  have reference := (classify μ s 1 (i.val*j.val)).mpr (Or.inl rfl)
  rw [← reference, ← joint_odds, probability_increases_iff]

/-- At energy log 36 the (4,9) outcome falls below twice the (1,36) outcome exactly under mixing. -/
theorem state_thirty_six (μ : Law) (s : ℂ) :
    ‖independent μ s 4 9‖^2 < 2*‖independent μ s 1 36‖^2 ↔ μ ≠ single (center μ) := by
  have four : (4:ℕ).totient = 2 := Nat.totient_prime_pow_succ Nat.prime_two 1
  have h := independent_odds μ s ⟨4,by decide⟩ ⟨9,by decide⟩
  change _ < ((4:ℕ).totient : ℝ)*‖independent μ s 1 36‖^2 ↔ _ at h
  simpa only [four,Nat.cast_ofNat] using h

#print axioms pair_bounds
#print axioms classify
#print axioms one_pair_iff_all
#print axioms probability_increases_iff
#print axioms joint_odds
#print axioms independent_odds
#print axioms state_thirty_six

end GaloisForLFunctions.ArithmeticPositiveDuality.PrimeGas.TemperatureMixtures.PairComposition
