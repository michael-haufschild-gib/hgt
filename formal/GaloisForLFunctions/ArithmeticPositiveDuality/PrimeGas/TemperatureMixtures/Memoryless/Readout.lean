import GaloisForLFunctions.ArithmeticPositiveDuality.PrimeGas.TemperatureMixtures.Memoryless.Classification
import GaloisForLFunctions.ArithmeticPositiveDuality.PrimeGas.TemperatureMixtures.SpectralEdge.BoundaryTrace.CompositionThreshold

/-! # Detecting the isometric split with any finite positive exponential waiting rate -/

noncomputable section
namespace GaloisForLFunctions.ArithmeticPositiveDuality.PrimeGas.TemperatureMixtures.Memoryless
open Set MeasureTheory SpectralEdge SpectralEdge.BoundarySeries

private theorem energy_nonneg (n : ℕ+) : 0 ≤ energy n :=
  Real.log_nonneg (by exact_mod_cast n.property)

private theorem unit_moment {z : ℝ} (hz : 0 ≤ z) :
    (∫ u : Level, u.val^z ∂volume) = 1/(1+z) := by
  rw [unitInterval.measurePreserving_coe.integral_comp unitInterval.measurableEmbedding_coe
    (fun x : ℝ => x^z),integral_Icc_eq_integral_Ioc,
    ← intervalIntegral.integral_of_le zero_le_one,integral_rpow (Or.inl (by linarith only [hz])),
    Real.one_rpow,Real.zero_rpow (by linarith only [hz] : z+1≠0),sub_zero,add_comm z]

/-- Exponential waiting gives the normalized resolvent of the logarithmic energy. -/
theorem exponential_weight (a : Rate) (n : ℕ+) :
    weight (exponential a) n = a.val/(a.val+energy n) := by
  change (∫ r : Level, r.val^exponent n ∂volume.map (sample a)) = _
  rw [integral_map (continuous_sample a).aemeasurable (continuous_power (exponent_nonneg n)).aestronglyMeasurable]
  have simplify (u : Level) : (sample a u).val ^ exponent n = u.val^(energy n/a.val) := by
    change (u.val^(energy 2/a.val))^exponent n = _
    rw [← Real.rpow_mul u.property.1,exponent]
    congr 1
    field_simp [(rate_pos a).ne',log_two_pos.ne']
  simp_rw [simplify]
  rw [unit_moment (div_nonneg (energy_nonneg n) a.property.le)]
  field_simp [(rate_pos a).ne',(add_pos_of_pos_of_nonneg a.property (energy_nonneg n)).ne']

/-- One excited outgoing norm on the isometric line determines the measurement rate. -/
theorem recover_rate (a : Rate) (s : ℂ) (hs : s.re=1/2) (n : ℕ+) (hn : 1<n) :
    energy n * gain (exponential a) s n / (1-gain (exponential a) s n) = a.val := by
  have e : 0 < energy n := Real.log_pos (by exact_mod_cast hn)
  have den := add_pos a.property e
  change energy n * (weight (exponential a) n * Real.exp ((1/2-s.re)*energy n)) /
    (1 - weight (exponential a) n * Real.exp ((1/2-s.re)*energy n)) = a.val
  rw [hs,sub_self,zero_mul,Real.exp_zero,mul_one,exponential_weight]
  have rest : 1-a.val/(a.val+energy n) = energy n/(a.val+energy n) := by
    apply (eq_div_iff den.ne').mpr
    rw [sub_mul,one_mul,div_mul_cancel₀ _ den.ne',add_sub_cancel_left]
  rw [rest]
  field_simp [den.ne',e.ne']

private def reference : Rate := ⟨energy 2,log_two_pos⟩

private theorem reference_uniform : exponential reference = uniformGas := by
  let oneShape : Shape := ⟨1,show (0:ℝ)<1 from zero_lt_one⟩
  apply Subtype.ext
  change volume.map (sample reference) = volume.map (draw oneShape)
  have left : sample reference = id := by
    funext u
    apply Subtype.ext
    change u.val^(energy 2/energy 2)=u.val
    rw [div_self log_two_pos.ne',Real.rpow_one]
  have right : draw oneShape = unitInterval.symm := by
    funext u
    apply Subtype.ext
    exact congrArg (fun x : ℝ => 1-x) (Real.rpow_one u.val)
  rw [left,right,Measure.map_id,unitInterval.measurePreserving_symm.map_eq]

/-- Changing the rate changes all outgoing norms by bounded factors independent of the input. -/
private theorem gain_comparison (a b : Rate) (s : ℂ) (n : ℕ+) :
    gain (exponential a) s n ≤ (1+a.val/b.val)*gain (exponential b) s n := by
  have t (x : Rate) : 0 < x.val+energy n := add_pos_of_pos_of_nonneg x.property (energy_nonneg n)
  have w : weight (exponential a) n ≤ (1+a.val/b.val)*weight (exponential b) n := by
    rw [exponential_weight,exponential_weight,← mul_div_assoc,
      add_mul,one_mul,div_mul_cancel₀ _ (rate_pos b).ne',div_le_div_iff₀ (t a) (t b)]
    nlinarith only [sq_nonneg a.val,mul_nonneg b.property.le (energy_nonneg n)]
  change weight (exponential a) n * Real.exp _ ≤ (1+a.val/b.val)*(weight (exponential b) n * Real.exp _)
  rw [← mul_assoc]
  exact mul_le_mul_of_nonneg_right w (Real.exp_pos _).le

private theorem mass_as_power (μ : Law) (s : ℂ) (n : ℕ+) (t : ℝ) :
    (outputMass μ s n)^t = (gain μ s n)^((2:ℝ)*t) := by
  rw [outputMass_eq,← Real.rpow_two,← Real.rpow_mul (gain_nonnegative _ _ _)]

private theorem transport (a b : Rate) (s : ℂ) (p : ℕ+) {t : ℝ} (ht : 0<t)
    (h : Summable fun k : ℕ => (outputMass (exponential b) s (p^k))^t) :
    Summable fun k : ℕ => (outputMass (exponential a) s (p^k))^t := by
  let c := 1+a.val/b.val
  have hc : 0 ≤ c := add_nonneg zero_le_one (div_nonneg a.property.le b.property.le)
  apply (h.mul_left (c^((2:ℝ)*t))).of_nonneg_of_le
  · intro k
    rw [mass_as_power]
    exact Real.rpow_nonneg (gain_nonnegative _ _ _) _
  · intro k
    simp only [mass_as_power]
    rw [← Real.mul_rpow hc (gain_nonnegative _ _ _)]
    exact Real.rpow_le_rpow (gain_nonnegative _ _ _) (gain_comparison a b _ _) (mul_nonneg (by norm_num) ht.le)

/-- The exact summation threshold is independent of the finite positive waiting rate. -/
theorem power_phase (a : Rate) (s : ℂ) (p : ℕ+) (hp : 2 ≤ p) {t : ℝ} (ht : 0<t) :
    (Summable fun k : ℕ => (outputMass (exponential a) s (p^k))^t) ↔
      1/2<s.re ∨ (s.re=1/2 ∧ 1/2<t) := by
  refine (Iff.intro (transport reference a s p ht) (transport a reference s p ht)).trans ?_
  rw [reference_uniform]
  exact power_sum_phase s p hp ht

/-- A finite positive memoryless readout detects the isometry line using powers of one input. -/
theorem readout_iff (a : Rate) (s : ℂ) (p : ℕ+) (hp : 2 ≤ p) :
    ((Summable fun k : ℕ => outputMass (exponential a) s (p^k)) ∧
      ¬Summable (fun k : ℕ => Real.sqrt (outputMass (exponential a) s (p^k)))) ↔ s.re=1/2 := by
  have one := power_phase a s p hp (t:=1) zero_lt_one
  have half := power_phase a s p hp (t:=1/2) (by norm_num)
  simp only [Real.rpow_one] at one
  simp only [← Real.sqrt_eq_rpow] at half
  rw [one,half]
  constructor
  · rintro ⟨up,down⟩
    exact up.elim (fun h => (down (Or.inl h)).elim) And.left
  · intro line
    rw [line]
    norm_num

/-- Classify all memoryless readouts by their law and by an observable criterion for
probability conservation of the original split. -/
theorem classify_readout (μ : Law) : HasMemorylessLaw μ ↔
    μ = single full ∨ μ = single vacuum ∨ ∃ a : Rate, μ = exponential a ∧
      (∀ n, weight μ n = a.val/(a.val+energy n)) ∧
      (∀ (s : ℂ) (p : ℕ+) (_ : 2 ≤ p),
        ((Summable fun k : ℕ => outputMass μ s (p^k)) ∧
          ¬Summable (fun k : ℕ => Real.sqrt (outputMass μ s (p^k)))) ↔
        ∃ V : Gas →ₗᵢ[ℂ] PairGas, ∀ f x, V f x = split s f x) := by
  rw [memoryless_iff_grid,grid_classification]
  constructor
  · rintro (h | h | ⟨a,rfl⟩)
    · exact Or.inl h
    · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr ⟨a,rfl,exponential_weight a,fun s p hp =>
        (readout_iff a s p hp).trans (split_isometric_iff s).symm⟩)
  · rintro (h | h | ⟨a,h,_⟩)
    · exact Or.inl h
    · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr ⟨a,h⟩)

#print axioms exponential_weight
#print axioms recover_rate
#print axioms power_phase
#print axioms classify_readout
end GaloisForLFunctions.ArithmeticPositiveDuality.PrimeGas.TemperatureMixtures.Memoryless
