import GaloisForLFunctions.ArithmeticPositiveDuality.PrimeGas.TemperatureMixtures.PartitionRange.Bounds

/-! # Attainable Gibbs traces and calibration of the composition line -/

noncomputable section
namespace GaloisForLFunctions.ArithmeticPositiveDuality.PrimeGas.TemperatureMixtures.PartitionRange

open Set OccupationRefinement.NormalizedTrace

/-- All traces between the two extremal values occur at the same prime-two reading. -/
theorem attainable (b : Temperature) (m : Level) :
    {x : ℝ | ∃ μ : Law, center μ = m ∧ partition b μ = x} =
      Icc (partition b (single m)) (1+m.val*((riemannZeta (b.val : ℂ)).re-1)) := by
  rw [← endpoints_value b m]
  ext x
  constructor
  · rintro ⟨μ, hm, rfl⟩
    simpa only [Set.mem_Icc, hm] using partition_bounds b μ
  · rintro ⟨hx, hy⟩
    let l := partition b (single m)
    let u := partition b (endpoints m)
    change l ≤ x at hx
    change x ≤ u at hy
    by_cases eqn : l = u
    · exact ⟨single m, Subtype.ext (single_average _), le_antisymm hx (hy.trans_eq eqn.symm)⟩
    have hgap : 0 < u-l := sub_pos.mpr (lt_of_le_of_ne (hx.trans hy) eqn)
    let t : Level := ⟨(x-l)/(u-l), div_nonneg (sub_nonneg.mpr hx) hgap.le,
      (div_le_one₀ hgap).mpr (sub_le_sub_right hy l)⟩
    refine ⟨blend t (endpoints m) (single m), Subtype.ext ?_, ?_⟩
    · change average _ = m.val
      rw [average_blend, average_endpoints, single_average]; ring
    · rw [partition_blend]
      change t.val*u + (1-t.val)*l = x
      calc
        _ = t.val*(u-l)+l := by ring
        _ = x := by rw [show t.val*(u-l) = x-l from div_mul_cancel₀ _ hgap.ne']; ring

/-- The interval collapses precisely when the observed prime is fully blocked or fully transmitted. -/
theorem interval_collapses (b : Temperature) (m : Level) :
    partition b (single m) = partition b (endpoints m) ↔ m.val = 0 ∨ m.val = 1 := by
  have hc : center (single m) = m := Subtype.ext (single_average m)
  have traces := (equality_cases b (single m)).2
  have fourth := upper_four_eq (single m)
  rw [hc] at traces fourth
  rw [traces, ← fourth, single_average, weight, single_moment, exponent_four, Real.rpow_two]
  constructor
  · intro h
    have hp : m.val*(m.val-1)=0 := by linarith only [h]
    exact (mul_eq_zero.mp hp).imp_right sub_eq_zero.mp
  · rintro (h | h) <;> simp [h]

/-- A single ordinary partition reading at any β>1 identifies the unattenuated gas. -/
theorem zeta_reading_iff (b : Temperature) (μ : Law) :
    ContinuousLinearMap.opTrace (gibbs μ (b.val : ℂ) (base_domain _ _ b.property)) =
      riemannZeta (b.val : ℂ) ↔ μ = single 1 := by
  have ordinary : (partition b (single 1) : ℂ) = riemannZeta (b.val : ℂ) := by
    simpa [temperature] using pure_partition b 1 (show 0 < (1 : Level).val from zero_lt_one)
  rw [trace_eq, ← ordinary, Complex.ofReal_inj]
  constructor
  · intro equal
    have h := shell_gap b (μ := μ) (ν := single 1) (fun n => (weight_mem μ n).2.trans_eq
      (weight_clear n).symm) 2
    rw [equal, sub_self, weight_clear, weight_two] at h
    have hm : center μ = (1 : Level) := Subtype.ext (le_antisymm (average_mem μ).2
      (sub_nonpos.mp (nonpos_of_mul_nonpos_right h (boltzmann_pos _ _))))
    exact ((equality_cases b μ).1.mp (by simpa only [hm] using equal)).trans (congrArg single hm)
  · exact congrArg (partition b)

/-- At the ordinary zeta reading, conservation of all split probabilities picks out Re(s)=1/2. -/
theorem calibrated_split (b : Temperature) (μ : Law) (s : ℂ) :
    (ContinuousLinearMap.opTrace (gibbs μ (b.val : ℂ) (base_domain _ _ b.property)) = riemannZeta (b.val : ℂ) ∧
      ∃ T : Gas →ₗᵢ[ℂ] PairGas, ∀ f x, T f x = wave μ s f x) ↔ μ = single 1 ∧ s.re=1/2 := by
  rw [zeta_reading_iff]
  constructor
  · rintro ⟨rfl, h⟩
    exact ⟨rfl, by simpa [temperature] using (shifted_isometry 1 zero_lt_one s).mp h⟩
  · rintro ⟨rfl, h⟩
    exact ⟨rfl, (shifted_isometry 1 zero_lt_one s).mpr (by simpa [temperature] using h)⟩

#print axioms attainable
#print axioms interval_collapses
#print axioms zeta_reading_iff
#print axioms calibrated_split

end GaloisForLFunctions.ArithmeticPositiveDuality.PrimeGas.TemperatureMixtures.PartitionRange
