import GaloisForLFunctions.ArithmeticPositiveDuality.PrimeGas.TemperatureMixtures.StateCalibration.SmallPowers
import GaloisForLFunctions.ArithmeticPositiveDuality.PrimeGas.TemperatureMixtures.PairComposition.Extremizers

/-! # Failure of relative variance control below the second moment -/

noncomputable section
namespace GaloisForLFunctions.ArithmeticPositiveDuality.PrimeGas.TemperatureMixtures.StateCalibration

open Set Filter PairComposition
open scoped Topology

/-- A rare full-transmission draw can dominate the second moment while leaving a smaller power
arbitrarily close to the prediction from the mean. -/
theorem rare_tail (b : Ioo (1:ℝ) 2) (K ε : Ioi (0:ℝ)) :
    ∃ μ : Law, 0 < average μ ∧ K.val < defect μ/(average μ)^2 ∧
      moment μ b.val < (1+ε.val)*(average μ)^b.val := by
  let k := (b.val+2)/2
  have bk : b.val < k := by dsimp only [k]; linarith only [b.property.2]
  have k2 : k < 2 := by dsimp only [k]; linarith only [b.property.2]
  have k1 := b.property.1.trans bk
  have lim (e : ℝ) (he : 0 < e) : Tendsto (fun u : ℝ => u^e) (𝓝[>] 0) (𝓝 0) := by
    have h := (Real.continuous_rpow_const he.le).continuousAt.tendsto
      (x := (0:ℝ))
    simpa only [Real.zero_rpow he.ne'] using h.mono_left (nhdsWithin_le_nhds : 𝓝[>] (0:ℝ) ≤ 𝓝 0)
  have small := (lim _ (sub_pos.mpr k2)).const_mul (4*(K.val+1))
  rw [mul_zero] at small
  have hid : Tendsto id (𝓝[>] (0:ℝ)) (𝓝 0) := tendsto_id.mono_left nhdsWithin_le_nhds
  have right : ∀ᶠ u : ℝ in 𝓝[>] 0, 0<u := self_mem_nhdsWithin
  obtain ⟨x,hx,hx1,tail,low⟩ := (right.and ((hid.eventually_lt_const zero_lt_one).and
    ((small.eventually_lt_const zero_lt_one).and ((lim _ (sub_pos.mpr bk)).eventually_lt_const ε.property)))).exists
  change x < 1 at hx1
  let u : Level := ⟨x,hx.le,hx1.le⟩
  let p : Level := ⟨x^k,Real.rpow_nonneg hx.le _,Real.rpow_le_one hx.le hx1.le (zero_lt_one.trans k1).le⟩
  let μ := twoPoint p 1 u
  have M {t : ℝ} (ht : 0 ≤ t) : moment μ t = p.val+(1-p.val)*x^t := by
    rw [moment_twoPoint _ _ _ ht]; change p.val*(1:ℝ)^t+_ = _
    rw [Real.one_rpow,mul_one]
  have m : average μ=p.val+(1-p.val)*x := by rw [← first_eq,M zero_le_one,Real.rpow_one]
  have p_le : p.val ≤ x := by
    simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_ge hx hx1.le k1.le
  have mx : x ≤ average μ := by
    have h : 0 ≤ p.val*(1-x) := mul_nonneg p.property.1 (sub_nonneg.mpr hx1.le)
    rw [m]; linarith only [h]
  have mp : 0 < average μ := hx.trans_le mx
  have m2 : average μ ≤ 2*x := by
    rw [m]; linarith only [p_le,mul_nonneg p.property.1 hx.le]
  have s : p.val ≤ second μ := by
    rw [second,M (by norm_num : (0:ℝ)≤2)]
    exact le_add_of_nonneg_right (mul_nonneg (sub_nonneg.mpr p.property.2) (Real.rpow_nonneg hx.le _))
  have sep : 4*(K.val+1)*x^2 < p.val := by
    have h := mul_lt_mul_of_pos_right tail (Real.rpow_pos_of_pos hx k)
    change 4*(K.val+1)*x^(2-k)*x^k < 1*x^k at h
    rw [mul_assoc,← Real.rpow_add hx,sub_add_cancel,Real.rpow_two,one_mul] at h
    exact h
  have Sbig : (K.val+1)*(average μ)^2 < second μ := by
    have scaled := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ mp.le m2 2)
      (add_nonneg (show 0 < K.val from K.property).le zero_le_one)
    linarith only [scaled,sep,s]
  refine ⟨μ,mp,(lt_div_iff₀ (sq_pos_of_pos mp)).mpr (by rw [variance_eq]; linarith only [Sbig]),?_⟩
  have hp : p.val = x^b.val*x^(k-b.val) := by rw [← Real.rpow_add hx,show b.val+(k-b.val)=k by ring]
  rw [M (zero_lt_one.trans b.property.1).le]
  calc
    _ ≤ p.val+x^b.val := by
      have h := mul_le_of_le_one_left (Real.rpow_nonneg hx.le b.val) (sub_le_self 1 p.property.1)
      linarith only [h]
    _ < (1+ε.val)*x^b.val := by
      rw [hp]
      linarith only [mul_lt_mul_of_pos_left low (Real.rpow_pos_of_pos hx b.val)]
    _ ≤ _ := mul_le_mul_of_nonneg_left (Real.rpow_le_rpow hx.le mx (zero_lt_one.trans b.property.1).le)
      (add_nonneg zero_le_one (show 0 < ε.val from ε.property).le)

/-- Even after exact calibration at prime two, the prime-three reading can be arbitrarily close to
one with unbounded relative dispersion. -/
theorem prime_three_exception (K ε : Ioi (0:ℝ)) :
    ∃ (μ : Law) (s : ℂ), K.val < defect μ/(average μ)^2 ∧ outputMass μ s 2=1 ∧
      1 < outputMass μ s 3 ∧ outputMass μ s 3 < (1+ε.val)^2 := by
  let i : Excited := ⟨2,le_rfl⟩
  let j : Excited := ⟨3,by decide⟩
  let b := exponent 3
  obtain ⟨μ,hm,hv,h⟩ := rare_tail ⟨b,exponent_three.1,exponent_three.2⟩ K ε
  let s : ℂ := (line μ i : ℂ)
  have unit : outputMass μ s i.val=1 := (unit_iff_line μ hm s i).mpr rfl
  have iden := transfer μ hm s i j unit
  change outputMass μ s 3 = Real.exp (2*(Real.log (weight μ 3)-exponent 3/exponent 2*Real.log (weight μ 2))) at iden
  rw [exponent_two,div_one,weight_two] at iden
  change outputMass μ s 3 = Real.exp (2*(Real.log (moment μ b)-b*Real.log (average μ))) at iden
  have positive : 0 < moment μ b := positive_moment μ hm exponent_three.1.le
  have ratio : outputMass μ s 3 = (moment μ b/(average μ)^b)^2 := by
    rw [iden,← Real.log_rpow hm, ← Real.log_div positive.ne' (Real.rpow_pos_of_pos hm _).ne',
      two_mul,Real.exp_add,Real.exp_log (div_pos positive (Real.rpow_pos_of_pos hm _)),sq]
  have disp : 0 < defect μ := (div_pos_iff_of_pos_right (sq_pos_of_pos hm)).mp (K.property.trans hv)
  have base := small_gap_pos μ hm disp exponent_three.1 exponent_three.2.le
  rw [gap,div_one,first_eq] at base
  refine ⟨μ,s,hv,unit,?_,?_⟩
  · rw [iden,Real.one_lt_exp_iff]
    exact mul_pos (by norm_num) base
  · rw [ratio,sq_lt_sq₀ (div_nonneg positive.le (Real.rpow_pos_of_pos hm b).le)
      (add_nonneg zero_le_one (show 0 < ε.val from ε.property).le)]
    exact (div_lt_iff₀ (Real.rpow_pos_of_pos hm b)).mpr h

#print axioms rare_tail
#print axioms prime_three_exception

end GaloisForLFunctions.ArithmeticPositiveDuality.PrimeGas.TemperatureMixtures.StateCalibration
