import GaloisForLFunctions.ArithmeticPositiveDuality.PrimeGas.TemperatureMixtures.PairComposition.Extremizers

/-! # Sharp upper slope for the composition excess near full transmission -/

noncomputable section
namespace GaloisForLFunctions.ArithmeticPositiveDuality.PrimeGas.TemperatureMixtures.PairComposition

open Set Filter
open scoped Topology

private theorem slope_one (a : ℝ) :
    Tendsto (fun x : ℝ => (x^a-1)/(x-1)) (𝓝[<] (1:ℝ)) (𝓝 a) := by
  have h := hasDerivAt_iff_tendsto_slope.mp
    (Real.hasDerivAt_rpow_const (x := (1:ℝ)) (p := a) (Or.inl one_ne_zero))
  have sub : Iio (1:ℝ) ⊆ ({1} : Set ℝ)ᶜ := fun _ hx => ne_of_lt hx
  have form : slope (fun x : ℝ => x^a) 1 = fun x => (x^a-1)/(x-1) := by
    funext x
    rw [slope_def_field, Real.one_rpow]
  simpa only [form, Real.one_rpow, mul_one] using h.mono_left (nhdsWithin_mono 1 sub)

/-- Any smaller upper coefficient fails even for arbitrarily small positive variances. -/
theorem upper_sharp {a b : ℝ} (ha : 1 ≤ a) (hb : 1 ≤ b) (C : Iio (a*b)) (δ : Ioi (0:ℝ)) :
    ∃ μ : Law, 0 < defect μ ∧ defect μ < δ.val ∧ C.val * defect μ < excess μ a b := by
  have hid : Tendsto id (𝓝[<] (1:ℝ)) (𝓝 1) := tendsto_id.mono_left nhdsWithin_le_nhds
  have small : Tendsto (fun x : ℝ => (x-1)^2/4) (𝓝[<] (1:ℝ)) (𝓝 0) := by
    simpa only [id_eq, sub_self, zero_pow (by decide : 2≠0), zero_div] using
      (((hid.sub_const 1).pow 2).div_const 4)
  have lim := (slope_one a).mul (slope_one b)
  have left : ∀ᶠ x : ℝ in 𝓝[<] 1, x < 1 := self_mem_nhdsWithin
  obtain ⟨x, pos, lt, hv, gap⟩ := ((hid.eventually_const_lt zero_lt_one).and
    (left.and ((small.eventually_lt_const δ.property).and (lim.eventually_const_lt C.property)))).exists
  let r : Level := ⟨x, pos.le, lt.le⟩
  let μ := twoPoint half r 1
  have variance : defect μ = (x-1)^2/4 := by
    rw [variance_twoPoint]
    change (1/2:ℝ)*(1-1/2)*(x-1)^2 = _
    ring
  have nonzero : x-1 ≠ 0 := sub_ne_zero.mpr lt.ne
  have hp : 0 < defect μ := variance ▸ div_pos (sq_pos_of_ne_zero nonzero) (by norm_num)
  refine ⟨μ, hp, variance ▸ hv, ?_⟩
  have eqn : ((x^a-1)/(x-1))*((x^b-1)/(x-1))*defect μ = excess μ a b := by
    rw [variance, excess_twoPoint _ _ _ (zero_le_one.trans ha) (zero_le_one.trans hb)]
    change _ = (1/2:ℝ)*(1-1/2)*(x^a-(1:ℝ)^a)*(x^b-(1:ℝ)^b)
    rw [Real.one_rpow, Real.one_rpow]
    field_simp [nonzero]
    ring
  exact (mul_lt_mul_of_pos_right gap hp).trans_eq eqn

/-- Every smaller power in a positive lower bound fails as the dispersion tends to zero. -/
theorem lower_power_sharp {a b : ℝ} (ha : 1 ≤ a) (hb : 1 ≤ b)
    (q : Iio ((a+b)/2)) (C δ : Ioi (0:ℝ)) :
    ∃ μ : Law, 0 < defect μ ∧ defect μ < δ.val ∧ excess μ a b < C.val*(defect μ)^q.val := by
  let d := a+b
  have diff : 0 < d/2-q.val := sub_pos.mpr q.property
  have hid : Tendsto id (𝓝[>] (0:ℝ)) (𝓝 0) := tendsto_id.mono_left nhdsWithin_le_nhds
  have lim : Tendsto (fun v : ℝ => (2:ℝ)^(d-2)*v^(d/2-q.val)) (𝓝[>] 0) (𝓝 0) := by
    have h := ((Real.continuous_rpow_const diff.le).continuousAt.tendsto.comp hid).const_mul ((2:ℝ)^(d-2))
    simpa only [Function.comp_def,id_eq,Real.zero_rpow diff.ne',mul_zero] using h
  have right : ∀ᶠ v : ℝ in 𝓝[>] 0, 0 < v := self_mem_nhdsWithin
  obtain ⟨v, hv, hmax, hδ, hC⟩ := (right.and ((hid.eventually_lt_const (by norm_num : (0:ℝ)<1/4)).and
    ((hid.eventually_lt_const δ.property).and (lim.eventually_lt_const C.property)))).exists
  obtain ⟨μ, var, exact_pair⟩ := fixed_variance ⟨v,hv.le,hmax.le⟩
  change defect μ = v at var
  refine ⟨μ,var ▸ hv, var ▸ hδ, ?_⟩
  rw [exact_pair ha hb, var]
  change v*(2*Real.sqrt v)^(d-2) < C.val*v^q.val
  calc
    _ = ((2:ℝ)^(d-2)*v^(d/2-q.val))*v^q.val := by
      rw [Real.mul_rpow (by norm_num : (0:ℝ) ≤ 2) (Real.sqrt_nonneg v), Real.sqrt_eq_rpow,
        ← Real.rpow_mul hv.le, mul_assoc ((2:ℝ)^(d-2)), ← Real.rpow_add hv,
        sub_add_cancel]
      have h := Real.rpow_add hv 1 ((1/2:ℝ)*(d-2))
      rw [Real.rpow_one, show 1+1/2*(d-2)=d/2 by ring] at h
      rw [h]; ring
    _ < _ := mul_lt_mul_of_pos_right hC (Real.rpow_pos_of_pos hv _)

#print axioms upper_sharp
#print axioms lower_power_sharp

end GaloisForLFunctions.ArithmeticPositiveDuality.PrimeGas.TemperatureMixtures.PairComposition
