import GaloisForLFunctions.HilbertMetric.Kernels.BentConfiguration
import Mathlib.Analysis.Asymptotics.SpecificAsymptotics
import Mathlib.Tactic.FunProp

/-!
# The cost of a mixed interpolation constraint

Four horizontal sites and an arbitrary finite set of transverse sites
collide. The slope of the prescribed transverse data is a, the bend is l
and the prescribed quadratic coefficient is μ. The inverse Gram energy
detects precisely the mismatch μ - l·a. Its singular part is of order
t⁻², with a coefficient determined by the bend. If the mismatch vanishes,
the unscaled energy tends to the squared length of a.
-/

open Filter Topology Matrix
namespace HilbertMetric.BentConfiguration

noncomputable section

/- We keep the exponential remainders continuous at zero. This also covers
vanishing components of the bend without a division by the component. -/
private def rem₂ (x : ℝ) := (Real.exp x - (1+x+x^2/2))/x^2 + 1/2

private def rem₁ (x : ℝ) := 1 + x*rem₂ x

private theorem rem₂_zero : rem₂ 0 = 1/2 := by simp [rem₂]
private theorem rem₁_zero : rem₁ 0 = 1 := by simp [rem₁]

private theorem rem₂_cont : ContinuousAt rem₂ 0 := by
  have h := (Real.exp_sub_sum_range_succ_isLittleO_pow 2).tendsto_div_nhds_zero
  have he : Tendsto (fun x : ℝ => (Real.exp x - (1+x+x^2/2))/x^2) (𝓝 0) (𝓝 0) := by
    simpa [Finset.sum_range_succ, Nat.factorial] using h
  rw [ContinuousAt,rem₂_zero]
  unfold rem₂
  simpa only [zero_add] using he.add (tendsto_const_nhds (x := (1/2:ℝ)))

private theorem rem₁_cont : ContinuousAt rem₁ 0 :=
  continuousAt_const.add (continuousAt_id.mul rem₂_cont)

private theorem exp_sub_one (x : ℝ) : Real.exp x - 1 = x*rem₁ x := by
  by_cases hx : x = 0
  · simp [hx]
  · unfold rem₁ rem₂
    field_simp
    ring

/-- The displacement along the horizontal axis has been divided by t². -/
private def pivot (t : ℝ) := rem₁ (t^2)

private theorem pivot_zero : pivot 0 = 1 := by simp [pivot,rem₁_zero]

private theorem pivot_cont : ContinuousAt pivot 0 := by
  exact rem₁_cont.comp_of_eq (continuousAt_id.pow 2) (by simp)

private theorem horizontal_exp (t : ℝ) : Real.exp (t^2)-1 = t^2*pivot t :=
  exp_sub_one _

private theorem exp_nine (t : ℝ) :
    Real.exp (t^2)^9 = 1 + (9*t^2)*rem₁ (9*t^2) := by
  have h : Real.exp (t^2)^9 = Real.exp (9*t^2) := by
    simpa using (Real.exp_nat_mul (t^2) 9).symm
  rw [h]
  linear_combination exp_sub_one (9*t^2)

private def linePart (t : ℝ) : ℝ :=
  let u := Real.exp (t^2)
  pivot t ^ 3 * u^3 * (u+1) * (u^2+u+1)

private def bentPart (m t : ℝ) : ℝ :=
  9*m*rem₁ (9*t^2) + t^2 * Real.exp (t^2)^9 * m^2 * rem₂ (m*t^4)

private theorem horizontal_scale (m t : ℝ) :
    horizontal (Real.exp (t^2)) (Real.exp (m*t^4)-1) =
      t^6 * (linePart t + bentPart m t) + m*t^4 := by
  unfold horizontal linePart bentPart
  rw [horizontal_exp,exp_sub_one (m*t^4)]
  unfold rem₁ at *
  dsimp [pivot]
  have h := exp_nine t
  unfold rem₁ at h
  linear_combination m*t^4*h

private def mixedPart (l t : ℝ) : ℝ :=
  l^2 * (rem₂ (t^2) - l*t*rem₂ (l*t^3)*(1+rem₁ (l*t^3)))

private theorem mixed_scale (l t : ℝ) :
    (Real.exp (l*t^3)-1)^2 = t^6*pivot t*l^2 - t^8*mixedPart l t := by
  rw [exp_sub_one]
  unfold pivot mixedPart rem₁
  ring

variable {ι : Type*} [Fintype ι]

private def scaledDenom (l : ι → ℝ) (t : ℝ) : ℝ :=
  pivot t * (linePart t + bentPart (sqLength l) t) + ∑ i, mixedPart (l i) t

private theorem factored_denom (l : ι → ℝ) (t : ℝ) :
    denom (Real.exp (t^2)) (Real.exp (sqLength l*t^4)-1)
        (fun i => Real.exp (l i*t^3)-1) = t^8*scaledDenom l t := by
  unfold denom scaledDenom
  rw [horizontal_exp,horizontal_scale]
  simp only [mixed_scale, Finset.sum_sub_distrib, ← Finset.mul_sum, sqLength]
  ring

/-- Coupling of the transverse slope and the transverse displacement. -/
def pairing (l a : ι → ℝ) : ℝ := ∑ i, l i*a i

private def scaledMismatch (l a : ι → ℝ) (μ t : ℝ) : ℝ :=
  μ*pivot t - ∑ i, l i*rem₁ (l i*t^3)*a i

private def matchedPart (l a : ι → ℝ) (t : ℝ) : ℝ :=
  ∑ i, l i*a i*(rem₂ (t^2) - l i*t*rem₂ (l i*t^3))

private theorem factored_mismatch (l a : ι → ℝ) (μ t : ℝ) :
    (Real.exp (t^2)-1)*(μ*t^2) - (∑ i, (Real.exp (l i*t^3)-1)*(t*a i)) =
      t^4 * scaledMismatch l a μ t := by
  unfold scaledMismatch
  rw [horizontal_exp, mul_sub (t^4), Finset.mul_sum]
  congr 1
  · ring
  · apply Finset.sum_congr rfl
    intro i _
    rw [exp_sub_one]
    ring

private theorem factored_match (l a : ι → ℝ) (t : ℝ) :
    scaledMismatch l a (pairing l a) t = t^2*matchedPart l a t := by
  unfold scaledMismatch pairing matchedPart
  rw [Finset.sum_mul, ← Finset.sum_sub_distrib, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  unfold pivot rem₁
  ring

private theorem cont_sum (f : ι → ℝ → ℝ) (h : ∀ i, ContinuousAt (f i) 0) :
    ContinuousAt (fun t => ∑ i, f i t) 0 :=
  tendsto_finsetSum (a := fun i => f i 0) (f := f) Finset.univ fun i _ => h i

private theorem rem₁_scaled (c : ℝ) (n : ℕ) :
    ContinuousAt (fun t => rem₁ (c*t^(n+1))) 0 :=
  rem₁_cont.comp_of_eq (f := fun t : ℝ => c*t^(n+1)) (by fun_prop) (by simp)

private theorem rem₂_scaled (c : ℝ) (n : ℕ) :
    ContinuousAt (fun t => rem₂ (c*t^(n+1))) 0 :=
  rem₂_cont.comp_of_eq (f := fun t : ℝ => c*t^(n+1)) (by fun_prop) (by simp)

private theorem denom_cont (l : ι → ℝ) : ContinuousAt (scaledDenom l) 0 := by
  have hl : ContinuousAt linePart 0 := by
    have hp := pivot_cont
    unfold linePart
    fun_prop
  have hb : ContinuousAt (bentPart (sqLength l)) 0 := by
    have hr : ContinuousAt (fun t : ℝ => rem₁ (9*t^2)) 0 := rem₁_scaled 9 1
    have hr' : ContinuousAt (fun t : ℝ => rem₂ (sqLength l*t^4)) 0 :=
      rem₂_scaled (sqLength l) 3
    unfold bentPart
    fun_prop
  refine (pivot_cont.mul (hl.add hb)).add
    (cont_sum (fun i => mixedPart (l i)) (fun i => ?_))
  have hr : ContinuousAt (fun t : ℝ => rem₁ (l i*t^3)) 0 := rem₁_scaled (l i) 2
  have hr' : ContinuousAt (fun t : ℝ => rem₂ (l i*t^3)) 0 := rem₂_scaled (l i) 2
  have hsq : ContinuousAt (fun t : ℝ => rem₂ (t^2)) 0 :=
    rem₂_cont.comp_of_eq (continuousAt_id.pow 2) (by simp)
  unfold mixedPart
  fun_prop

private theorem mismatch_cont (l a : ι → ℝ) (μ : ℝ) :
    ContinuousAt (scaledMismatch l a μ) 0 := by
  refine (pivot_cont.const_mul μ).sub (cont_sum
    (fun i t => l i*rem₁ (l i*t^3)*a i) fun i => ?_)
  exact ((rem₁_scaled (l i) 2).const_mul (l i)).mul continuousAt_const

private theorem matched_cont (l a : ι → ℝ) : ContinuousAt (matchedPart l a) 0 := by
  refine cont_sum (fun i t =>
    l i*a i*(rem₂ (t^2) - l i*t*rem₂ (l i*t^3))) fun i => ?_
  have hsq : ContinuousAt (fun t : ℝ => rem₂ (t^2)) 0 :=
    rem₂_cont.comp_of_eq (continuousAt_id.pow 2) (by simp)
  have hr : ContinuousAt (fun t : ℝ => rem₂ (l i*t^3)) 0 := rem₂_scaled (l i) 2
  fun_prop

private theorem denom_zero (l : ι → ℝ) : scaledDenom l 0 = 6 + 19*sqLength l/2 := by
  have h : ∑ i, mixedPart (l i) 0 = sqLength l * (1/2) := by
    unfold sqLength
    rw [Finset.sum_mul]
    simp [mixedPart,rem₂_zero]
  rw [scaledDenom,h]
  simp [linePart,bentPart,pivot_zero,rem₁_zero]
  ring

private theorem denom_pos (l : ι → ℝ) : 0 < scaledDenom l 0 := by
  have hm : 0 ≤ sqLength l := Finset.sum_nonneg fun i _ => sq_nonneg (l i)
  rw [denom_zero]
  positivity

variable [DecidableEq ι]

/-- The kernel is invertible on an entire punctured neighbourhood. -/
theorem eventually_isUnit (l : ι → ℝ) :
    ∀ᶠ t in 𝓝[≠] (0:ℝ), IsUnit (kernel l t) := by
  have hZ := (denom_cont l).eventually_ne (denom_pos l).ne'
  filter_upwards [self_mem_nhdsWithin,hZ.filter_mono nhdsWithin_le_nhds] with t ht hz
  have ht0 : t ≠ 0 := Set.mem_compl_singleton_iff.mp ht
  rw [kernel_eq]
  apply block_isUnit (Real.one_lt_exp_iff.mpr (by positivity))
  rw [factored_denom]
  exact mul_ne_zero (pow_ne_zero _ ht0) hz

/-- Factoring before taking the limit keeps the first nonzero term of the
Schur complement, even when several transverse components vanish. -/
private theorem eventually_scaled (l a : ι → ℝ) (μ : ℝ) :
    ∀ᶠ t in 𝓝[≠] (0:ℝ), t^2 * energy l a μ t =
      (t^2*sqLength a + (scaledMismatch l a μ t)^2 / scaledDenom l t) / pivot t := by
  have hZ := (denom_cont l).eventually_ne (denom_pos l).ne'
  filter_upwards [self_mem_nhdsWithin,hZ.filter_mono nhdsWithin_le_nhds] with t ht hz
  have ht0 : t ≠ 0 := Set.mem_compl_singleton_iff.mp ht
  have hu : 1 < Real.exp (t^2) := Real.one_lt_exp_iff.mpr (by positivity)
  have hd : denom (Real.exp (t^2)) (Real.exp (sqLength l*t^4)-1)
      (fun i => Real.exp (l i*t^3)-1) ≠ 0 := by
    rw [factored_denom]
    exact mul_ne_zero (pow_ne_zero _ ht0) hz
  have hp : pivot t ≠ 0 := by
    have h := (sub_pos.mpr hu).ne'
    rw [horizontal_exp] at h
    exact right_ne_zero_of_mul h
  dsimp only [energy]
  rw [kernel_eq, block_cost hu hd, factored_mismatch, factored_denom, horizontal_exp]
  have h : (∑ i, (t*a i)^2) = t^2*sqLength a := by
    simp only [mul_pow,sqLength,Finset.mul_sum]
  rw [h]
  field_simp

/-- Limiting singular quadratic form on data (μ,a). -/
def price (l a : ι → ℝ) (μ : ℝ) : ℝ :=
  (μ - pairing l a)^2 / (6 + 19*sqLength l/2)

omit [DecidableEq ι] in
theorem price_eq_zero_iff (l a : ι → ℝ) (μ : ℝ) :
    price l a μ = 0 ↔ μ = pairing l a := by
  have hd := (denom_pos l).ne'
  rw [denom_zero] at hd
  simp [price,div_eq_zero_iff,hd,sub_eq_zero]

/-- The unique divergent direction is dual to the mixed constraint. -/
theorem scaled_energy_limit (l a : ι → ℝ) (μ : ℝ) :
    Tendsto (fun t => t^2 * energy l a μ t) (𝓝[≠] (0:ℝ)) (𝓝 (price l a μ)) := by
  have hc : ContinuousAt (fun t : ℝ =>
      (t^2*sqLength a + (scaledMismatch l a μ t)^2 / scaledDenom l t) / pivot t) 0 :=
    (((continuousAt_id.pow 2).mul continuousAt_const).add
      (((mismatch_cont l a μ).pow 2).div (denom_cont l) (denom_pos l).ne')).div
        pivot_cont (by rw [pivot_zero]; exact one_ne_zero)
  refine Tendsto.congr' (f₁ := fun t =>
    (t^2*sqLength a + (scaledMismatch l a μ t)^2 / scaledDenom l t) / pivot t)
    ((eventually_scaled l a μ).mono fun _ h => h.symm) ?_
  apply tendsto_nhdsWithin_of_tendsto_nhds
  simpa [price,scaledMismatch,denom_zero,pivot_zero,rem₁_zero,pairing] using hc.tendsto

/-- In the hyperplane of compatible data the unscaled energy stays finite
and tends to the squared length of the transverse slope. -/
theorem matched_energy_limit (l a : ι → ℝ) :
    Tendsto (energy l a (pairing l a)) (𝓝[≠] (0:ℝ)) (𝓝 (sqLength a)) := by
  have hc : ContinuousAt (fun t : ℝ =>
      (sqLength a + t^2 * (matchedPart l a t)^2 / scaledDenom l t) / pivot t) 0 :=
    (continuousAt_const.add (((continuousAt_id.pow 2).mul
      ((matched_cont l a).pow 2)).div (denom_cont l) (denom_pos l).ne')).div
        pivot_cont (by rw [pivot_zero]; exact one_ne_zero)
  have he : ∀ᶠ t in 𝓝[≠] (0:ℝ), energy l a (pairing l a) t =
      (sqLength a + t^2 * (matchedPart l a t)^2 / scaledDenom l t) / pivot t := by
    filter_upwards [self_mem_nhdsWithin,eventually_scaled l a (pairing l a)] with t ht h
    have ht0 : t ≠ 0 := Set.mem_compl_singleton_iff.mp ht
    apply mul_left_cancel₀ (pow_ne_zero 2 ht0)
    rw [h,factored_match]
    ring
  refine Tendsto.congr' (f₁ := fun t =>
    (sqLength a + t^2 * (matchedPart l a t)^2 / scaledDenom l t) / pivot t)
    (he.mono fun _ h => h.symm) ?_
  apply tendsto_nhdsWithin_of_tendsto_nhds
  simpa [pivot_zero] using hc.tendsto

/-- A finite limit exists exactly on the mixed hyperplane. -/
theorem finite_limit_iff (l a : ι → ℝ) (μ : ℝ) :
    (∃ r, Tendsto (energy l a μ) (𝓝[≠] (0:ℝ)) (𝓝 r)) ↔ μ = pairing l a := by
  constructor
  · rintro ⟨r, hr⟩
    have ht : Tendsto (fun t : ℝ => t) (𝓝[≠] 0) (𝓝 0) := nhdsWithin_le_nhds
    have h : Tendsto (fun t => t^2 * energy l a μ t) (𝓝[≠] (0:ℝ)) (𝓝 0) := by
      simpa using (ht.pow 2).mul hr
    exact (price_eq_zero_iff l a μ).mp (tendsto_nhds_unique (scaled_energy_limit l a μ) h)
  · rintro rfl
    exact ⟨_,matched_energy_limit l a⟩

/-- The limiting form recovers every coordinate of the bend by polarization. -/
theorem recover (l : ι → ℝ) (i : ι) :
    (price l (fun j => if j = i then -1 else 0) 1 -
      price l (fun j => if j = i then 1 else 0) 1) / (4*price l 0 1) = l i := by
  have hd := (denom_pos l).ne'
  rw [denom_zero] at hd
  unfold price
  generalize 6 + 19*sqLength l/2 = D at hd ⊢
  simp [pairing,mul_ite]
  field_simp
  ring

end
end HilbertMetric.BentConfiguration
