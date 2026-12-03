import GaloisForLFunctions.HTGeometry.Quantum.GaussianPath.PrescribedTimes.SmallTimeLaw.DeadlineBounds.EnergyMoments.TaylorBounds
import GaloisForLFunctions.HTGeometry.Quantum.GaussianPath.PrescribedTimes.SmallTimeLaw.DeadlineBounds.GaussianTilt

/-! # Estimating Gaussian dilation from positive energy moments on a fixed event -/

open MeasureTheory Real Set Filter
namespace GaloisForLFunctions.HTGeometry.PrescribedTimes.SmallTimeLaw.DeadlineBounds.EnergyMoments
noncomputable section
variable {ι : Type*} [Fintype ι]

/-- Logarithm of the change in the Gaussian density apart from its normalization. -/
def argument (q : ℝ) (x : ι → ℝ) : ℝ := (1-q^2)*energy x/2

/-- Gaussian integral of the first `r` positive energy terms on the observed event. -/
def score (A : Set (ι → ℝ)) (q : ℝ) (r : ℕ) : ℝ :=
  q^Fintype.card ι * ∫ x in A, weight r (argument q x) ∂law ι

private theorem gaussian_moment (q b : ℝ) (h : 0<1-b*(1-q^2)) :
    (∫ x : ι → ℝ, exp (b*argument q x) ∂law ι) = 1/(sqrt (1-b*(1-q^2)))^Fintype.card ι := by
  let z := sqrt (1-b*(1-q^2))
  have he (x : ι → ℝ) : b*argument q x=-(z^2-1)*energy x/2 := by
    rw [show z^2=1-b*(1-q^2) from sq_sqrt h.le,argument]
    ring
  simp only [he]
  simpa only [setIntegral_univ,preimage_univ,probReal_univ] using
    tilted_mass (Set.univ : Set (ι → ℝ)) MeasurableSet.univ (q:=z) (sqrt_pos.mpr h)

private theorem integrable_exp (q b : ℝ) (h : 0<1-b*(1-q^2)) :
    Integrable (fun x : ι → ℝ => exp (b*argument q x)) (law ι) :=
  Integrable.of_integral_ne_zero (by rw [gaussian_moment q b h]; positivity)

private theorem weight_bounds {q : ℝ} (hq : q∈Ioc (0:ℝ) 1) (r : ℕ) :
    (∀ x : ι → ℝ, 0≤argument q x) ∧
    Integrable (fun x : ι → ℝ => exp (argument q x)) (law ι) ∧
    Integrable (fun x : ι → ℝ => weight r (argument q x)) (law ι) := by
  have hy (x : ι → ℝ) : 0≤argument q x := div_nonneg
    (mul_nonneg (sub_nonneg.mpr (pow_le_one₀ hq.1.le hq.2)) (sq_nonneg _)) two_pos.le
  have hi : Integrable (fun x : ι → ℝ => exp (argument q x)) (law ι) := by
    have h : 0<1-1*(1-q^2) := by linarith only [sq_pos_of_pos hq.1]
    simpa only [one_mul] using integrable_exp (ι:=ι) q 1 h
  have hm : Measurable (argument (ι:=ι) q) := (measurable_const.mul measurable_energy).div_const 2
  refine ⟨hy,hi,hi.mono' ((Finset.range r).measurable_sum (fun j _ => (hm.pow_const j).div_const _)).aestronglyMeasurable ?_⟩
  exact Eventually.of_forall fun x => (Real.norm_of_nonneg (weight_nonneg r (hy x))).trans_le
    (sub_nonneg.mp (remainder (hy x) (b:=1) le_rfl r).1)

private theorem dilation (A : Set (ι → ℝ)) (hA : MeasurableSet A) {q : ℝ} (hq : 0<q) :
    (law ι).real ((fun x : ι → ℝ => q⁻¹ • x) ⁻¹' A) =
      q^Fintype.card ι * ∫ x in A, exp (argument q x) ∂law ι := by
  have h := (eq_div_iff (pow_ne_zero _ hq.ne')).mp (tilted_mass A hA hq)
  simpa only [argument,neg_sub,mul_comm (q^Fintype.card ι)] using h.symm

/-- The omitted positive moments have an upper bound independent of the event. -/
theorem score_remainder (A : Set (ι → ℝ)) (hA : MeasurableSet A)
    {q b : ℝ} (hq : q∈Ioc (0:ℝ) 1) (hb : 1≤b) (hc : 0<1-b*(1-q^2)) (r : ℕ) :
    let err := (law ι).real ((fun x : ι → ℝ => q⁻¹ • x) ⁻¹' A)-score A q r
    0≤err ∧ b^r*err ≤ (q/sqrt (1-b*(1-q^2)))^Fintype.card ι := by
  intro err
  obtain ⟨hy,hi,hw⟩ := weight_bounds (ι:=ι) hq r
  have hj := integrable_exp (ι:=ι) q b hc
  let f (x : ι → ℝ) := exp (argument q x)-weight r (argument q x)
  have hf : Integrable f (law ι) := hi.sub hw
  have he : err=q^Fintype.card ι * ∫ x in A, f x ∂law ι := by
    dsimp only [err,score,f]
    rw [dilation A hA hq.1,integral_sub hi.integrableOn hw.integrableOn,mul_sub]
  rw [he]
  refine ⟨mul_nonneg (pow_nonneg hq.1.le _) (integral_nonneg (fun x => (remainder (hy x) hb r).1)),?_⟩
  have hh := (integral_mono ((hf.const_mul (b^r)).integrableOn (s:=A)) hj.integrableOn
    (fun x => (remainder (hy x) hb r).2)).trans
    (setIntegral_le_integral hj (Eventually.of_forall fun x => (exp_pos _).le))
  change (∫ x in A, b^r*f x ∂law ι) ≤ _ at hh
  rw [integral_const_mul,gaussian_moment q b hc] at hh
  rw [mul_left_comm,div_pow]
  exact (mul_le_mul_of_nonneg_left hh (pow_nonneg hq.1.le _)).trans_eq (mul_one_div ..)

/-- The contribution of the lowest orders has a separate upper bound even on the whole space. -/
theorem score_head (A : Set (ι → ℝ)) {q b : ℝ} (hq : q∈Ioc (0:ℝ) 1)
    (hb : b∈Icc (0:ℝ) 1) (hc : 0<1-b*(1-q^2)) (r : ℕ) :
    b^r*score A q r ≤ (q/sqrt (1-b*(1-q^2)))^Fintype.card ι := by
  obtain ⟨hy,_,hw⟩ := weight_bounds (ι:=ι) hq r
  have hj := integrable_exp (ι:=ι) q b hc
  have hh := (integral_mono ((hw.const_mul (b^r)).integrableOn (s:=A)) hj.integrableOn
    (fun x => head (hy x) hb r)).trans
    (setIntegral_le_integral hj (Eventually.of_forall fun x => (exp_pos _).le))
  change (∫ x in A, b^r*weight r (argument q x) ∂law ι) ≤ _ at hh
  rw [integral_const_mul,gaussian_moment q b hc] at hh
  rw [score,mul_left_comm,div_pow]
  exact (mul_le_mul_of_nonneg_left hh (pow_nonneg hq.1.le _)).trans_eq (mul_one_div ..)

#print axioms score_remainder
#print axioms score_head
end
end GaloisForLFunctions.HTGeometry.PrescribedTimes.SmallTimeLaw.DeadlineBounds.EnergyMoments
