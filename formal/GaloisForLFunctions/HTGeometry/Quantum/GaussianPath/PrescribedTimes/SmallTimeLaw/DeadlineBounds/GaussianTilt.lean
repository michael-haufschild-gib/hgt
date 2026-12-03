import GaloisForLFunctions.HTGeometry.Quantum.GaussianPath.PrescribedTimes.SmallTimeLaw.DeadlineBounds.BinomialBounds
import GaloisForLFunctions.HTGeometry.Quantum.GaussianPath.PrescribedTimes.SmallTimeLaw.RelativeDensity

/-! # Gaussian dilation recovers a long deadline from shorter ones -/

open MeasureTheory ProbabilityTheory Set Filter Real Topology
namespace GaloisForLFunctions.HTGeometry.PrescribedTimes.SmallTimeLaw.DeadlineBounds
open private residual from GaloisForLFunctions.HTGeometry.Quantum.GaussianPath.PrescribedTimes.SmallTimeLaw.DeadlineBounds.BinomialBounds
noncomputable section
variable {ι : Type*} [Fintype ι]
abbrev law (ι : Type*) [Fintype ι] := Measure.pi (fun _ : ι => gaussianReal 0 1)

/-- The Gaussian precision after taking a positive moment of order (j+1). -/
def scale (T : ℝ) (j : ℕ) : ℝ := sqrt (1+((j:ℝ)+1)*(T^2-1))

/-- One extra unit of Gaussian precision in the direction of the observed couplings. -/
def tilt (T : ℝ) (x : ι → ℝ) : ℝ := exp (-(T^2-1)*energy x/2)

theorem scale_bounds {T : ℝ} (hT : 1≤T) (j : ℕ) :
    T≤scale T j ∧ (scale T j)^2=1+((j:ℝ)+1)*(T^2-1) := by
  have ht : 0≤T^2-1 := sub_nonneg.mpr (one_le_pow₀ hT)
  have h : 0≤1+((j:ℝ)+1)*(T^2-1) := by positivity
  refine ⟨(le_sqrt (zero_le_one.trans hT) h).mpr ?_,sq_sqrt h⟩
  linarith only [mul_nonneg (Nat.cast_nonneg j : 0≤(j:ℝ)) ht]

theorem tilt_range {T : ℝ} (hT : 1≤T) (x : ι → ℝ) : tilt T x∈Ioc 0 1 := by
  refine ⟨exp_pos _,exp_le_one_iff.mpr ?_⟩
  have h : 0≤energy x := sq_nonneg _
  exact div_nonpos_of_nonpos_of_nonneg
    (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (sub_nonneg.mpr (one_le_pow₀ hT))) h) two_pos.le

theorem measurable_tilt (T : ℝ) : Measurable (tilt (ι:=ι) T) :=
  measurable_exp.comp ((measurable_const.mul measurable_energy).div_const 2)

/-- Radial exponential weighting of any event is exactly a Gaussian dilation. -/
theorem tilted_mass (A : Set (ι → ℝ)) (hA : MeasurableSet A) {q : ℝ} (hq : 0<q) :
    (∫ x in A, exp (-(q^2-1)*energy x/2) ∂law ι) =
      (law ι).real ((fun x : ι → ℝ => q⁻¹ • x) ⁻¹' A)/q^Fintype.card ι := by
  let μ := law ι
  have he : μ.real ((fun x : ι → ℝ => q⁻¹ • x) ⁻¹' A) = ∫ x in A, likelihood q x ∂μ := by
    rw [measureReal_def,←Measure.map_apply (f:=fun x : ι → ℝ => q⁻¹ • x) (by fun_prop) hA,
      gaussian_inverse_scale_law hq,withDensity_apply _ hA]
    apply (integral_eq_lintegral_of_nonneg_ae _ (measurable_likelihood q).aestronglyMeasurable).symm
    exact Eventually.of_forall fun x => mul_nonneg (pow_nonneg hq.le _) (exp_pos _).le
  rw [eq_div_iff (pow_ne_zero _ hq.ne'),mul_comm]
  simpa only [likelihood,integral_const_mul] using he.symm

theorem tilt_moments {T : ℝ} (hT : 1≤T) (A : Set (ι → ℝ)) (hA : MeasurableSet A) (j : ℕ) :
    (∫ x in A, (tilt T x)^(j+1) ∂law ι) =
      (law ι).real ((fun x : ι → ℝ => (scale T j)⁻¹ • x) ⁻¹' A)/(scale T j)^Fintype.card ι := by
  obtain ⟨hq,hq2⟩ := scale_bounds hT j
  have he (x : ι → ℝ) : (tilt T x)^(j+1) = exp (-((scale T j)^2-1)*energy x/2) := by
    rw [tilt,←exp_nat_mul,hq2]
    congr 1
    push_cast
    ring
  simp only [he,tilted_mass A hA (zero_lt_one.trans_le (hT.trans hq))]

/-- The uncertainty in a binomial bound uses only the Gaussian dimension
and the deadline ratio. -/
def width (m : ℕ) (T : ℝ) (r : ℕ) : ℝ :=
  1-binomialSum r (fun j => 1/(scale T j)^m)

theorem width_integral {T : ℝ} (hT : 1≤T) (r : ℕ) :
    width (Fintype.card ι) T r=∫ x : ι → ℝ, (1-tilt T x)^r ∂law ι := by
  have hb (j : ℕ) : (∫ x : ι → ℝ, (tilt T x)^(j+1) ∂law ι) = 1/(scale T j)^Fintype.card ι := by
    simpa using tilt_moments hT (Set.univ : Set (ι → ℝ)) MeasurableSet.univ j
  simpa only [probReal_univ,hb,width] using
    residual (μ:=law ι) (tilt T) (measurable_tilt T) (fun x => ⟨(tilt_range hT x).1.le,(tilt_range hT x).2⟩) r

/-- For an inverse-homogeneous passage time, the long-deadline
probability lies in a finite interval determined by shorter deadlines.
The interval widths tend to zero independently of the passage time. -/
theorem deadline_bounds (F : (ι → ℝ) → ℝ) (hf : Measurable F)
    (hom : ∀ b>(0:ℝ), ∀ x, b*F (b • x)=F x)
    (a T : ℝ) (hT : 1≤T) :
    let p (t : ℝ) := (law ι).real {x | F x≤t}
    let m := Fintype.card ι
    (∀ r, p (a*T)-binomialSum r (fun j => p (a*T/scale T j)/(scale T j)^m) ∈
      Icc 0 (width m T r)) ∧ Tendsto (width m T) atTop (𝓝 0) := by
  intro p m
  let A := {x | F x≤a*T}
  have hA : MeasurableSet A := measurableSet_le hf measurable_const
  have ha (j) : (∫ x in A, (tilt T x)^(j+1) ∂law ι)=p (a*T/scale T j)/(scale T j)^m := by
    rw [tilt_moments hT A hA]
    have hq := zero_lt_one.trans_le (hT.trans (scale_bounds hT j).1)
    have he : (fun x : ι → ℝ => (scale T j)⁻¹ • x) ⁻¹' A={x | F x≤a*T/scale T j} := by
      ext x
      change F ((scale T j)⁻¹ • x)≤a*T ↔ F x≤a*T/scale T j
      rw [←hom _ (inv_pos.mpr hq) x,div_eq_inv_mul]
      exact (mul_le_mul_iff_right₀ (inv_pos.mpr hq)).symm
    rw [he]
  have hb (j : ℕ) : (∫ x : ι → ℝ, (tilt T x)^(j+1) ∂law ι)=1/(scale T j)^m := by
    simpa using tilt_moments hT (Set.univ : Set (ι → ℝ)) MeasurableSet.univ j
  obtain ⟨hbound,hlim⟩ := moment_bounds (μ:=law ι) A (tilt T) (measurable_tilt T) (tilt_range hT)
  constructor
  · simpa only [ha,hb,width,p,A] using hbound
  · change Tendsto (fun r => 1-binomialSum r (fun j => 1/(scale T j)^m)) atTop (𝓝 0)
    simpa only [hb] using hlim

end
end GaloisForLFunctions.HTGeometry.PrescribedTimes.SmallTimeLaw.DeadlineBounds
