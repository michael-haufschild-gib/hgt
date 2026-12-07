import GaloisForLFunctions.HTGeometry.Quantum.GaussianPath.UntouchedSites.LocalReturns.CommutatorCertificate

/-! # Window averages of finite cosine sums

A positive combination of cosines ∑ p_k cos(ω_k t) averaged over a window
[a,b] keeps only the mass at frequencies below Ω, up to 2/(Ω(b-a)) of the
rest. The mass at frequencies of size at least Ω is at least
(m₂ - Ω²)²/m₄ in terms of the second and fourth moments. A continuous
function bounded by G with a large window average exceeds a level θ on a
set of dates of proportionate measure. -/

open MeasureTheory Finset Real
namespace GaloisForLFunctions.HTGeometry.UntouchedSites.LocalReturns
noncomputable section
variable {ι : Type*} [Fintype ι]

/-- Mass carried by the frequencies of size at least Ω. -/
def highMass (p ω : ι → ℝ) (Ω : ℝ) : ℝ := ∑ k, if Ω ≤ |ω k| then p k else 0

theorem highMass_nonneg {p ω : ι → ℝ} (hp : ∀ k, 0 ≤ p k) (Ω : ℝ) : 0 ≤ highMass p ω Ω :=
  sum_nonneg fun k _ => by
    split_ifs
    · exact hp k
    · exact le_rfl

private theorem integral_cos_le (ω : ℝ) {a b : ℝ} (hab : a ≤ b) :
    ∫ t in a..b, cos (ω*t) ≤ b-a := by
  have h := intervalIntegral.integral_mono_on (μ:=volume) hab
    ((continuous_cos.comp (continuous_const.mul continuous_id)).intervalIntegrable a b)
    (continuous_const.intervalIntegrable a b) fun t _ => cos_le_one (ω*t)
  rwa [intervalIntegral.integral_const,smul_eq_mul,mul_one] at h

/-- One oscillation: the integral of cos(ωt) over any interval is at most 2/|ω|. -/
private theorem integral_cos_le_inv {ω Ω : ℝ} (hΩ : 0<Ω) (hω : Ω ≤ |ω|) (a b : ℝ) :
    ∫ t in a..b, cos (ω*t) ≤ 2/Ω := by
  have h0 : ω ≠ 0 := fun h => by
    rw [h,abs_zero] at hω
    exact (hΩ.trans_le hω).false
  rw [intervalIntegral.integral_comp_mul_left (fun x => cos x) h0,integral_cos,smul_eq_mul]
  have h1 : |ω⁻¹*(sin (ω*b)-sin (ω*a))| ≤ |ω|⁻¹*2 := by
    rw [abs_mul,abs_inv]
    apply mul_le_mul_of_nonneg_left _ (inv_nonneg.mpr (abs_nonneg _))
    linarith only [abs_sub (sin (ω*b)) (sin (ω*a)),abs_sin_le_one (ω*b),abs_sin_le_one (ω*a)]
  have h2 : |ω|⁻¹*2 ≤ 2/Ω := by
    rw [div_eq_mul_inv,mul_comm]
    exact mul_le_mul_of_nonneg_left (inv_anti₀ hΩ hω) zero_le_two
  exact (le_abs_self _).trans (h1.trans h2)

/-- Window integral of a cosine sum: low frequencies keep their mass, high
frequencies contribute at most 2/Ω each. -/
theorem integral_cosineSum_le {p ω : ι → ℝ} (hp : ∀ k, 0 ≤ p k) {a b Ω : ℝ} (hab : a ≤ b)
    (hΩ : 0<Ω) :
    ∫ t in a..b, ∑ k, p k*cos (ω k*t) ≤
      (b-a)*(∑ k, p k-highMass p ω Ω)+2/Ω*highMass p ω Ω := by
  have hint (k : ι) : IntervalIntegrable (fun t => p k*cos (ω k*t)) volume a b :=
    (continuous_const.mul
      (continuous_cos.comp (continuous_const.mul continuous_id))).intervalIntegrable a b
  rw [intervalIntegral.integral_finsetSum fun k _ => hint k]
  have hk (k : ι) : ∫ t in a..b, p k*cos (ω k*t) ≤
      (b-a)*(p k-if Ω ≤ |ω k| then p k else 0)+2/Ω*(if Ω ≤ |ω k| then p k else 0) := by
    rw [intervalIntegral.integral_const_mul]
    split_ifs with h
    · rw [sub_self,mul_zero,zero_add,mul_comm]
      exact mul_le_mul_of_nonneg_right (integral_cos_le_inv hΩ h a b) (hp k)
    · rw [sub_zero,mul_zero,add_zero,mul_comm]
      exact mul_le_mul_of_nonneg_right (integral_cos_le (ω k) hab) (hp k)
  calc
    _ ≤ ∑ k, ((b-a)*(p k-if Ω ≤ |ω k| then p k else 0)+
        2/Ω*(if Ω ≤ |ω k| then p k else 0)) := sum_le_sum fun k _ => hk k
    _ = _ := by
      unfold highMass
      rw [sum_add_distrib,←mul_sum,←mul_sum,sum_sub_distrib]

/-- Second and fourth moments bound the high-frequency mass from below:
(m₂ - Ω²)² ≤ m₄ · mass{|ω| ≥ Ω} for a probability weight. -/
theorem highMass_ge {p ω : ι → ℝ} (hp : ∀ k, 0 ≤ p k) (hone : ∑ k, p k=1) {Ω : ℝ}
    (hm : Ω^2 ≤ ∑ k, p k*ω k^2) :
    (∑ k, p k*ω k^2-Ω^2)^2 ≤ (∑ k, p k*ω k^4)*highMass p ω Ω := by
  let q : ι → ℝ := fun k => if Ω ≤ |ω k| then p k else 0
  have hq (k : ι) : 0 ≤ q k := by
    dsimp only [q]
    split_ifs
    · exact hp k
    · exact le_rfl
  have hqp (k : ι) : q k ≤ p k := by
    dsimp only [q]
    split_ifs
    · exact le_rfl
    · exact hp k
  -- frequencies below Ω carry at most Ω² of the second moment
  have hsplit : ∑ k, p k*ω k^2 ≤ ∑ k, q k*ω k^2+Ω^2 := by
    rw [←mul_one (Ω^2),←hone,mul_sum,←sum_add_distrib]
    apply sum_le_sum
    intro k _
    dsimp only [q]
    split_ifs with h
    · exact le_add_of_nonneg_right (mul_nonneg (sq_nonneg Ω) (hp k))
    · have hlt : ω k^2 ≤ Ω^2 := by
        rw [←sq_abs]
        exact pow_le_pow_left₀ (abs_nonneg _) (not_le.mp h).le 2
      rw [zero_mul,zero_add,mul_comm]
      exact mul_le_mul_of_nonneg_right hlt (hp k)
  have hcs : (∑ k, q k*ω k^2)^2 ≤ (∑ k, q k)*∑ k, q k*ω k^4 := by
    have h := sum_mul_sq_le_sq_mul_sq (univ : Finset ι) (fun k => √(q k))
      (fun k => √(q k)*ω k^2)
    have e1 (k : ι) : √(q k)*(√(q k)*ω k^2)=q k*ω k^2 := by
      rw [←mul_assoc,Real.mul_self_sqrt (hq k)]
    have e2 (k : ι) : √(q k)^2=q k := Real.sq_sqrt (hq k)
    have e3 (k : ι) : (√(q k)*ω k^2)^2=q k*ω k^4 := by
      rw [mul_pow,Real.sq_sqrt (hq k)]
      ring
    simpa only [e1,e2,e3] using h
  have h4 : ∑ k, q k*ω k^4 ≤ ∑ k, p k*ω k^4 :=
    sum_le_sum fun k _ => mul_le_mul_of_nonneg_right (hqp k) (by positivity)
  have hA : 0 ≤ ∑ k, p k*ω k^2-Ω^2 := sub_nonneg.mpr hm
  have hle : ∑ k, p k*ω k^2-Ω^2 ≤ ∑ k, q k*ω k^2 := by linarith only [hsplit]
  calc
    _ ≤ (∑ k, q k*ω k^2)^2 := pow_le_pow_left₀ hA hle 2
    _ ≤ (∑ k, q k)*∑ k, q k*ω k^4 := hcs
    _ ≤ (∑ k, q k)*∑ k, p k*ω k^4 :=
      mul_le_mul_of_nonneg_left h4 (sum_nonneg fun k _ => hq k)
    _ = _ := mul_comm _ _

/-- A continuous function bounded by G on a window exceeds θ on a set of
dates of measure at least (∫ g - θ(b-a))/(G-θ). -/
theorem measure_gt_ge {g : ℝ → ℝ} (hg : Continuous g) {a b G : ℝ} (θ : ℝ) (hab : a ≤ b)
    (hG : ∀ t ∈ Set.Icc a b, g t ≤ G) :
    (∫ t in a..b, g t)-θ*(b-a) ≤ (G-θ)*volume.real ({t | θ<g t} ∩ Set.Icc a b) := by
  let μ : Measure ℝ := volume.restrict (Set.Icc a b)
  have hint : Integrable g μ := hg.integrableOn_Icc
  have hnn : 0 ≤ᵐ[μ] fun t => G-g t :=
    ae_restrict_of_forall_mem measurableSet_Icc fun t ht => sub_nonneg.mpr (hG t ht)
  have hmk := mul_meas_ge_le_integral_of_nonneg hnn ((integrable_const G).sub hint) (G-θ)
  have hset : {t | G-θ ≤ G-g t}={t | θ<g t}ᶜ := by
    ext t
    simp only [Set.mem_setOf_eq,Set.mem_compl_iff,not_lt]
    constructor <;> intro h <;> linarith only [h]
  have hmeas : MeasurableSet {t | θ<g t} := (isOpen_lt continuous_const hg).measurableSet
  have huniv : μ.real Set.univ=b-a := by
    rw [measureReal_restrict_apply MeasurableSet.univ,Set.univ_inter,Real.volume_real_Icc_of_le hab]
  have htot := measureReal_add_measureReal_compl (μ:=μ) hmeas
  have hI : ∫ t, (G-g t) ∂μ=G*(b-a)-∫ t in a..b, g t := by
    rw [integral_sub (integrable_const G) hint,integral_const,huniv,smul_eq_mul,
      intervalIntegral.integral_of_le hab,←integral_Icc_eq_integral_Ioc]
    ring
  rw [hset,hI] at hmk
  rw [←measureReal_restrict_apply hmeas]
  have he : μ.real {t | θ<g t}=(b-a)-μ.real {t | θ<g t}ᶜ := by linarith only [htot,huniv]
  change _ ≤ (G-θ)*μ.real {t | θ<g t}
  rw [he]
  linarith only [hmk]

#print axioms integral_cosineSum_le
#print axioms highMass_ge
#print axioms measure_gt_ge
end
end GaloisForLFunctions.HTGeometry.UntouchedSites.LocalReturns
