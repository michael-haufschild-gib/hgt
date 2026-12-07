import GaloisForLFunctions.HTGeometry.Quantum.GaussianPath.PrescribedTimes.ForecastWindows.HiddenAngle.AngularForecasts.PairBounds
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic

/-! # Adaptive forecasts of the physical first wait from the two frozen coupling arrays -/

open Real Set MeasureTheory
open scoped ENNReal
namespace GaloisForLFunctions.HTGeometry.PrescribedTimes.HiddenAngle.AngularForecasts
open OrthogonalForecasts
noncomputable section

/-- Count at most one isolated success per sample. Every other success
belongs to at least one of the pair intersections. -/
theorem finite_success_bound {X : Type*} [MeasurableSpace X] (μ : Measure X) [IsProbabilityMeasure μ]
    {q : ℕ} (A : Fin q → Set X) (hm : ∀ i, MeasurableSet (A i)) {b : ℝ} (hb : 0≤b)
    (hp : ∀ i j, i<j → μ.real (A i ∩ A j)≤b) :
    (∑ i, μ.real (A i))≤1+(q:ℝ)^2*b := by
  classical
  let C (i j : Fin q) := if i=j then (∅ : Set X) else A i ∩ A j
  let B (i : Fin q) := A i \ ⋃ j, C i j
  have hC (i j : Fin q) : MeasurableSet (C i j) := by
    by_cases h : i=j
    · simpa only [C,if_pos h] using (MeasurableSet.empty : MeasurableSet (∅ : Set X))
    · simpa only [C,if_neg h] using (hm i).inter (hm j)
  have hB (i : Fin q) : MeasurableSet (B i) := (hm i).diff (MeasurableSet.iUnion (hC i))
  have hd : Pairwise (fun i j => Disjoint (B i) (B j)) := by
    intro i j hij
    apply Set.disjoint_left.mpr
    intro x hi hj
    exact hi.2 (mem_iUnion.mpr ⟨j,by simpa only [C,if_neg hij] using
      (show x∈A i ∩ A j from ⟨hi.1,hj.1⟩)⟩)
  have hc (i j : Fin q) : μ.real (C i j)≤b := by
    rcases lt_trichotomy i j with h|h|h
    · simpa only [C,if_neg h.ne] using hp i j h
    · simp only [C,if_pos h,measureReal_empty,hb]
    · simpa only [C,if_neg h.ne',inter_comm (A i)] using hp j i h
  have hrow (i : Fin q) : μ.real (A i)≤μ.real (B i)+(q:ℝ)*b := by
    have hsub : A i ⊆ B i ∪ ⋃ j, C i j := fun x h => by
      by_cases hx : x∈⋃ j, C i j
      · exact Or.inr hx
      · exact Or.inl ⟨h,hx⟩
    have hh := Finset.sum_le_sum (s:=Finset.univ) fun j _ => hc i j
    have hsum : μ.real (⋃ j, C i j)≤(q:ℝ)*b := (measureReal_iUnion_fintype_le (C i)).trans
      (by simpa only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul] using hh)
    exact ((measureReal_mono hsub).trans (measureReal_union_le _ _)).trans (add_le_add le_rfl hsum)
  have htotal := Finset.sum_le_sum (s:=Finset.univ) fun i _ => hrow i
  rw [Finset.sum_add_distrib,←measureReal_iUnion_fintype hd hB] at htotal
  simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul] at htotal
  have hu : μ.real (⋃ i, B i)≤1 := measureReal_le_one
  linarith only [htotal,hu]

private theorem measurable_offset {X : Type*} [MeasurableSpace X] (f : ℝ × X → ℝ)
    (hf : Measurable f) (v : ℝ) : Measurable (fun z : ℝ × X => f (z.1+v,z.2)) :=
  hf.comp ((measurable_fst.add_const v).prodMk measurable_snd)

/-- A forecast may use both infinite arrays and the base angle. If only
the grid index is hidden, one isolated success is free; two hits in the
same window incur the separated-angle collision price. -/
theorem gaussian_grid_forecast_price (n j s q : ℕ) (t : Fin q→ℝ) {d r : ℝ} (hd : 0<d)
    (hgap : ∀ i l, i<l → d≤t l-t i ∧ t l-t i≤π/2) (hr : 1≤r)
    (ν : Measure ℝ) [IsProbabilityMeasure ν] (c : ℝ × Arrays → ℝ) (hc : Measurable c) :
    let m := Fintype.card (ChainLabel (n+2))
    let μ := ν.prod disorderPairs
    let A (i : Fin q) := {z : ℝ × Arrays | wait n j s (z.1+t i) z.2∈Ioc (c z) (r*c z)}
    (∑ i, μ.real (A i))≤1+(q:ℝ)^2*((π/d)^m*(1024*sqrt m*(r^2-1))) := by
  intro m μ A
  let F (i : Fin q) (z : ℝ × Arrays) := wait n j s (z.1+t i) z.2
  have hF (i : Fin q) : Measurable (F i) :=
    measurable_offset (fun z : ℝ × Arrays => wait n j s z.1 z.2) (measurable_wait n j s) (t i)
  have hA (i : Fin q) : MeasurableSet (A i) :=
    (measurableSet_lt hc (hF i)).inter (measurableSet_le (hF i) (hc.const_mul r))
  have hr₂ : 0≤r^2-1 := by nlinarith only [mul_self_le_mul_self (by norm_num : (0:ℝ)≤1) hr]
  let b := (π/d)^m*(1024*sqrt m*(r^2-1))
  have hb : 0≤b := mul_nonneg (pow_nonneg (div_nonneg pi_pos.le hd.le) _) (mul_nonneg (by positivity) hr₂)
  letI : IsProbabilityMeasure pathPauliDisorderLaw := by unfold pathPauliDisorderLaw; infer_instance
  apply finite_success_bound μ A hA hb
  intro i l hil
  obtain ⟨hl,hu⟩ := hgap i l hil
  let E := {z : ℝ × Arrays | closeReadings r (F i z) (F l z)}
  have hme : MeasurableSet E := measurable_close (hF i) (hF l) r
  have hsub : A i ∩ A l ⊆ E := fun _ h => close_of_shared_window hr h.1 h.2
  apply (measureReal_mono (μ:=μ) hsub).trans
  apply product_price (μ:=ν) (ν:=disorderPairs) (E:=E) hme hb
  intro u
  have he : (u+t l)-(u+t i)=t l-t i := by ring
  exact separated_wait_price n j s (u:=u+t i) (v:=u+t l) hd (by rwa [he]) (by rwa [he]) hr

/-- A uniform choice among q equally spaced angles in a quarter circle.
The same bound holds for any independent random offset of the grid. -/
theorem gaussian_regular_grid_forecast (n j s q : ℕ) (hq : 0<q) {r : ℝ} (hr : 1≤r)
    (ν : Measure ℝ) [IsProbabilityMeasure ν] (c : ℝ × Arrays → ℝ) (hc : Measurable c) :
    let m := Fintype.card (ChainLabel (n+2))
    let μ := ν.prod disorderPairs
    let t (i : Fin q) := (i.val:ℝ)*(π/(2*q))
    (∑ i, μ.real {z : ℝ × Arrays | wait n j s (z.1+t i) z.2∈Ioc (c z) (r*c z)})/(q:ℝ) ≤
      1/(q:ℝ)+(q:ℝ)*(2*q)^m*(1024*sqrt m*(r^2-1)) := by
  intro m μ t
  let d := π/(2*q)
  have hp : 0<(q:ℝ) := Nat.cast_pos.mpr hq
  have hd : 0<d := div_pos pi_pos (by positivity)
  have hqd : (q:ℝ)*d=π/2 := by dsimp only [d]; field_simp
  have hgap (i l : Fin q) (hil : i<l) : d≤t l-t i ∧ t l-t i≤π/2 := by
    change d≤(l.val:ℝ)*d-(i.val:ℝ)*d ∧ (l.val:ℝ)*d-(i.val:ℝ)*d≤π/2
    have hstep : (i.val:ℝ)+1≤l.val := by exact_mod_cast (show i.val+1≤l.val from hil)
    have hl : (l.val:ℝ)≤q := Nat.cast_le.mpr l.isLt.le
    have h₁ := mul_le_mul_of_nonneg_right hstep hd.le
    have h₂ := mul_le_mul_of_nonneg_right hl hd.le
    have h₃ : 0≤(i.val:ℝ)*d := mul_nonneg (Nat.cast_nonneg _) hd.le
    constructor <;> linarith only [h₁,h₂,h₃,hqd]
  have h := gaussian_grid_forecast_price n j s q t hd hgap hr ν c hc
  have he : π/d=2*q := by apply (div_eq_iff hd.ne').mpr; linarith only [hqd]
  rw [he] at h
  apply (div_le_iff₀ hp).mpr
  refine h.trans (le_of_eq ?_)
  rw [add_mul,div_mul_cancel₀ _ hp.ne']
  ring

/-- Uniform angle on a full turn in radians. -/
def angleLaw : Measure ℝ := (ENNReal.ofReal (2*π))⁻¹ • volume.restrict (Ioc 0 (2*π))

instance : IsProbabilityMeasure angleLaw := by
  have hp : 0<2*π := by positivity
  constructor
  simp only [angleLaw,Measure.smul_apply,Measure.restrict_apply_univ,Real.volume_Ioc,sub_zero,smul_eq_mul]
  exact ENNReal.inv_mul_cancel (ENNReal.ofReal_pos.mpr hp).ne' ENNReal.ofReal_ne_top

private theorem uniform_shift (f : ℝ→ℝ) (hf : Function.Periodic f (2*π)) (t : ℝ) :
    (∫ u, f (u+t) ∂angleLaw)=∫ u, f u ∂angleLaw := by
  have hp : 0≤2*π := by positivity
  simp only [angleLaw,integral_smul_measure]
  congr 1
  rw [←intervalIntegral.integral_of_le hp,←intervalIntegral.integral_of_le hp,intervalIntegral.integral_comp_add_right]
  simpa only [zero_add,add_comm (2*π) t] using hf.intervalIntegral_add_eq t 0

theorem angular_sections (E : Set (ℝ × Arrays)) (hE : MeasurableSet E) :
    (angleLaw.prod disorderPairs).real E = ∫ u, disorderPairs.real (Prod.mk u ⁻¹' E) ∂angleLaw := by
  letI : IsProbabilityMeasure pathPauliDisorderLaw := by unfold pathPauliDisorderLaw; infer_instance
  rw [measureReal_def,Measure.prod_apply hE]
  exact (integral_toReal (measurable_measure_prodMk_left hE).aemeasurable
    (ae_of_all _ fun _ => measure_lt_top _ _)).symm

/-- For a single uniform hidden angle and an adaptive forecast from the
two entire frozen arrays, the grid bound holds for every grid size. -/
theorem gaussian_uniform_angle_forecast (n j s q : ℕ) (hq : 0<q) {r : ℝ} (hr : 1≤r)
    (c : Arrays→ℝ) (hc : Measurable c) :
    let m := Fintype.card (ChainLabel (n+2))
    (angleLaw.prod disorderPairs).real {z : ℝ × Arrays | wait n j s z.1 z.2∈Ioc (c z.2) (r*c z.2)} ≤
      1/(q:ℝ)+(q:ℝ)*(2*q)^m*(1024*sqrt m*(r^2-1)) := by
  intro m
  let μ := angleLaw.prod disorderPairs
  let E (t : ℝ) := {z : ℝ × Arrays | wait n j s (z.1+t) z.2∈Ioc (c z.2) (r*c z.2)}
  have hm (t : ℝ) : MeasurableSet (E t) := by
    have hf := measurable_offset (fun z : ℝ × Arrays => wait n j s z.1 z.2) (measurable_wait n j s) t
    have hg : Measurable (fun z : ℝ × Arrays => c z.2) := hc.comp measurable_snd
    exact (measurableSet_lt hg hf).inter (measurableSet_le hf (hg.const_mul r))
  let f (u : ℝ) := disorderPairs.real {p | wait n j s u p∈Ioc (c p) (r*c p)}
  have hf : Function.Periodic f (2*π) := by
    intro u
    have he (p : Arrays) : mixedDisorder (u+2*π) p=mixedDisorder u p := by
      funext i
      simp only [mixedDisorder,cos_add_two_pi,sin_add_two_pi]
    simp only [f,wait,he]
  have hsame (t : ℝ) : μ.real (E t)=∫ u, f u ∂angleLaw :=
    (angular_sections (E t) (hm t)).trans (uniform_shift f hf t)
  let phase (i : Fin q) := (i.val:ℝ)*(π/(2*q))
  have h := gaussian_regular_grid_forecast n j s q hq hr angleLaw (c ∘ Prod.snd) (hc.comp measurable_snd)
  change (∑ i, μ.real (E (phase i)))/(q:ℝ)≤_ at h
  simp_rw [hsame] at h
  have hp : (q:ℝ)≠0 := (Nat.cast_pos.mpr hq).ne'
  simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,mul_div_cancel_left₀ _ hp] at h
  have hh := (hsame 0).trans_le h
  simpa only [E,add_zero] using hh

/-- After both arrays are revealed, a unit-width forecast beyond T has
success probability at most 2/q as soon as the explicit price fits in T.
The estimate includes forecasts selected from the two complete arrays. -/
theorem gaussian_late_unit_forecast (n j s q : ℕ) (hq : 0<q) {T : ℝ} (hT : 1≤T)
    (hprice : 3072*sqrt (Fintype.card (ChainLabel (n+2)))*(q:ℝ)^2*(2*q)^Fintype.card (ChainLabel (n+2))≤T)
    (c : Arrays→ℝ) (hc : Measurable c) :
    (angleLaw.prod disorderPairs).real {z : ℝ × Arrays |
      T≤c z.2 ∧ wait n j s z.1 z.2∈Ioc (c z.2) (c z.2+1)}≤2/(q:ℝ) := by
  let m := Fintype.card (ChainLabel (n+2))
  let r := 1+1/T
  have ht := zero_lt_one.trans_le hT
  have hq' : 0<(q:ℝ) := Nat.cast_pos.mpr hq
  have hw : 0<1/T := one_div_pos.mpr ht
  have hw' : 1/T≤1 := (div_le_one ht).mpr hT
  have hr : 1≤r := le_add_of_nonneg_right hw.le
  haveI : IsProbabilityMeasure pathPauliDisorderLaw := by unfold pathPauliDisorderLaw; infer_instance
  let μ := angleLaw.prod disorderPairs
  let B := {z : ℝ × Arrays | T≤c z.2 ∧ wait n j s z.1 z.2∈Ioc (c z.2) (c z.2+1)}
  let A := {z : ℝ × Arrays | wait n j s z.1 z.2∈Ioc (c z.2) (r*c z.2)}
  have hsub : B⊆A := by
    rintro z ⟨hv,hl,hu⟩
    have h := (one_le_div ht).mpr hv
    refine ⟨hl,hu.trans ?_⟩
    change c z.2+1≤(1+1/T)*c z.2
    rw [add_mul,one_mul,one_div,mul_comm T⁻¹,←div_eq_mul_inv]
    exact add_le_add le_rfl h
  have hband : r^2-1≤3/T := by
    have h := mul_le_mul_of_nonneg_right hw' hw.le
    rw [show 3/T=3*(1/T) by ring]
    dsimp only [r]
    linarith only [h]
  let C := (q:ℝ)*(2*q)^m*(1024*sqrt m)
  have hC : 0≤C := by dsimp [C]; positivity
  have hcost : C*(r^2-1)≤1/(q:ℝ) := by
    apply (mul_le_mul_of_nonneg_left hband hC).trans
    rw [←mul_div_assoc]
    apply (div_le_div_iff₀ ht hq').mpr
    dsimp only [C,m]
    linarith only [hprice]
  have hh := gaussian_uniform_angle_forecast n j s q hq hr c hc
  change μ.real A≤1/(q:ℝ)+(q:ℝ)*(2*q)^m*(1024*sqrt m*(r^2-1)) at hh
  change μ.real B≤_
  calc
    _ ≤ μ.real A := measureReal_mono hsub
    _ ≤ 1/(q:ℝ)+C*(r^2-1) := by simpa only [C,mul_assoc] using hh
    _ ≤ 1/(q:ℝ)+1/(q:ℝ) := add_le_add le_rfl hcost
    _ = 2/(q:ℝ) := by ring

private theorem prefix_card_le (k : ℕ) : Fintype.card (ChainLabel (k+3))≤12*(k+3) := by
  have h := Fintype.card_congr (pathCoeffEquiv (k+1))
  simp only [PathLabel,Fintype.card_sum,Fintype.card_prod,Fintype.card_fin] at h
  calc
    _ = (k+3)*3+(k+2)*(3*3) := h
    _ ≤ _ := by omega

/-- The number of distinguishable angle bins can be exponential in the
near-Hilbert gate budget. The Gaussian Jacobian still fits below 2^D. -/
private theorem physical_grid_cost (k : ℕ) :
    let K := k+3
    let P := nearHilbertContinuousCircuitBudget K
    let m := Fintype.card (ChainLabel K)
    let q := (2:ℕ)^P
    0<P → 3072*sqrt m*(q:ℝ)^2*(2*q)^m≤(2:ℝ)^(2^K : ℕ) := by
  intro K P m q hP
  have hm : m≤12*K := prefix_card_le k
  have hOne : 1≤P := hP
  have hs : sqrt (m:ℝ)≤(2:ℝ)^m := by
    have hpow : (m:ℝ)≤(2:ℝ)^m := by exact_mod_cast Nat.lt_two_pow_self.le
    have hp : 1≤(2:ℝ)^m := one_le_pow₀ (by norm_num)
    apply sqrt_le_iff.mpr ⟨by positivity,?_⟩
    exact hpow.trans (by nlinarith only [mul_le_mul_of_nonneg_left hp (by positivity : 0≤(2:ℝ)^m)])
  have hQ : (q:ℝ)=(2:ℝ)^P := by simp only [q,Nat.cast_pow,Nat.cast_ofNat]
  have h2q : 2*(q:ℝ)=(2:ℝ)^(P+1) := by rw [hQ,pow_succ,mul_comm]
  have hbase : 12+2*m≤(12+2*m)*P := by simpa only [mul_one] using Nat.mul_le_mul_left (12+2*m) hOne
  have hcoeff : 3*m+14≤64*(K+1) := by omega
  have hexp : 12+m+P*2+(P+1)*m≤2^K := calc
    _ ≤ (3*m+14)*P := by nlinarith only [hbase]
    _ ≤ (64*(K+1))*P := Nat.mul_le_mul_right P hcoeff
    _ ≤ 2^K := Nat.mul_div_le _ _
  calc
    _ ≤ (2:ℝ)^12*(2:ℝ)^m*(q:ℝ)^2*(2*q)^m := by
      apply mul_le_mul_of_nonneg_right _ (by positivity)
      apply mul_le_mul_of_nonneg_right _ (by positivity)
      exact mul_le_mul (by norm_num) hs (sqrt_nonneg _) (by positivity)
    _ = (2:ℝ)^(12+m+P*2+(P+1)*m) := by rw [h2q,hQ,←pow_mul,←pow_mul,←pow_add,←pow_add,←pow_add]
    _ ≤ _ := pow_le_pow_right₀ (by norm_num) hexp

/-- After both infinite arrays are observed, a unit window whose left
endpoint is at least 2^(2^K) captures the actual first wait with probability
at most 2/2^P. This holds for every return budget, including polynomial
budgets. The first crossing is always recomputed on the mixed prefix. -/
theorem gaussian_distinguished_late_forecast (k s : ℕ) (c : Arrays→ℝ) (hc : Measurable c) :
    let K := k+3
    let P := nearHilbertContinuousCircuitBudget K
    let T := (2:ℝ)^(2^K : ℕ)
    (angleLaw.prod disorderPairs).real {z : ℝ × Arrays |
      T≤c z.2 ∧ wait (k+1) P s z.1 z.2∈Ioc (c z.2) (c z.2+1)} ≤ 2/(2:ℝ)^P := by
  intro K P T
  letI : IsProbabilityMeasure pathPauliDisorderLaw := by unfold pathPauliDisorderLaw; infer_instance
  by_cases hp : 0<P
  · have h := gaussian_late_unit_forecast (k+1) P s (2^P) (by positivity)
      (T:=T) (one_le_pow₀ (by norm_num)) (physical_grid_cost k hp) c hc
    simpa only [Nat.cast_pow,Nat.cast_ofNat] using h
  · rw [Nat.eq_zero_of_not_pos hp,pow_zero,div_one]
    exact measureReal_le_one.trans (by norm_num)

#print axioms finite_success_bound
#print axioms gaussian_grid_forecast_price
#print axioms gaussian_regular_grid_forecast
#print axioms gaussian_uniform_angle_forecast
#print axioms gaussian_late_unit_forecast
#print axioms gaussian_distinguished_late_forecast
end
end GaloisForLFunctions.HTGeometry.PrescribedTimes.HiddenAngle.AngularForecasts
