import GaloisForLFunctions.HTGeometry.Quantum.GaussianPath.PrescribedTimes.ForecastWindows.HiddenAngle.OrthogonalForecasts.PhysicalPair
import GaloisForLFunctions.HTGeometry.Quantum.GaussianPath.PrescribedTimes.GaussianDilation
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

/-! # First-return coincidences at separated Gaussian disorder angles -/

open Real Set MeasureTheory ProbabilityTheory
open scoped ENNReal
namespace GaloisForLFunctions.HTGeometry.PrescribedTimes.HiddenAngle.AngularForecasts
open OrthogonalForecasts
noncomputable section

abbrev law (m : ℕ) := Measure.pi fun _ : Fin m => gaussianReal 0 1

private theorem contraction_le {m : ℕ} {a : ℝ} (ha : 0<a) (hu : a≤1) :
    Measure.map (fun x : Fin m→ℝ => a • x) (law m)≤ENNReal.ofReal (a⁻¹^m) • law m := by
  apply Measure.le_iff.mpr
  intro S hS
  let k (x : Fin m→ℝ) := a • x
  have hk : Measurable k := measurable_id.const_smul a
  have he : (fun x : Fin m→ℝ => a⁻¹ • x) ⁻¹' (k ⁻¹' S)=S := by
    ext x
    change (a • a⁻¹ • x∈S) ↔ x∈S
    rw [smul_smul,mul_inv_cancel₀ ha.ne',one_smul]
  have hh := gaussian_dilation_comparison ((one_le_inv₀ ha).mpr hu) (k ⁻¹' S) (hS.preimage hk)
  simp only [he,Fintype.card_fin] at hh
  rw [Measure.map_apply hk hS,Measure.smul_apply,smul_eq_mul]
  simpa only [measureReal_def,ENNReal.ofReal_mul (pow_nonneg (inv_nonneg.mpr ha.le) m),
    ENNReal.ofReal_toReal (measure_ne_top _ _)] using ENNReal.ofReal_le_ofReal hh

/-- Contracting two independent blocks by a and b costs at most their
inverse Jacobian. The comparison holds for every measurable event. -/
theorem contraction_pair_price {m : ℕ} {a b : ℝ} (ha : 0<a) (ha' : a≤1) (hb : 0<b) (hb' : b≤1)
    (E : Set ((Fin m→ℝ) × (Fin m→ℝ))) (hE : MeasurableSet E) :
    ((law m).prod (law m)).real ((fun p => (a • p.1,b • p.2)) ⁻¹' E)≤
      (a⁻¹*b⁻¹)^m*((law m).prod (law m)).real E := by
  let μ := law m
  let f (x : Fin m→ℝ) := a • x
  let g (x : Fin m→ℝ) := b • x
  have hf : Measurable f := measurable_id.const_smul a
  have hg : Measurable g := measurable_id.const_smul b
  have h := Measure.prod_mono (contraction_le (m:=m) ha ha') (contraction_le (m:=m) hb hb')
  rw [Measure.map_prod_map μ μ hf hg,Measure.prod_smul_left,Measure.prod_smul_right,smul_smul] at h
  have hh := h E
  rw [Measure.map_apply (hf.prodMap hg) hE,Measure.smul_apply,smul_eq_mul] at hh
  have hfin : ENNReal.ofReal (a⁻¹ ^ m)*ENNReal.ofReal (b⁻¹ ^ m)*(μ.prod μ) E≠∞ :=
    ENNReal.mul_ne_top (ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top) (measure_ne_top _ _)
  have he : Prod.map f g = fun p => (a • p.1,b • p.2) := by funext ⟨x,y⟩; rfl
  rw [he] at hh
  simpa only [μ,measureReal_def,ENNReal.toReal_mul,ENNReal.toReal_ofReal (pow_nonneg (inv_nonneg.mpr ha.le) m),
    ENNReal.toReal_ofReal (pow_nonneg (inv_nonneg.mpr hb.le) m),mul_pow] using ENNReal.toReal_mono hfin hh

private abbrev X (n : ℕ) := PrefixIndex n → ℝ

private def coincidence (n j s : ℕ) (r : ℝ) : Set (X n × X n) :=
  {p | closeReadings r (crossingWait n j s (p.1+p.2)) (crossingWait n j s (p.1-p.2))}

private theorem measurable_coincidence (n j s : ℕ) (r : ℝ) : MeasurableSet (coincidence n j s r) :=
  measurable_close ((measurable_crossingWait ..).comp (measurable_fst.add measurable_snd))
    ((measurable_crossingWait ..).comp (measurable_fst.sub measurable_snd)) r

private theorem close_scale (r a b t : ℝ) (ht : 0<t) :
    closeReadings r (t*a) (t*b) ↔ closeReadings r a b := by
  unfold closeReadings
  rw [mul_pos_iff_of_pos_left ht,mul_div_assoc,mul_lt_mul_iff_right₀ ht,mul_left_comm r t,mul_le_mul_iff_right₀ ht]

private theorem diagonal_pair_price (n j s : ℕ) {r : ℝ} (hr : 1≤r) :
    let m := Fintype.card (ChainLabel (n+2))
    ((law m).prod (law m)).real (coincidence n j s r) ≤ 1024*sqrt m*(r^2-1) := by
  intro m
  let γ := law m
  let base (p : Arrays) := (coefficients n p.1,coefficients n p.2)
  letI : IsProbabilityMeasure pathPauliDisorderLaw := by unfold pathPauliDisorderLaw; infer_instance
  have hbase : MeasurePreserving base disorderPairs (γ.prod γ) :=
    (gaussian_pauli_prefix_coordinates_law n).prod (gaussian_pauli_prefix_coordinates_law n)
  let θ := π/4
  let a := cos θ
  have ha : 0<a := cos_pos_of_mem_Ioo ⟨by dsimp [θ]; linarith only [pi_pos],by dsimp [θ]; linarith only [pi_pos]⟩
  have heq : sin θ=a := by rw [show θ=π/4 from rfl,sin_pi_div_four,show a=cos (π/4) from rfl,cos_pi_div_four]
  have hm (p : Arrays) :
      coefficients n (mixedDisorder θ p)=a • ((base p).1+(base p).2) ∧
      coefficients n (mixedDisorder (θ-π/2) p)=a • ((base p).1-(base p).2) := by
    rw [coefficients_mixed,coefficients_mixed]
    constructor <;> funext i
    · change cos θ*coefficients n p.1 i+sin θ*coefficients n p.2 i=a*(coefficients n p.1 i+coefficients n p.2 i)
      rw [heq,mul_add]
    · change cos (θ-π/2)*coefficients n p.1 i+sin (θ-π/2)*coefficients n p.2 i=a*(coefficients n p.1 i-coefficients n p.2 i)
      rw [cos_sub_pi_div_two,sin_sub_pi_div_two,heq,neg_mul,mul_sub,sub_eq_add_neg]
  have he : base ⁻¹' coincidence n j s r =
      {p | closeReadings r (wait n j s θ p) (wait n j s (θ-π/2) p)} := by
    ext p
    change closeReadings r (crossingWait n j s ((base p).1+(base p).2)) (crossingWait n j s ((base p).1-(base p).2)) ↔ _
    simp only [mem_setOf_eq,wait]
    rw [(hm p).1,(hm p).2,←smul_crossingWait n j s ha ((base p).1+(base p).2),
      ←smul_crossingWait n j s ha ((base p).1-(base p).2),close_scale r _ _ a ha]
  rw [←hbase.measureReal_preimage (measurable_coincidence n j s r).nullMeasurableSet,he]
  exact perpendicular_wait_price n j s j s θ hr

private theorem midpoint_coefficients (n : ℕ) (u h : ℝ) (p : Arrays) :
    let z := perpendicularPrefixes n u p
    coefficients n (mixedDisorder (u-h) p)=cos h • z.1+sin h • z.2 ∧
    coefficients n (mixedDisorder (u+h) p)=cos h • z.1-sin h • z.2 := by
  intro z
  dsimp only [z,perpendicularPrefixes]
  rw [coefficients_mixed n (u-h) p,coefficients_mixed n (u+h) p,coefficients_mixed n u p,
    coefficients_mixed n (u-π/2) p]
  constructor <;> funext i <;>
    simp only [reading,Pi.add_apply,Pi.sub_apply,Pi.smul_apply,smul_eq_mul,cos_sub_pi_div_two,sin_sub_pi_div_two] <;>
    simp only [cos_add,sin_add,cos_sub,sin_sub] <;> ring

/-- The two-angle price grows by at most the inverse Jacobian of the two
Gaussian contractions in the midpoint frame. The physical first crossing
and subsequent first return are recomputed on each Hamiltonian. -/
theorem two_angle_wait_price (n j s : ℕ) (u h : ℝ) (hh : h∈Ioo 0 (π/2)) {r : ℝ} (hr : 1≤r) :
    let m := Fintype.card (ChainLabel (n+2))
    disorderPairs.real {p | closeReadings r (wait n j s (u-h) p) (wait n j s (u+h) p)} ≤
      ((cos h)⁻¹*(sin h)⁻¹)^m*(1024*sqrt m*(r^2-1)) := by
  intro m
  let f (p : X n × X n) := (cos h • p.1,sin h • p.2)
  let E := coincidence n j s r
  have hm : MeasurableSet E := measurable_coincidence n j s r
  have hf : Measurable f := (measurable_fst.const_smul (cos h)).prodMk (measurable_snd.const_smul (sin h))
  have hcos : 0<cos h := cos_pos_of_mem_Ioo ⟨by linarith only [hh.1,pi_pos],hh.2⟩
  have hsin : 0<sin h := sin_pos_of_pos_of_lt_pi hh.1 (by linarith only [hh.2,pi_pos])
  have he : {p | closeReadings r (wait n j s (u-h) p) (wait n j s (u+h) p)}=
      perpendicularPrefixes n u ⁻¹' (f ⁻¹' E) := by
    ext p
    obtain ⟨h₁,h₂⟩ := midpoint_coefficients n u h p
    change closeReadings r (crossingWait n j s (coefficients n (mixedDisorder (u-h) p)))
      (crossingWait n j s (coefficients n (mixedDisorder (u+h) p))) ↔ _
    rw [h₁,h₂]
    rfl
  rw [he,(perpendicular_prefix_law n u).measureReal_preimage (hm.preimage hf).nullMeasurableSet]
  have hc := contraction_pair_price hcos (cos_le_one _) hsin (sin_le_one _) E hm
  exact hc.trans (mul_le_mul_of_nonneg_left (diagonal_pair_price n j s hr) (by positivity))

/-- On a quarter circle, an angular gap of d bounds the Gaussian density
loss uniformly by (π/d) to the number of physical couplings. -/
theorem separated_wait_price (n j s : ℕ) {u v d r : ℝ} (hd : 0<d) (hl : d≤v-u)
    (hu : v-u≤π/2) (hr : 1≤r) :
    let m := Fintype.card (ChainLabel (n+2))
    disorderPairs.real {p | closeReadings r (wait n j s u p) (wait n j s v p)} ≤
      (π/d)^m*(1024*sqrt m*(r^2-1)) := by
  intro m
  let h := (v-u)/2
  let t := (v+u)/2
  have hh : h∈Ioo 0 (π/2) := ⟨half_pos (hd.trans_le hl),by dsimp [h]; linarith only [hu,pi_pos]⟩
  have hc : 0<cos h := cos_pos_of_mem_Ioo ⟨by linarith only [hh.1,pi_pos],hh.2⟩
  have hs : 0<sin h := sin_pos_of_pos_of_lt_pi hh.1 (by linarith only [hh.2,pi_pos])
  have hsin : sin (v-u)=2*(cos h*sin h) := by
    rw [show v-u=2*h by dsimp only [h]; ring,sin_two_mul]; ring
  have hbound := mul_le_mul_of_nonneg_left (mul_le_sin (hd.le.trans hl) hu) pi_pos.le
  rw [←mul_assoc,show π*(2/π)=2 by rw [mul_comm,div_mul_cancel₀ _ pi_ne_zero],hsin] at hbound
  have hcost : (cos h)⁻¹*(sin h)⁻¹≤π/d := by
    rw [←mul_inv,←one_div]
    apply (div_le_div_iff₀ (mul_pos hc hs) hd).mpr
    linarith only [hl,hbound]
  have hprice := two_angle_wait_price n j s t h hh hr
  rw [show t-h=u by dsimp [t,h]; ring,show t+h=v by dsimp [t,h]; ring] at hprice
  have hr₂ : 0≤r^2-1 := by nlinarith only [mul_self_le_mul_self (by norm_num : (0:ℝ)≤1) hr]
  exact hprice.trans (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) hcost m)
    (mul_nonneg (by positivity) hr₂))

#print axioms contraction_pair_price
#print axioms two_angle_wait_price
#print axioms separated_wait_price
end
end GaloisForLFunctions.HTGeometry.PrescribedTimes.HiddenAngle.AngularForecasts
