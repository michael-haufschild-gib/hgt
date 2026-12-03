import GaloisForLFunctions.ArithmeticPositiveDuality.PrimeGas.TemperatureMixtures.CoupledFilters.Positive.CatalanLaw
import GaloisForLFunctions.ArithmeticPositiveDuality.PrimeGas.TemperatureMixtures.CoupledFilters.Crossing
import GaloisForLFunctions.HTGeometry.ProbabilityMeasureSimplex

/-! # A strictly transmitting exchange-symmetric pair with displaced product law -/

noncomputable section
namespace GaloisForLFunctions.ArithmeticPositiveDuality.PrimeGas.TemperatureMixtures.CoupledFilters.Positive
open MeasureTheory Set GaloisForLFunctions.HTGeometry TransmissionTails
open scoped ENNReal

private def base := indexLaw.prod indexLaw
private instance : IsProbabilityMeasure base := inferInstanceAs (IsProbabilityMeasure (indexLaw.prod indexLaw))

private def full : Level := ⟨1,zero_le_one,le_rfl⟩
private def path (a : Level) (w : ℕ × ℕ) : Level :=
  ⟨a.val^(w.1+w.2+1),pow_nonneg a.property.1 _,pow_le_one₀ a.property.1 a.property.2⟩

private def forward (a : Level) (w : ℕ × ℕ) := (path a w,full)
private def reverse (a : Level) := Prod.swap ∘ forward a

private def sampleLaw (f : ℕ × ℕ → Level × Level) : Joint :=
  ProbabilityMeasure.map (⟨base,inferInstance⟩ : ProbabilityMeasure (ℕ × ℕ))
    (Measurable.of_discrete (f:=f)).aemeasurable

/-- The two filters share the attenuation of one branching draw, with equal probability
for putting the loss in either arm. -/
def pair (a : Level) : Joint :=
  probabilityMixture (2:ℝ≥0∞)⁻¹ (by norm_num) (sampleLaw (forward a)) (sampleLaw (reverse a))

private theorem law (a : Level) : (pair a : Measure (Level × Level)) =
    (2:ℝ≥0∞)⁻¹ • base.map (forward a) + (2:ℝ≥0∞)⁻¹ • base.map (reverse a) := by
  rw [pair,probabilityMixture_toMeasure,ENNReal.one_sub_inv_two]
  rfl

theorem exchange (a : Level) : (pair a : Measure (Level × Level)).map Prod.swap = (pair a : Measure _) := by
  rw [law,Measure.map_add _ _ measurable_swap,Measure.map_smul,Measure.map_smul,
    Measure.map_map measurable_swap Measurable.of_discrete,Measure.map_map measurable_swap Measurable.of_discrete]
  have inv : Prod.swap ∘ reverse a = forward a := rfl
  rw [inv,add_comm]
  rfl

theorem transmitting (a : Level) (ha : 0<a.val) :
    ∀ᵐ w ∂(pair a : Measure (Level × Level)), 0<w.1.val ∧ 0<w.2.val := by
  have f (w : ℕ × ℕ) : 0<(forward a w).1.val ∧ 0<(forward a w).2.val :=
    ⟨pow_pos ha _,zero_lt_one⟩
  have r (w : ℕ × ℕ) : 0<(reverse a w).1.val ∧ 0<(reverse a w).2.val := (f w).symm
  have hm : MeasurableSet {w : Level × Level | 0<w.1.val ∧ 0<w.2.val} :=
    (measurableSet_lt measurable_const (measurable_subtype_coe.comp measurable_fst)).inter
      (measurableSet_lt measurable_const (measurable_subtype_coe.comp measurable_snd))
  rw [law,ae_add_measure_iff]
  constructor
  · rw [Measure.ae_smul_measure_iff (by norm_num : (2:ℝ≥0∞)⁻¹≠0)]
    exact (ae_map_iff Measurable.of_discrete.aemeasurable hm).mpr (.of_forall f)
  · rw [Measure.ae_smul_measure_iff (by norm_num : (2:ℝ≥0∞)⁻¹≠0)]
    exact (ae_map_iff Measurable.of_discrete.aemeasurable hm).mpr (.of_forall r)

private theorem average (a : Level) (f : Level × Level → ℝ) (hf : Continuous f) :
    (∫ w, f w ∂(pair a : Measure _)) =
      ((∫ w, f (forward a w) ∂base)+(∫ w, f (reverse a w) ∂base))/2 := by
  have integrable (g : ℕ × ℕ → Level × Level) : Integrable f (base.map g) :=
    hf.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  rw [law,integral_add_measure ((integrable _).smul_measure (by norm_num : (2:ℝ≥0∞)⁻¹ ≠ ⊤))
    ((integrable _).smul_measure (by norm_num : (2:ℝ≥0∞)⁻¹ ≠ ⊤)),integral_smul_measure,integral_smul_measure,
    integral_map Measurable.of_discrete.aemeasurable hf.aestronglyMeasurable,
    integral_map Measurable.of_discrete.aemeasurable hf.aestronglyMeasurable]
  simp only [ENNReal.toReal_inv,ENNReal.toReal_ofNat,smul_eq_mul]
  ring

private def x (a : Level) (k : ℕ) := a.val^k

private theorem xmem (a : Level) (k : ℕ) : x a k ∈ Icc (0:ℝ) 1 :=
  ⟨pow_nonneg a.property.1 _,pow_le_one₀ a.property.1 a.property.2⟩

private theorem path_moment (a : Level) (k : ℕ) :
    (∫ w, (path a w).val^k ∂base) = x a k*(generating (x a k))^2 := by
  have point (w : ℕ × ℕ) : (path a w).val^k = x a k * ((x a k)^w.1*(x a k)^w.2) := by
    change (a.val^(w.1+w.2+1))^k = a.val^k*((a.val^k)^w.1*(a.val^k)^w.2)
    rw [← pow_mul,Nat.mul_comm,pow_mul,pow_succ,pow_add,mul_comm]
  simp_rw [point]
  rw [integral_const_mul,base,integral_prod_mul (fun n : ℕ => (x a k)^n) (fun n : ℕ => (x a k)^n),
    generating_integral (xmem a k),sq]

/-- Both marginal moments equal G(x), and the joint product moment equals xG(x)².
All statements include the zeroth moment. -/
theorem readings (a : Level) (k : ℕ) :
    moment (first (pair a)) (k:ℝ)=generating (x a k) ∧
    moment (second (pair a)) (k:ℝ)=generating (x a k) ∧
    moment (combined (pair a)) (k:ℝ)=x a k*(generating (x a k))^2 := by
  have fixed := generating_eq (xmem a k)
  have l := average a (fun w : Level × Level => w.1.val^k) (by fun_prop)
  have r := average a (fun w : Level × Level => w.2.val^k) (by fun_prop)
  have c := average a (fun w : Level × Level => w.1.val^k*w.2.val^k) (by fun_prop)
  simp only [forward,reverse,Function.comp_apply,Prod.swap,full,one_pow,mul_one,one_mul,
    integral_const,probReal_univ,one_smul,path_moment] at l r c
  rw [first_nat,second_nat,combined_nat,l,r,c]
  constructor
  · linarith only [fixed]
  constructor
  · linarith only [fixed]
  · ring

theorem equal_marginals (a : Level) : first (pair a)=second (pair a) := by
  apply GaloisForLFunctions.HTGeometry.probabilityMeasure_ext_of_integral_pow_eq
  intro k
  simpa only [nat_moment] using (readings a k).1.trans (readings a k).2.1.symm

theorem positive_weight (a : Level) (ha : 0<a.val) : 0<weight (combined (pair a)) 2 := by
  have fixed := generating_eq (xmem a 1)
  have gx : 0<generating (x a 1) := by
    have h := mul_nonneg (xmem a 1).1 (sq_nonneg (generating (x a 1)))
    linarith only [fixed,h]
  have eqn := (readings a 1).2.2
  simp only [Nat.cast_one] at eqn
  rw [weight,exponent_two,eqn]
  exact mul_pos (by simpa only [x,pow_one] using ha) (pow_pos gx _)

theorem matches (s : ℂ) (a : Level) (ha : a.val=dilation s) : factorizes (pair a) s := by
  apply (factorizes_iff_nat _ _).mpr
  intro k
  obtain ⟨l,r,c⟩ := readings a k
  rw [c,separate_combined,compose_moment _ _ (Nat.cast_nonneg k),l,r,← ha,sq]
  rfl

#print axioms transmitting
#print axioms matches
end GaloisForLFunctions.ArithmeticPositiveDuality.PrimeGas.TemperatureMixtures.CoupledFilters.Positive
