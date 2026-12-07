import GaloisForLFunctions.HTGeometry.Quantum.GaussianPath.PrescribedTimes.ForecastWindows.HiddenAngle.AngularForecasts.Forecast
import GaloisForLFunctions.HTGeometry.Quantum.GaussianPath.ReturnExcursions.Iterated.SubcriticalWait

/-! # Forecasts of the original first wait from quadratic data on both infinite chains -/

open MeasureTheory ProbabilityTheory Set Filter Real Matrix
open scoped ENNReal
namespace GaloisForLFunctions.HTGeometry.PrescribedTimes.HiddenAngle.GramForecasts
open OrthogonalForecasts AngularForecasts
noncomputable section

abbrev Coupling := ℕ × PathPauliDirections

/-- All pairwise inner products of the two-dimensional coupling vectors. -/
def gram (p : Arrays) (i j : Coupling) : ℝ := p.1 i*p.1 j+p.2 i*p.2 j

theorem measurable_gram : Measurable gram := by unfold gram; fun_prop

def rotate (u : ℝ) (p : Arrays) : Arrays := (mixedDisorder u p,mixedDisorder (u-π/2) p)

theorem gram_rotate (u : ℝ) (p : Arrays) : gram (rotate u p)=gram p := by
  funext i j
  simp only [gram,rotate,mixedDisorder,cos_sub_pi_div_two,sin_sub_pi_div_two]
  linear_combination (p.1 i*p.1 j+p.2 i*p.2 j)*(cos_sq_add_sin_sq u)

private abbrev γ := gaussianReal 0 1
private abbrev PairLaw := Measure.infinitePi (fun _ : Coupling => γ.prod γ)
private abbrev pack := (MeasurableEquiv.arrowProdEquivProdArrow ℝ ℝ Coupling).symm

private theorem pack_law : MeasurePreserving pack disorderPairs PairLaw := by
  refine ⟨pack.measurable,((Measure.isProjectiveLimit_infinitePi (fun _ : Coupling => γ.prod γ)).unique ?_).symm⟩
  intro I
  letI : IsProbabilityMeasure pathPauliDisorderLaw := by unfold pathPauliDisorderLaw; infer_instance
  have hres : MeasurePreserving I.restrict pathPauliDisorderLaw (Measure.pi fun _ : I => γ) :=
    ⟨Finset.measurable_restrict _,Measure.infinitePi_map_restrict _⟩
  have hsplit := measurePreserving_arrowProdEquivProdArrow ℝ ℝ I (fun _ => γ) (fun _ => γ)
  rw [Measure.map_map (Finset.measurable_restrict I) pack.measurable]
  exact (hsplit.symm.comp (hres.prod hres)).map_eq

private def spin (u : ℝ) (z : ℝ×ℝ) :=
  (cos u*z.1+sin u*z.2,sin u*z.1-cos u*z.2)

private theorem spin_law (u : ℝ) : MeasurePreserving (spin u) (γ.prod γ) (γ.prod γ) := by
  let M : Matrix (Fin 2) (Fin 2) ℝ := !![cos u,sin u;sin u,-cos u]
  have hM : Mᵀ*M=1 := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [M,Matrix.mul_apply,Fin.sum_univ_two] <;> nlinarith only [cos_sq_add_sin_sq u]
  have h := AccuracyScales.TenthPlateau.measurePreserving_pi_gaussian_orthogonal M hM (mul_eq_one_comm.mp hM)
  have he := measurePreserving_finTwoArrow γ
  convert he.comp (h.comp he.symm) using 1
  funext z
  apply Prod.ext
  · change _=(M *ᵥ ![z.1,z.2]) 0
    simp [spin,M,Matrix.mulVec,dotProduct,Fin.sum_univ_two]
  · change _=(M *ᵥ ![z.1,z.2]) 1
    simp [spin,M,Matrix.mulVec,dotProduct,Fin.sum_univ_two,sub_eq_add_neg]

/-- Rotation preserves the joint law of both infinite chains, including
every quantity a forecast can recover from arbitrarily distant couplings. -/
theorem rotate_law (u : ℝ) : MeasurePreserving (rotate u) disorderPairs disorderPairs := by
  let R (x : Coupling → ℝ×ℝ) (i : Coupling) := spin u (x i)
  have hR : MeasurePreserving R PairLaw PairLaw := by
    refine ⟨measurable_pi_lambda _ (fun i => (spin_law u).measurable.comp (measurable_pi_apply i)),?_⟩
    have h := Measure.infinitePi_map_pi (fun _ : Coupling => γ.prod γ) (f:=fun _ => spin u)
      (fun _ => (spin_law u).measurable)
    simpa only [(spin_law u).map_eq] using h
  convert pack_law.symm.comp (hR.comp pack_law) using 1
  funext p
  apply Prod.ext
  · rfl
  · funext i
    change cos (u-π/2)*p.1 i+sin (u-π/2)*p.2 i=sin u*p.1 i-cos u*p.2 i
    rw [cos_sub_pi_div_two,sin_sub_pi_div_two,neg_mul,sub_eq_add_neg]

/-- The evolution uses the first original infinite draw. The second draw
enters only the observed Gram matrix. Even all its entries together allow
at most 2/2^P success for a unit forecast beyond the physical deadline. -/
theorem gaussian_original_gram_forecast (k s : ℕ) (c : (Coupling → Coupling → ℝ) → ℝ) (hc : Measurable c) :
    let K := k+3
    let P := nearHilbertContinuousCircuitBudget K
    let T := (2:ℝ)^(2^K : ℕ)
    disorderPairs.real {p | T≤c (gram p) ∧
      crossingWait (k+1) P s (coefficients (k+1) p.1)∈Ioc (c (gram p)) (c (gram p)+1)}≤2/(2:ℝ)^P := by
  intro K P T
  let g := c ∘ gram
  have hg : Measurable g := hc.comp measurable_gram
  let E := {p : Arrays | T≤g p ∧
    crossingWait (k+1) P s (coefficients (k+1) p.1)∈Ioc (g p) (g p+1)}
  have hd : Measurable (fun p : Arrays => crossingWait (k+1) P s (coefficients (k+1) p.1)) :=
    (measurable_crossingWait ..).comp ((gaussian_pauli_prefix_coordinates_law (k+1)).measurable.comp measurable_fst)
  have hE : MeasurableSet E := (measurableSet_le measurable_const hg).inter
    ((measurableSet_lt hg hd).inter (measurableSet_le hd (hg.add_const 1)))
  let A := {z : ℝ × Arrays | T≤g z.2 ∧ wait (k+1) P s z.1 z.2∈Ioc (g z.2) (g z.2+1)}
  have hx : Measurable (fun z : ℝ × Arrays => g z.2) := hg.comp measurable_snd
  have hw := measurable_wait (k+1) P s
  have hA : MeasurableSet A := (measurableSet_le measurable_const hx).inter
    ((measurableSet_lt hx hw).inter (measurableSet_le hw (hx.add_const 1)))
  have hrow (u : ℝ) : disorderPairs.real (Prod.mk u ⁻¹' A)=disorderPairs.real E := by
    have he : Prod.mk u ⁻¹' A=rotate u ⁻¹' E := by
      ext p
      change (T≤c (gram p) ∧ wait (k+1) P s u p∈Ioc (c (gram p)) (c (gram p)+1)) ↔
        (T≤c (gram (rotate u p)) ∧ wait (k+1) P s u p∈Ioc (c (gram (rotate u p))) (c (gram (rotate u p))+1))
      rw [gram_rotate]
    rw [he,(rotate_law u).measureReal_preimage hE.nullMeasurableSet]
  have h := gaussian_distinguished_late_forecast k s g hg
  change (angleLaw.prod disorderPairs).real A≤2/(2:ℝ)^P at h
  rw [angular_sections A hA] at h
  simp only [hrow,integral_const,probReal_univ,one_smul] at h
  exact h

/-- Number of distinct budgets and unit windows permitted at size K. -/
def scheduleSize (K : ℕ) := 2^(nearHilbertContinuousCircuitBudget K/2)

/-- For one pair of infinite chains the first chain alone evolves. At
every sufficiently large size it misses a whole adaptively placed list of
late first-wait forecasts, even when each uses a different return budget. -/
theorem gaussian_original_gram_schedules
    (s : (k : ℕ) → Fin (scheduleSize (k+3)) → ℕ)
    (c : (k : ℕ) → Fin (scheduleSize (k+3)) → (Coupling → Coupling → ℝ) → ℝ)
    (hc : ∀ k i, Measurable (c k i)) :
    ∀ᵐ p ∂disorderPairs, ∀ᶠ k : ℕ in atTop,
      let K := k+3
      let P := nearHilbertContinuousCircuitBudget K
      let T := (2:ℝ)^(2^K : ℕ)
      ∀ i, T≤c k i (gram p) →
        crossingWait (k+1) P (s k i) (coefficients (k+1) p.1)∉
          Ioc (c k i (gram p)) (c k i (gram p)+1) := by
  let P (k : ℕ) := nearHilbertContinuousCircuitBudget (k+3)
  let A (k : ℕ) (i : Fin (scheduleSize (k+3))) := {p : Arrays |
    (2:ℝ)^(2^(k+3) : ℕ)≤c k i (gram p) ∧
      crossingWait (k+1) (P k) (s k i) (coefficients (k+1) p.1)∈Ioc (c k i (gram p)) (c k i (gram p)+1)}
  let E (k : ℕ) : Set Arrays := if k+3≤P k/2 then ⋃ i, A k i else ∅
  letI : IsProbabilityMeasure pathPauliDisorderLaw := by unfold pathPauliDisorderLaw; infer_instance
  have hprob (k : ℕ) : disorderPairs.real (E k)≤(1/2:ℝ)^k := by
    by_cases hk : k+3≤P k/2
    · have hsum := Finset.sum_le_sum (s:=Finset.univ) fun i _ =>
        gaussian_original_gram_forecast k (s k i) (c k i) (hc k i)
      change (∑ i, disorderPairs.real (A k i))≤∑ _i : Fin (scheduleSize (k+3)), 2/(2:ℝ)^(P k) at hsum
      have hcard : Fintype.card (Fin (scheduleSize (k+3)))=2^(P k/2) := Fintype.card_fin _
      simp only [Finset.sum_const,Finset.card_univ,hcard,nsmul_eq_mul,Nat.cast_pow,Nat.cast_ofNat] at hsum
      have h := (measureReal_iUnion_fintype_le (μ:=disorderPairs) (A k)).trans hsum
      have hpow : (2:ℝ)^(P k/2+(k+1))≤(2:ℝ)^(P k) := pow_le_pow_right₀ (by norm_num) (by omega)
      rw [pow_add,pow_succ] at hpow
      rw [show E k=⋃ i, A k i by simp only [E,if_pos hk]]
      apply h.trans
      rw [div_pow,one_pow,←mul_div_assoc]
      apply (div_le_div_iff₀ (by positivity) (by positivity)).mpr
      linarith only [hpow]
    · simp only [E,if_neg hk,measureReal_empty]
      positivity
  have hmass (k : ℕ) : disorderPairs (E k)≤(2:ℝ≥0∞)⁻¹^k := by
    rw [←ENNReal.ofReal_toReal (measure_ne_top disorderPairs (E k))]
    apply (ENNReal.ofReal_le_ofReal (hprob k)).trans_eq
    rw [ENNReal.ofReal_pow (by norm_num : (0:ℝ)≤1/2),one_div,ENNReal.ofReal_inv_of_pos (by norm_num : (0:ℝ)<2)]
    norm_num
  have hgood : ∀ᵐ p ∂disorderPairs, ∀ᶠ k : ℕ in atTop, p∉E k := by
    apply ae_eventually_notMem
    exact ne_top_of_le_ne_top (by rw [ENNReal.tsum_geometric_two]; norm_num) (ENNReal.tsum_le_tsum hmass)
  have hK : ∀ᶠ k : ℕ in atTop, k+3≤P k/2 := by
    simpa only [pow_one] using (tendsto_add_atTop_nat 3).eventually
      (ReturnExcursions.Iterated.eventually_half_budget (SharpOccupation.polynomial_subcritical 1))
  filter_upwards [hgood] with p hp
  filter_upwards [hp,hK] with k hk hsize
  intro K P' T i ht hit
  apply hk
  rw [show E k=⋃ i, A k i by simp only [E,if_pos hsize]]
  exact mem_iUnion.mpr ⟨i,ht,hit⟩

#print axioms gram_rotate
#print axioms rotate_law
#print axioms gaussian_original_gram_forecast
#print axioms gaussian_original_gram_schedules
end
end GaloisForLFunctions.HTGeometry.PrescribedTimes.HiddenAngle.GramForecasts
