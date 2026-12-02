import GaloisForLFunctions.HTGeometry.Quantum.GaussianPath.Dephasing.PairedFields.SpectralEdge.IndependentFields.LongitudinalRank.QuadraticTest.CubicTrace
import GaloisForLFunctions.HTGeometry.Quantum.GaussianPath.Dephasing.PairedFields.ClockAdjustment.GaussianPair

/-! # Gaussian sublevel bound for a prescribed onsite field -/

open MeasureTheory ProbabilityTheory Set Function Polynomial
open scoped ENNReal
namespace GaloisForLFunctions.HTGeometry.Dephasing.PairedFields.LongitudinalRank.QuadraticTest
open ClockAdjustment
open private standard_gaussian_le_volume from GaloisForLFunctions.HTGeometry.Quantum.GaussianPath.SpectralFilling.UnivariateSublevel
noncomputable section

private theorem cubic_sublevel (u a b c r : ℝ) (hu : u≠0) (hr : 0≤r) :
    gaussianReal 0 1 {x : ℝ | |u*x^3+a*x^2+b*x+c| < |u| *r^3}≤ENNReal.ofReal (6*r) := by
  let P : ℂ[X] := C (u:ℂ)*X^3+C (a:ℂ)*X^2+C (b:ℂ)*X+C (c:ℂ)
  have hu' : (u:ℂ)≠0 := by exact_mod_cast hu
  have hd : P.natDegree=3 := natDegree_cubic hu'
  have hl : P.leadingCoeff=(u:ℂ) := leadingCoeff_cubic hu'
  have hev (x : ℝ) : P.eval (x:ℂ)=((u*x^3+a*x^2+b*x+c:ℝ):ℂ) := by simp [P]
  have h := gaussian_polynomial_sublevel P r hr
  simp only [hev,hl,hd,Complex.norm_real,Real.norm_eq_abs,Nat.cast_ofNat] at h
  rw [←ofReal_measureReal (measure_ne_top _ _)]
  exact ENNReal.ofReal_le_ofReal (h.trans_eq (by ring))

private theorem continuous_fieldTest {n : ℕ} (q : PathLabel n) : Continuous (fun h : Coeff n => fieldTest h q) := by
  have hc : Continuous (fun h : Coeff n => (generator h).val) := by
    simp only [generator,pathHamiltonian_eq_sum]
    fun_prop
  have hs : Continuous (fun h : Coeff n => squareTrace h q) := by
    unfold squareTrace
    fun_prop
  have ht : Continuous (fun h : Coeff n => cubicTrace h) := by
    unfold cubicTrace
    fun_prop
  unfold fieldTest
  fun_prop

/-- Along either end of an edge, the absolute normalized quadratic
test is below 2r⁴ with probability at most 8r. -/
theorem gaussian_cubic_test {n : ℕ} (p q l : PathLabel n) (hqp : q≠p) (hlp : l≠p)
    (hpq : finitePauliMatrix (pathWord p)*finitePauliMatrix (pathWord q)=finitePauliMatrix (pathWord l))
    (hcomm : finitePauliMatrix (pathWord q)*finitePauliMatrix (pathWord p)=
      finitePauliMatrix (pathWord p)*finitePauliMatrix (pathWord q)) {r : ℝ} (hr : 0<r) :
    (fieldLaw n).real {h | |fieldTest h q|<2*(2:ℝ)^(n+2)*r^4}≤8*r := by
  let γ := gaussianReal 0 1
  let μ := fieldLaw n
  let D := (2:ℝ)^(n+2)
  let S := {h : Coeff n | |fieldTest h q|<2*D*r^4}
  let B := {h : Coeff n | |h l|<r}
  have hS : MeasurableSet S := measurableSet_lt (continuous_fieldTest q).abs.measurable measurable_const
  have hB : MeasurableSet B := measurableSet_lt (measurable_pi_apply l).abs measurable_const
  have hd : 0<D := pow_pos (by norm_num) _
  have hb : μ B ≤ ENNReal.ofReal (2*r) := by
    let I := Ioo (-r) r
    have he : B=(fun h : Coeff n => h l) ⁻¹' I := by
      ext h
      change |h l|<r ↔ -r<h l ∧ h l<r
      exact abs_lt
    rw [he,(measurePreserving_eval (fun _ : PathLabel n => γ) l).measure_preimage measurableSet_Ioo.nullMeasurableSet]
    exact (standard_gaussian_le_volume I).trans (by rw [Real.volume_Ioo]; apply ENNReal.ofReal_le_ofReal; linarith)
  have hpres := PrefixCouplings.resample_preserving γ p
  simp only [Measure.infinitePi_eq_pi] at hpres
  have hs : μ (S \ B) ≤ ENNReal.ofReal (6*r) := by
    rw [←hpres.measure_preimage (hS.diff hB).nullMeasurableSet,
      Measure.prod_apply ((hS.diff hB).preimage hpres.measurable)]
    calc
      _ ≤ ∫⁻ _h : Coeff n, ENNReal.ofReal (6*r) ∂μ := by
        apply lintegral_mono
        intro h
        change γ {x : ℝ | update h p x∈S \ B} ≤ _
        by_cases hh : |h l|<r
        · have hem : {x : ℝ | update h p x∈S \ B}=∅ := eq_empty_iff_forall_notMem.mpr (by
            intro x hx
            apply hx.2
            change |update h p x l|<r
            rwa [update_of_ne hlp])
          simp only [hem,measure_empty,zero_le]
        · let u := 2*D*h l
          obtain ⟨a,b,c,he⟩ := cubic_slice_data h p q l hqp hlp hpq hcomm
          have hu : u≠0 := mul_ne_zero (mul_ne_zero (by norm_num) hd.ne') (abs_pos.mp (hr.trans_le (le_of_not_gt hh)))
          refine (measure_mono ?_).trans (cubic_sublevel u a b c r hu hr.le)
          intro x hx
          change |u*x^3+a*x^2+b*x+c| < |u| *r^3
          rw [←he x]
          have hh' := hx.1
          change |fieldTest (update h p x) q|<2*D*r^4 at hh'
          apply hh'.trans_le
          dsimp only [u]
          rw [abs_mul,abs_of_nonneg (mul_nonneg (by norm_num) hd.le)]
          calc
            _ = (2*D*r)*r^3 := by ring
            _ ≤ _ := mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_left (le_of_not_gt hh) (by positivity)) (pow_nonneg hr.le 3)
      _ = _ := by simp [μ]
  have hm : μ S≤ENNReal.ofReal (8*r) := calc
    _ ≤ μ (B∪(S \ B)) := measure_mono fun h hh => by
      by_cases hB' : h∈B
      · exact Or.inl hB'
      · exact Or.inr ⟨hh,hB'⟩
    _ ≤ _ := measure_union_le ..
    _ ≤ _ := add_le_add hb hs
    _ = _ := by rw [←ENNReal.ofReal_add (by positivity) (by positivity)]; congr 1; ring
  exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top hm).trans_eq (ENNReal.toReal_ofReal (by positivity))

#print axioms gaussian_cubic_test
end
end GaloisForLFunctions.HTGeometry.Dephasing.PairedFields.LongitudinalRank.QuadraticTest
