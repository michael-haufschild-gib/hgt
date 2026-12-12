import GaloisForLFunctions.HTGeometry.Quantum.GaussianPath.SpectralJets.MomentResponse.LinearSections.Disorder.Hamming
import GaloisForLFunctions.HTGeometry.Quantum.GaussianPath.SpectralJets.MomentResponse.LinearSections.Growth.Scale
import Mathlib.MeasureTheory.Measure.Prod

/-! # Concentration around a polynomial-probability open set

The product of the mass of the set and the mass outside its
coordinate neighbourhood is bounded by a Gaussian tail. -/

open MeasureTheory Finset Set
open scoped ENNReal
namespace GaloisForLFunctions.HTGeometry.SpectralJets.MomentResponse.LinearSections.Disorder
noncomputable section
open Filter Growth
variable {I : Type} [Fintype I] [DecidableEq I] {G : Set (I → ℝ)}

theorem hamming_tail (ν : Measure ℝ) [IsProbabilityMeasure ν] (g : G.Nonempty)
    (hg : IsOpen G) (m : ℝ) {t : ℝ} (ht : 0 ≤ t) :
    let μ := Measure.pi (fun _ : I => ν)
    μ.real {x | m < changes g x} * μ.real G ≤ Real.exp (Fintype.card I*t^2 - t*m) := by
  intro μ
  let π : Measure (Pairs I) := Measure.pi fun _ => ν.prod ν
  let p (z : Pairs I) := ((fun j => (z j).1),(fun j => (z j).2))
  have hp : MeasurePreserving p π (μ.prod μ) :=
    measurePreserving_arrowProdEquivProdArrow ℝ ℝ I (fun _ => ν) (fun _ => ν)
  let S := {x | m < changes g x}
  have hm : MeasurableSet S := measurableSet_lt measurable_const (changes_measurable g hg)
  let f (z : Pairs I) := ENNReal.ofReal (Real.exp (t*difference g z))
  have hf : Measurable f :=
    (measurable_const.mul (difference_measurable g hg)).exp.ennreal_ofReal
  have hi : p ⁻¹' (S ×ˢ G) ⊆ {z | ENNReal.ofReal (Real.exp (t*m)) ≤ f z} := by
    intro z hz
    have hx : m < changes g (fun j => (z j).1) := hz.1
    have hy : (fun j => (z j).2) ∈ G := hz.2
    apply ENNReal.ofReal_le_ofReal
    apply Real.exp_le_exp.mpr
    rw [difference,changes_zero g hy,sub_zero]
    exact mul_le_mul_of_nonneg_left hx.le ht
  have hb := (mul_meas_ge_le_lintegral (μ:=π) hf (ENNReal.ofReal (Real.exp (t*m)))).trans
    (difference_moment ν g hg t)
  have hc := (mul_le_mul_right (measure_mono hi) _).trans hb
  rw [hp.measure_preimage (hm.prod hg.measurableSet).nullMeasurableSet] at hc
  have hd := ENNReal.toReal_le_of_le_ofReal (Real.exp_pos _).le hc
  rw [ENNReal.toReal_mul,ENNReal.toReal_ofReal (Real.exp_pos _).le,←measureReal_def,
    measureReal_prod_prod] at hd
  rw [Real.exp_sub,le_div_iff₀ (Real.exp_pos _),mul_comm]
  exact hd

private theorem exponent {K n : ℕ} (hn : n ≤ 12*K) (hl : 13 ≤ radius K) :
    (n:ℝ)*(1/radius K^3)^2 - (1/radius K^3)*((K:ℝ)/radius K^2) ≤ -(radius K^2) := by
  have hl' : 0 < radius K := by linarith only [hl]
  have hh : (n:ℝ) ≤ 12*(K:ℝ) := by exact_mod_cast hn
  apply (sub_le_sub (mul_le_mul_of_nonneg_right hh (sq_nonneg (1/radius K^3))) le_rfl).trans
  have he : 12*(K:ℝ)*(1/radius K^3)^2 - (1/radius K^3)*((K:ℝ)/radius K^2) =
      radius K^2 * (12-radius K) := by
    rw [←radius_pow K]
    field_simp
  rw [he]
  linarith only [mul_le_mul_of_nonneg_left hl (sq_nonneg (radius K))]

/-- Uniform in the product law, the set and the number of variables. -/
theorem distance_tail :
    ∀ᶠ K : ℕ in atTop, ∀ {ι : Type} [Fintype ι] [DecidableEq ι],
      Fintype.card ι ≤ 12*K → ∀ (ν : Measure ℝ) [IsProbabilityMeasure ν],
      ∀ {G : Set (ι → ℝ)} (g : G.Nonempty), IsOpen G →
        let μ := Measure.pi (fun _ : ι => ν)
        1/(8*(K:ℝ)^2) ≤ μ.real G →
        μ.real {x | (K:ℝ)/radius K^2 < changes g x} ≤ 1/(K:ℝ)^2 := by
  filter_upwards [price_tail,radius_large.eventually (eventually_ge_atTop 13),
    eventually_ge_atTop 1] with K hprice hL hK
  intro ι _ _ hn ν _ G g hg μ hG
  have hp : 0 < (K:ℝ) := by exact_mod_cast hK
  have hL' : 0 < radius K := by linarith only [hL]
  have ht := (hamming_tail ν g hg ((K:ℝ)/radius K^2)
    (by positivity : 0 ≤ 1/radius K^3)).trans (Real.exp_le_exp.mpr (exponent hn hL))
  have hb := (mul_le_mul_of_nonneg_left hG
    (measureReal_nonneg (μ:=μ) (s:={x | (K:ℝ)/radius K^2 < changes g x}))).trans ht
  rw [le_div_iff₀ (by positivity)]
  rw [←mul_div_assoc,mul_one,div_le_iff₀ (by positivity)] at hb
  apply le_trans _ hprice
  linarith only [mul_le_mul_of_nonneg_left hb (by positivity : 0 ≤ (K:ℝ)^2)]

#print axioms hamming_tail
#print axioms distance_tail

end
end GaloisForLFunctions.HTGeometry.SpectralJets.MomentResponse.LinearSections.Disorder
