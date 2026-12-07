import GaloisForLFunctions.ArithmeticPositiveDuality.PrimeGas.PrimeRemoval.RelativeEnergy.Composition
import GaloisForLFunctions.ArithmeticPositiveDuality.PrimeGas.PrimeRemoval.CalibrationWindow.EffectiveEnergy

/-! # Relative energies of all factors from one square -/

noncomputable section
namespace GaloisForLFunctions.ArithmeticPositiveDuality.PrimeGas.PrimeRemoval.RelativeEnergy
open Filter Topology CalibrationWindow

private theorem error_factor {a b : ℕ+} (ha : 1 < a) (hb : 1 < b) (S : ℕ → ℂ) :
    ∃ q : ℕ → ℝ, (∀ N, |q N| ≤ energy a + energy b) ∧ ∀ᶠ N in atTop,
      reading (S N) a N / reading (S N) b N =
        window (-1) a N / window (-1) b N * Real.exp ((1-2*(S N).re)*q N) := by
  let δ (N : ℕ) := 1-2*(S N).re
  choose u hu he using fun N => effective_energy (δ N) (show 1 < (a:ℕ) from ha) N
  choose v hv hf using fun N => effective_energy (δ N) (show 1 < (b:ℕ) from hb) N
  refine ⟨fun N => u N-v N,?_,?_⟩
  · intro N
    have la : 0 ≤ energy a := Real.log_nonneg (by exact_mod_cast ha.le)
    have lb : 0 ≤ energy b := Real.log_nonneg (by exact_mod_cast hb.le)
    have iu := hu N
    have iv := hv N
    change Real.log N-energy a ≤ u N ∧ u N ≤ Real.log N at iu
    change Real.log N-energy b ≤ v N ∧ v N ≤ Real.log N at iv
    exact abs_le.mpr ⟨by linarith only [iu.1,iv.2,lb],by linarith only [iu.2,iv.1,la]⟩
  · filter_upwards [eventually_ge_atTop 1] with N hN
    have powerId : -2*(S N).re = δ N-1 := by dsimp [δ]; ring
    change _ = window (-1) a N / window (-1) b N * Real.exp (δ N*(u N-v N))
    rw [reading_eq _ a hN,reading_eq _ b hN,powerId,he N,hf N,mul_div_mul_comm,←Real.exp_sub,←mul_sub]

/-- An arbitrarily slow approach to the isometry line suffices when energies
are compared with the same internal reference. -/
theorem ratios_on_line {S : ℕ → ℂ} (h : Tendsto (fun N => (S N).re) atTop (𝓝 (1/2)))
    (a : ℕ+) {b : ℕ+} (hb : 1 < b) : Tendsto (fun N => reading (S N) a N / reading (S N) b N)
      atTop (𝓝 (energy a / energy b)) := by
  by_cases ha : 1 < a
  · obtain ⟨q,bound,identity⟩ := error_factor ha hb S
    have δ : Tendsto (fun N => 1-2*(S N).re) atTop (𝓝 0) := by
      convert (h.const_mul 2).const_sub 1 using 1 <;> norm_num
    have squeeze := δ.norm.mul_const (energy a + energy b)
    rw [norm_zero,zero_mul] at squeeze
    have corr : Tendsto (fun N => (1-2*(S N).re)*q N) atTop (𝓝 0) := by
      apply tendsto_zero_iff_norm_tendsto_zero.mpr
      apply squeeze_zero (fun _ => norm_nonneg _) _ squeeze
      intro N
      rw [norm_mul]
      exact mul_le_mul_of_nonneg_left (bound N) (norm_nonneg _)
    have base : 0 < energy b := Real.log_pos (by exact_mod_cast (show 1 < (b:ℕ) from hb))
    have ratioLim := (harmonic_window a.pos).div (harmonic_window b.pos) base.ne'
    have lim := ratioLim.mul (Real.continuous_exp.continuousAt.tendsto.comp corr)
    rw [Real.exp_zero,mul_one] at lim
    apply lim.congr'
    filter_upwards [identity] with N hN using hN.symm
  · have one : a = 1 := by
      apply Subtype.ext
      change (a:ℕ) = 1
      change ¬ 1 < (a:ℕ) at ha
      have := a.pos
      omega
    subst a
    rw [show energy 1 = 0 by simp [energy],zero_div]
    apply tendsto_const_nhds.congr'
    filter_upwards [eventually_ge_atTop 1] with N hN
    rw [reading_eq _ _ hN,window_eq]
    simp

/-- One composition relation, expressed in the apparatus's own units, fixes every
energy ratio of the prime gas. -/
theorem ratios_from_square (S : ℕ → ℂ) :
    Tendsto (fun N => reading (S N) 4 N / reading (S N) 2 N) atTop (𝓝 2) ↔
      ∀ (a b : ℕ+), 1 < b → Tendsto (fun N => reading (S N) a N / reading (S N) b N)
        atTop (𝓝 (energy a / energy b)) := by
  constructor
  · exact fun h a _ hb => ratios_on_line ((square_additivity_iff S).mp h) a hb
  · intro h
    have twice : energy (4:ℕ+) / energy (2:ℕ+) = 2 := by
      have positive : 0 < energy (2:ℕ+) := Real.log_pos (by norm_num)
      change energy ((2:ℕ+)*2) / energy 2 = 2
      rw [energy_mul]
      apply (div_eq_iff positive.ne').mpr
      ring
    simpa only [twice] using h 4 2 (by decide)

/-- Any positive change of the apparatus's energy unit may vary with the cutoff. -/
theorem square_ratio_with_gain (S : ℕ → ℂ) (g : ℕ → ℝ) :
    Tendsto (fun N => Real.exp (g N) * reading (S N) 4 N / (Real.exp (g N) * reading (S N) 2 N))
      atTop (𝓝 2) ↔ Tendsto (fun N => (S N).re) atTop (𝓝 (1/2)) := by
  simp only [mul_div_mul_comm,div_self (Real.exp_pos _).ne',one_mul]
  exact square_additivity_iff S

/-- A fixed split conserves probability on the entire Hilbert space precisely when
the energy of 4 is asymptotically twice that of 2 in the same units. -/
theorem square_ratio_iff_isometry (s : ℂ) :
    Tendsto (fun N => reading s 4 N / reading s 2 N) atTop (𝓝 2) ↔
      ∃ T : Gas →ₗᵢ[ℂ] PairGas, ∀ f x, T f x = split s f x := by
  rw [split_isometric_iff]
  refine (square_additivity_iff (fun _ => s)).trans ⟨?_,?_⟩
  · exact fun h => tendsto_nhds_unique tendsto_const_nhds h
  · intro h
    rw [←h]
    exact tendsto_const_nhds

#print axioms square_ratio_iff_isometry
#print axioms square_ratio_with_gain
#print axioms ratios_on_line
#print axioms ratios_from_square
end GaloisForLFunctions.ArithmeticPositiveDuality.PrimeGas.PrimeRemoval.RelativeEnergy
