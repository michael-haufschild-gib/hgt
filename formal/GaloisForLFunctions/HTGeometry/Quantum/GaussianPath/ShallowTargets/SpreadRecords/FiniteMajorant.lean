import GaloisForLFunctions.HTGeometry.Quantum.GaussianPath.ShallowTargets.SpreadMaximum.WindowMeans
import GaloisForLFunctions.HTGeometry.Quantum.GaussianPath.SpectralJets.PrunedSpectrum.Majorant

/-!
# Finite records under a nonnegative exponential majorant

Let G(t) = ∑_α a_α e^{-iθ_α t} be real and nonnegative. Grouping the terms by frequency,
G(t) = ∑_x g_x e^{-ixt} with g_x = ∑_{θ_α = x} a_α. The window mean of G(t) e^{ix t} tends to
g_x, and its modulus is at most the window mean of G, which tends to g_0: every coefficient is
at most the long-time mean, |g_x| ≤ g_0.

If G ≥ κ on a set U, then on any record [u, u + T] long enough to pay all frequencies at
resolution δ, U occupies at most (N + 2) (g_0/κ) T, where N counts the frequencies below δ
(the Fejér duration bound PrunedSpectrum.duration). The record is arbitrary: the bound is
uniform in its origin.
-/

open Finset Filter Topology MeasureTheory Set
namespace GaloisForLFunctions.HTGeometry.ShallowTargets.SpreadRecords
noncomputable section

variable {Λ : Type*} [Fintype Λ]

/-- The exponential sum ∑_α a_α e^{-iθ_α t}. -/
def expSum (a : Λ → ℂ) (θ : Λ → ℝ) (t : ℝ) : ℂ :=
  ∑ α, a α*Complex.exp (-Complex.I*(θ α:ℂ)*(t:ℂ))

/-- Coefficient of the frequency x: the sum of the a_α with θ_α = x. -/
def freqCoeff (a : Λ → ℂ) (θ : Λ → ℝ) (x : ℝ) : ℂ :=
  ∑ α, if θ α = x then a α else 0

theorem continuous_expSum (a : Λ → ℂ) (θ : Λ → ℝ) : Continuous (expSum a θ) := by
  unfold expSum
  fun_prop

/-- Grouping by frequency. -/
theorem expSum_eq_sum_image (a : Λ → ℂ) (θ : Λ → ℝ) (t : ℝ) :
    expSum a θ t =
      ∑ x ∈ Finset.univ.image θ, freqCoeff a θ x*Complex.exp (-Complex.I*(x:ℂ)*(t:ℂ)) := by
  unfold expSum freqCoeff
  rw [← Finset.sum_fiberwise_of_maps_to (s := Finset.univ) (t := Finset.univ.image θ) (g := θ)
    (fun α _ => mem_image_of_mem θ (Finset.mem_univ α))]
  refine sum_congr rfl fun x _ => ?_
  rw [sum_filter, sum_mul]
  refine sum_congr rfl fun α _ => ?_
  split_ifs with h
  · rw [h]
  · rw [zero_mul]

/-- The window mean of e^{ix₀t} times the sum tends to the coefficient of x₀. -/
theorem tendsto_window_freqCoeff (a : Λ → ℂ) (θ : Λ → ℝ) (x₀ a₀ : ℝ) :
    Tendsto (fun T : ℝ => (∫ t in a₀..T, expSum a θ t*Complex.exp (Complex.I*(x₀:ℂ)*(t:ℂ)))/
      ((T-a₀:ℝ):ℂ)) atTop (𝓝 (freqCoeff a θ x₀)) := by
  have h := SpreadMaximum.tendsto_window_expSum a (fun α => θ α-x₀) a₀
  have hlim : (∑ α, if θ α-x₀ = 0 then a α else 0) = freqCoeff a θ x₀ := by
    unfold freqCoeff
    simp only [sub_eq_zero]
  rw [hlim] at h
  refine h.congr fun T => ?_
  congr 1
  refine intervalIntegral.integral_congr fun t _ => ?_
  simp only [expSum, sum_mul]
  refine sum_congr rfl fun α _ => ?_
  rw [mul_assoc (a α) (Complex.exp _) (Complex.exp _), ← Complex.exp_add]
  congr 2
  push_cast
  ring

variable {G : ℝ → ℝ} {a : Λ → ℂ} {θ : Λ → ℝ}

theorem continuous_of_expSum (hG : ∀ t, (G t : ℂ) = expSum a θ t) : Continuous G := by
  have h : G = fun t => (expSum a θ t).re := funext fun t => by rw [← hG t, Complex.ofReal_re]
  rw [h]
  exact Complex.continuous_re.comp (continuous_expSum a θ)

/-- The window means of G tend to the real part of its zero coefficient. -/
theorem tendsto_window_zero (hG : ∀ t, (G t : ℂ) = expSum a θ t) (a₀ : ℝ) :
    Tendsto (fun T : ℝ => (∫ t in a₀..T, G t)/(T-a₀)) atTop (𝓝 (freqCoeff a θ 0).re) := by
  have h := (Complex.continuous_re.tendsto _).comp (tendsto_window_freqCoeff a θ 0 a₀)
  refine h.congr fun T => ?_
  simp only [Function.comp_apply, Complex.ofReal_zero, mul_zero, zero_mul, Complex.exp_zero,
    mul_one]
  rw [Complex.div_ofReal_re]
  congr 1
  rw [← intervalIntegral.integral_congr (fun t _ => hG t), intervalIntegral.integral_ofReal,
    Complex.ofReal_re]

/-- **Coefficients are at most the mean.** For a real nonnegative exponential sum,
|g_x| ≤ Re g_0 for every frequency x. -/
theorem norm_freqCoeff_le (hG : ∀ t, (G t : ℂ) = expSum a θ t) (hG0 : ∀ t, 0 ≤ G t) (x : ℝ) :
    ‖freqCoeff a θ x‖ ≤ (freqCoeff a θ 0).re := by
  have hn (t : ℝ) : ‖expSum a θ t*Complex.exp (Complex.I*(x:ℂ)*(t:ℂ))‖ = G t := by
    rw [← hG t, norm_mul, Complex.norm_exp]
    simp [abs_of_nonneg (hG0 t)]
  refine le_of_tendsto_of_tendsto (tendsto_window_freqCoeff a θ x 0).norm
    (tendsto_window_zero hG 0) ?_
  filter_upwards [eventually_gt_atTop 0] with T hT
  have hint : ‖∫ t in (0:ℝ)..T, expSum a θ t*Complex.exp (Complex.I*(x:ℂ)*(t:ℂ))‖ ≤
      ∫ t in (0:ℝ)..T, G t := by
    refine (intervalIntegral.norm_integral_le_integral_norm hT.le).trans_eq ?_
    exact intervalIntegral.integral_congr fun t _ => hn t
  rw [norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by linarith : (0:ℝ) < T-0)]
  exact div_le_div_of_nonneg_right hint (by linarith)

/-- **Finite records.** If G ≥ κ > 0 on U, the record [u, u + T] pays all frequencies at
resolution δ, and at most N frequencies lie below δ, then U occupies at most (N + 2) (l/κ) T of
the record, where l is the long-time mean of G. -/
theorem volume_le_of_expSum {U : Set ℝ} (hU : MeasurableSet U)
    (hG : ∀ t, (G t : ℂ) = expSum a θ t) (hG0 : ∀ t, 0 ≤ G t) {κ : ℝ} (hκ : 0 < κ)
    (hfit : ∀ t ∈ U, κ ≤ G t) {l a₀ : ℝ}
    (hl : Tendsto (fun T : ℝ => (∫ t in a₀..T, G t)/(T-a₀)) atTop (𝓝 l)) {δ T : ℝ}
    (hδ : 0 < δ) (hT : 0 < T) (hpay : 2*(Fintype.card Λ:ℝ) ≤ T*δ) {N : ℕ}
    (hN : ((Finset.univ.image θ).filter fun x => |x| < δ).card ≤ N) (u : ℝ) :
    volume.real (U ∩ Icc u (u+T)) ≤ ((N:ℝ)+2)*(l/κ)*T := by
  have hl0 : l = (freqCoeff a θ 0).re := tendsto_nhds_unique hl (tendsto_window_zero hG a₀)
  set g := freqCoeff a θ with hg
  set Θ := Finset.univ.image θ with hΘ
  set A := Θ.erase 0 with hA
  have hcoef := norm_freqCoeff_le hG hG0
  have hμ : 0 ≤ l/κ := div_nonneg (hl0 ▸ (norm_nonneg _).trans (hcoef 0)) hκ.le
  have hsplit (t : ℝ) : G t = (g 0).re +
      ∑ x ∈ A, (g x*Complex.exp (-Complex.I*(x:ℂ)*(t:ℂ))).re := by
    have h1 : G t = ∑ x ∈ Θ, (g x*Complex.exp (-Complex.I*(x:ℂ)*(t:ℂ))).re := by
      rw [← Complex.re_sum, ← expSum_eq_sum_image, ← hG t, Complex.ofReal_re]
    rw [h1]
    by_cases h0 : (0:ℝ) ∈ Θ
    · rw [← sum_erase_add Θ _ h0, add_comm, hA]
      simp
    · have hz : g 0 = 0 := by
        rw [hg]
        unfold freqCoeff
        refine sum_eq_zero fun α _ => if_neg fun h => h0 ?_
        rw [← h]
        exact mem_image_of_mem θ (Finset.mem_univ α)
      rw [hz, Complex.zero_re, zero_add, hA, erase_eq_of_notMem h0]
  have hdom (t : ℝ) : U.indicator (fun _ => (1:ℝ)) t ≤
      l/κ + ∑ x ∈ A, SpectralJets.PrunedSpectrum.tone (g x/κ) (-x) t := by
    have htone : ∑ x ∈ A, SpectralJets.PrunedSpectrum.tone (g x/κ) (-x) t =
        (∑ x ∈ A, (g x*Complex.exp (-Complex.I*(x:ℂ)*(t:ℂ))).re)/κ := by
      rw [sum_div]
      refine sum_congr rfl fun x _ => ?_
      unfold SpectralJets.PrunedSpectrum.tone
      rw [show g x/(κ:ℂ)*Complex.exp (Complex.I*(((-x:ℝ):ℂ)*(t:ℂ))) =
          (g x*Complex.exp (-Complex.I*(x:ℂ)*(t:ℂ)))*((κ⁻¹:ℝ):ℂ) by
        push_cast
        ring_nf]
      rw [Complex.re_mul_ofReal, div_eq_mul_inv]
    have hrhs : l/κ + ∑ x ∈ A, SpectralJets.PrunedSpectrum.tone (g x/κ) (-x) t = G t/κ := by
      rw [htone, hsplit t, hl0, add_div]
    rw [hrhs]
    by_cases ht : t ∈ U
    · rw [indicator_of_mem ht]
      exact (one_le_div hκ).mpr (hfit t ht)
    · rw [indicator_of_notMem ht]
      exact div_nonneg (hG0 t) hκ.le
  have hc (x : ℝ) (_ : x ∈ A) : ‖g x/κ‖ ≤ l/κ := by
    rw [norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hκ, hl0]
    exact div_le_div_of_nonneg_right (hcoef x) hκ.le
  have hAcard : (A.card:ℝ) ≤ Fintype.card Λ := by
    exact_mod_cast (card_erase_le).trans (card_image_le.trans (by rw [card_univ]))
  have hd := SpectralJets.PrunedSpectrum.duration A (fun x => g x/κ) (fun x => -x) hU hμ hc hdom hδ hT
    ((mul_le_mul_of_nonneg_left hAcard (by norm_num)).trans hpay) u
  refine hd.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right ?_ hμ) hT.le)
  have hsub : (A.filter fun x => |-x| < δ) ⊆ Θ.filter fun x => |x| < δ := by
    intro x hx
    rw [mem_filter, abs_neg] at hx
    exact mem_filter.mpr ⟨mem_of_mem_erase hx.1, hx.2⟩
  have := (Finset.card_le_card hsub).trans hN
  have h' : ((A.filter fun x => |-x| < δ).card:ℝ) ≤ N := by exact_mod_cast this
  linarith only [h']

end
end GaloisForLFunctions.HTGeometry.ShallowTargets.SpreadRecords
