import GaloisForLFunctions.ArithmeticPositiveDuality.PrimeGas.TemperatureMixtures.SpectralEdge.TraceDomain
import GaloisForLFunctions.ArithmeticPositiveDuality.PrimeGas.TemperatureMixtures.SpectralEdge.EdgeAtom

/-! # The partition residue equals the fraction of preparations at the upper edge -/

noncomputable section
namespace GaloisForLFunctions.ArithmeticPositiveDuality.PrimeGas.TemperatureMixtures.SpectralEdge
open Filter Topology MeasureTheory OccupationRefinement.NormalizedTrace

/-- The real partition series on its domain of absolute convergence. -/
def realTrace (μ : Law) (b : ℝ) := ∑' n, weight μ n * boltzmann b n

theorem operator_trace (μ : Law) (b : ℝ) (h : traceDomain μ b) :
    ContinuousLinearMap.opTrace (gibbs μ b h) = (realTrace μ b : ℂ) := by
  rw [gibbs,diagonal_trace,realTrace,Complex.ofReal_tsum]
  apply tsum_congr
  intro n
  simp only [dampedHeat,boltzmann,heat,Complex.ofReal_mul,Complex.ofReal_exp,Complex.ofReal_neg]

theorem edge_product (μ : Law) (hr : 0 < edge μ) :
    edge μ * scale (1/2-splitBoundary μ) = 1 := by
  rw [scale,splitBoundary,show (1/2-(1/2+Real.log (edge μ)/energy 2))*energy 2 = -Real.log (edge μ)
    by field_simp [log_two_pos.ne']; ring,Real.exp_neg,Real.exp_log hr,mul_inv_cancel₀ hr.ne']

private def total (h : ℝ) := ∑' n, boltzmann (1+h) n

private theorem total_residue : Tendsto (fun h => h * total h) (𝓝[>] (0:ℝ)) (𝓝 1) := by
  have pos : ∀ᶠ h : ℝ in 𝓝[>] 0, 0 < h := self_mem_nhdsWithin
  have hh : Tendsto (fun h : ℝ => ((1+h : ℝ) : ℂ)) (𝓝[>] (0:ℝ)) (𝓝[≠] 1) := by
    apply tendsto_nhdsWithin_iff.mpr
    refine ⟨?_,?_⟩
    · have ht : Continuous (fun h : ℝ => ((1+h : ℝ) : ℂ)) := by fun_prop
      simpa only [add_zero,Complex.ofReal_one] using (ht.tendsto 0).mono_left nhdsWithin_le_nhds
    · filter_upwards [pos] with h hp
      change ((1+h : ℝ) : ℂ) ≠ 1
      exact_mod_cast (ne_of_gt (lt_add_of_pos_right 1 hp))
  have got := Complex.continuous_re.continuousAt.tendsto.comp (riemannZeta_residue_one.comp hh)
  apply got.congr'
  filter_upwards [pos] with h hp
  have z := tsum_boltzmann (lt_add_of_pos_right 1 hp)
  change (((((1+h : ℝ) : ℂ)-1)*riemannZeta ((1+h : ℝ) : ℂ))).re = h*total h
  rw [← z,← Complex.ofReal_one,← Complex.ofReal_sub,← Complex.ofReal_mul,Complex.ofReal_re,
    show 1+h-1=h by ring,total]

private theorem term_factor (μ : Law) (h : ℝ) (n : ℕ+) :
    weight μ n * boltzmann (traceBoundary μ+h) n =
      gain μ (splitBoundary μ : ℂ) n * boltzmann (1+h) n := by
  rw [gain_eq,Complex.ofReal_re,scale_power,mul_assoc,boltzmann,boltzmann,← Real.exp_add]
  unfold traceBoundary
  congr 2
  ring

private theorem atom_le_gain (μ : Law) (hr : 0 < edge μ) (n : ℕ+) :
    atom μ ≤ gain μ (splitBoundary μ : ℂ) n := by
  have inc : atom μ ≤ tailMass μ (edge μ) :=
    measureReal_mono (fun r (hr : r.val = edge μ) => hr.ge)
  have h := gain_lower μ (splitBoundary μ : ℂ) (edge_mem μ).1 n
  rw [Complex.ofReal_re,edge_product μ hr,Real.one_rpow,mul_one] at h
  exact inc.trans h

private theorem gain_le_one (μ : Law) (hr : 0 < edge μ) (n : ℕ+) :
    gain μ (splitBoundary μ : ℂ) n ≤ 1 := by
  have h := gain_upper μ (splitBoundary μ : ℂ) n
  rwa [Complex.ofReal_re,edge_product μ hr,Real.one_rpow] at h

/-- A finite initial segment costs at most its size. The upper tail costs at most its gain cap
times the ordinary zeta sum. -/
private theorem trace_bounds (μ : Law) (hr : 0 < edge μ) {A : ℝ} (ha : atom μ < A) :
    ∃ C : ℝ, ∀ h : ℝ, 0 < h →
      atom μ * total h ≤ realTrace μ (traceBoundary μ+h) ∧
      realTrace μ (traceBoundary μ+h) ≤ C + A*total h := by
  classical
  let s : ℂ := splitBoundary μ
  have lim := boundary_limit μ s (by exact edge_product μ hr)
  obtain ⟨N,hN⟩ := eventually_atTop.mp (lim.eventually_lt_const ha)
  let F := Set.finite_Iio N
  let S := F.toFinset
  let head := fun n : ℕ+ => if n ∈ S then (1:ℝ) else 0
  have hs : Summable head := summable_of_ne_finset_zero (s := S) fun n hn => if_neg hn
  refine ⟨∑' n, head n,fun h hp => ?_⟩
  let w := boltzmann (1+h)
  have hw := (summable_boltzmann_iff _).mpr (lt_add_of_pos_right 1 hp)
  have hsum : Summable fun n => gain μ s n * w n :=
    hw.of_nonneg_of_le (fun n => mul_nonneg (gain_nonnegative _ _ _) (boltzmann_pos _ _).le)
      (fun n => mul_le_of_le_one_left (boltzmann_pos _ _).le (gain_le_one μ hr n))
  have ha0 := (atom_nonneg μ).trans ha.le
  simp only [realTrace,term_factor]
  constructor
  · rw [total,← tsum_mul_left]
    exact (hw.mul_left _).tsum_le_tsum
      (fun n => mul_le_mul_of_nonneg_right (atom_le_gain μ hr n) (boltzmann_pos _ _).le) hsum
  · change _ ≤ (∑' n, head n) + A * ∑' n, w n
    rw [← tsum_mul_left,← hs.tsum_add (hw.mul_left A)]
    apply hsum.tsum_le_tsum _ (hs.add (hw.mul_left A))
    intro n
    by_cases hn : n ∈ S
    · have hw1 : w n ≤ 1 := by
        have t := boltzmann_antitone n (show 0 ≤ 1+h by linarith only [hp])
        simpa only [boltzmann,neg_zero,zero_mul,Real.exp_zero,w] using t
      have small := (mul_le_of_le_one_left (boltzmann_pos _ _).le (gain_le_one μ hr n)).trans hw1
      change _ ≤ head n + A * w n
      rw [show head n = 1 from if_pos hn]
      exact small.trans (le_add_of_nonneg_right (mul_nonneg ha0 (boltzmann_pos _ _).le))
    · have hn' : N ≤ n := by
        by_contra! hlt
        exact hn (F.mem_toFinset.mpr hlt)
      change _ ≤ head n + A * w n
      rw [show head n = 0 from if_neg hn,zero_add]
      exact mul_le_mul_of_nonneg_right (hN n hn').le (boltzmann_pos _ _).le

/-- The one-sided real residue exists for every nonvacuum temperature mixture, including
distributions with no atom at their upper edge. -/
theorem trace_residue (μ : Law) (hr : 0 < edge μ) :
    Tendsto (fun h => h * realTrace μ (traceBoundary μ+h)) (𝓝[>] (0:ℝ)) (𝓝 (atom μ)) := by
  have pos : ∀ᶠ h : ℝ in 𝓝[>] 0, 0 < h := self_mem_nhdsWithin
  have hz : Tendsto (fun h : ℝ => h) (𝓝[>] 0) (𝓝 0) := nhdsWithin_le_nhds
  apply tendsto_order.2
  constructor
  · intro b hb
    obtain ⟨C,hC⟩ := trace_bounds μ hr (lt_add_one (atom μ))
    have lo := (total_residue.const_mul (atom μ)).eventually_const_lt (by simpa only [mul_one] using hb)
    filter_upwards [pos,lo] with h hp hlo
    have step := mul_le_mul_of_nonneg_left (hC h hp).1 hp.le
    exact hlo.trans_le (by linarith only [step])
  · intro b hb
    obtain ⟨A,ha,hb'⟩ := exists_between hb
    obtain ⟨C,hC⟩ := trace_bounds μ hr ha
    have lim := (hz.mul_const C).add (total_residue.const_mul A)
    have hi := lim.eventually_lt_const (by simpa only [zero_mul,mul_one,zero_add] using hb')
    filter_upwards [pos,hi] with h hp hhi
    have step := mul_le_mul_of_nonneg_left (hC h hp).2 hp.le
    exact lt_of_le_of_lt (by linarith only [step] : h * realTrace μ (traceBoundary μ+h) ≤
      h*C+A*(h*total h)) hhi

#print axioms operator_trace
#print axioms trace_residue

/-- The actual trace of the Gibbs operator a positive distance above the convergence boundary. -/
def boundaryTrace (μ : Law) (hr : 0 < edge μ) (h : Set.Ioi (0:ℝ)) : ℂ :=
  let b := traceBoundary μ + h.val
  ContinuousLinearMap.opTrace (gibbs μ (b : ℂ)
    (trace_above μ hr (b : ℂ) (lt_add_of_pos_right _ h.property)))

theorem operator_residue (μ : Law) (hr : 0 < edge μ) :
    Tendsto (fun h : Set.Ioi (0:ℝ) => (h.val : ℂ)*boundaryTrace μ hr h)
      (comap Subtype.val (𝓝[>] (0:ℝ))) (𝓝 (atom μ : ℂ)) := by
  have valLim : Tendsto (Subtype.val : Set.Ioi (0:ℝ) → ℝ)
      (comap Subtype.val (𝓝[>] (0:ℝ))) (𝓝[>] (0:ℝ)) := tendsto_comap
  have lim := (Complex.continuous_ofReal.tendsto _).comp ((trace_residue μ hr).comp valLim)
  apply lim.congr
  intro h
  change ((h.val * realTrace μ (traceBoundary μ+h.val) : ℝ) : ℂ) = _
  rw [boundaryTrace,operator_trace,Complex.ofReal_mul]

#print axioms operator_residue
end GaloisForLFunctions.ArithmeticPositiveDuality.PrimeGas.TemperatureMixtures.SpectralEdge
