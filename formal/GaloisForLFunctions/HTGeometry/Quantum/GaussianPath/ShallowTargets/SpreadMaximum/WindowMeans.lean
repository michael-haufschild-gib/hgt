import GaloisForLFunctions.RHTower.BohrCesaroMean
import GaloisForLFunctions.HTGeometry.ReplicaCollisionExtremality

/-!
# Window means of squared exponential sums

Over a window [a, T] the mean of e^{-iθt} tends to 1 when θ = 0 and to 0
otherwise, its primitive being bounded by 2/|θ|. Expanding the square,

  (1/(T-a)) ∫_a^T |∑_p c_p e^{-iθ_p t}|² dt → ∑_{θ_p = θ_q} c_p c̄_q.

When θ_p = θ_q forces p = q unless both lie in a set Z on which θ vanishes,
the limit is ∑_{p ∉ Z} |c_p|² + |∑_{p ∈ Z} c_p|². Energies without balanced
integer relations have this property for the gaps E_j - E_k, with Z the
diagonal.
-/

open Filter Topology
open scoped ComplexConjugate
namespace GaloisForLFunctions.HTGeometry.ShallowTargets.SpreadMaximum
noncomputable section

/-- Window mean of a character. -/
theorem tendsto_window_char (θ a : ℝ) :
    Tendsto (fun T : ℝ => (∫ t in a..T, Complex.exp (-Complex.I*(θ:ℂ)*(t:ℂ)))/((T-a:ℝ):ℂ))
      atTop (𝓝 (if θ = 0 then 1 else 0)) := by
  by_cases hθ : θ = 0
  · rw [if_pos hθ]
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_gt_atTop a] with T hT
    have hne : ((T-a:ℝ):ℂ) ≠ 0 := by exact_mod_cast (sub_pos.mpr hT).ne'
    have hint : ∫ t in a..T, Complex.exp (-Complex.I*(θ:ℂ)*(t:ℂ)) = ((T-a:ℝ):ℂ) := by
      simp [hθ]
    rw [hint, div_self hne]
  · rw [if_neg hθ]
    have hint (T : ℝ) : ‖∫ t in a..T, Complex.exp (-Complex.I*(θ:ℂ)*(t:ℂ))‖ ≤ 2/|θ| := by
      have hcont : Continuous fun t : ℝ => Complex.exp (-Complex.I*(θ:ℂ)*(t:ℂ)) := by fun_prop
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt
        (fun x _ => RHTower.hasDerivAt_charPrimitive hθ x) (hcont.intervalIntegrable _ _)]
      have hden : ‖-Complex.I*(θ:ℂ)‖ = |θ| := by
        rw [norm_mul, norm_neg, Complex.norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs]
      refine (norm_sub_le _ _).trans (le_of_eq ?_)
      rw [norm_div, norm_div, hden, RHTower.norm_char, RHTower.norm_char]
      ring
    have hbound : ∀ᶠ T : ℝ in atTop,
        ‖(∫ t in a..T, Complex.exp (-Complex.I*(θ:ℂ)*(t:ℂ)))/((T-a:ℝ):ℂ)‖ ≤ (2/|θ|)/(T-a) := by
      filter_upwards [eventually_gt_atTop a] with T hT
      rw [norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (sub_pos.mpr hT)]
      exact div_le_div_of_nonneg_right (hint T) (sub_pos.mpr hT).le
    have hsub : Tendsto (fun T : ℝ => T-a) atTop atTop := by
      simpa [sub_eq_add_neg] using tendsto_atTop_add_const_right atTop (-a) tendsto_id
    exact squeeze_zero_norm' hbound (tendsto_const_nhds.div_atTop hsub)

variable {ι : Type*} [Fintype ι]

/-- Window mean of a finite exponential sum: the zero frequencies survive. -/
theorem tendsto_window_expSum (c : ι → ℂ) (θ : ι → ℝ) (a : ℝ) :
    Tendsto (fun T : ℝ =>
        (∫ t in a..T, ∑ p, c p*Complex.exp (-Complex.I*(θ p:ℂ)*(t:ℂ)))/((T-a:ℝ):ℂ))
      atTop (𝓝 (∑ p, if θ p = 0 then c p else 0)) := by
  have hsplit (T : ℝ) :
      (∫ t in a..T, ∑ p, c p*Complex.exp (-Complex.I*(θ p:ℂ)*(t:ℂ)))/((T-a:ℝ):ℂ) =
        ∑ p, c p*((∫ t in a..T, Complex.exp (-Complex.I*(θ p:ℂ)*(t:ℂ)))/((T-a:ℝ):ℂ)) := by
    rw [intervalIntegral.integral_finsetSum fun p _ =>
      (by fun_prop : Continuous fun t : ℝ =>
        c p*Complex.exp (-Complex.I*(θ p:ℂ)*(t:ℂ))).intervalIntegrable _ _,
      Finset.sum_div]
    refine Finset.sum_congr rfl fun p _ => ?_
    rw [intervalIntegral.integral_const_mul, mul_div_assoc]
  simp_rw [hsplit]
  refine tendsto_finsetSum _ fun p _ => ?_
  have h := (tendsto_window_char (θ p) a).const_mul (c p)
  by_cases hp : θ p = 0
  · simpa [hp] using h
  · simpa [hp] using h

/-- The square of an exponential sum as an exponential sum over pairs. -/
theorem normSq_expSum (c : ι → ℂ) (θ : ι → ℝ) (t : ℝ) :
    ((‖∑ p, c p*Complex.exp (-Complex.I*(θ p:ℂ)*(t:ℂ))‖^2 : ℝ) : ℂ) =
      ∑ p, ∑ q, c p*conj (c q)*Complex.exp (-Complex.I*((θ p-θ q:ℝ):ℂ)*(t:ℂ)) := by
  rw [Complex.ofReal_pow, ← Complex.mul_conj', map_sum, Finset.sum_mul_sum]
  refine Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun q _ => ?_
  rw [map_mul, ← Complex.exp_conj]
  have hc : conj (-Complex.I*(θ q:ℂ)*(t:ℂ)) = Complex.I*(θ q:ℂ)*(t:ℂ) := by
    simp [Complex.conj_ofReal]
  rw [hc]
  calc c p*Complex.exp (-Complex.I*(θ p:ℂ)*(t:ℂ))*(conj (c q)*Complex.exp (Complex.I*(θ q:ℂ)*(t:ℂ)))
      = c p*conj (c q)*(Complex.exp (-Complex.I*(θ p:ℂ)*(t:ℂ))*
          Complex.exp (Complex.I*(θ q:ℂ)*(t:ℂ))) := by ring
    _ = _ := by
      rw [← Complex.exp_add]
      congr 2
      push_cast
      ring

/-- **Window mean of a squared exponential sum**: the pairs of equal frequency survive. -/
theorem tendsto_window_normSq (c : ι → ℂ) (θ : ι → ℝ) (a : ℝ) :
    Tendsto (fun T : ℝ =>
        (∫ t in a..T, ‖∑ p, c p*Complex.exp (-Complex.I*(θ p:ℂ)*(t:ℂ))‖^2)/(T-a))
      atTop (𝓝 (∑ p, ∑ q, if θ p = θ q then c p*conj (c q) else 0).re) := by
  have h := tendsto_window_expSum (fun r : ι × ι => c r.1*conj (c r.2)) (fun r => θ r.1-θ r.2) a
  have hlim : (∑ r : ι × ι, if θ r.1-θ r.2 = 0 then c r.1*conj (c r.2) else 0) =
      ∑ p, ∑ q, if θ p = θ q then c p*conj (c q) else 0 := by
    rw [Fintype.sum_prod_type]
    simp only [sub_eq_zero]
  rw [hlim] at h
  have hC : Tendsto (fun T : ℝ =>
      (((∫ t in a..T, ‖∑ p, c p*Complex.exp (-Complex.I*(θ p:ℂ)*(t:ℂ))‖^2)/(T-a) : ℝ) : ℂ))
      atTop (𝓝 (∑ p, ∑ q, if θ p = θ q then c p*conj (c q) else 0)) := by
    refine h.congr fun T => ?_
    rw [Complex.ofReal_div, ← intervalIntegral.integral_ofReal]
    congr 1
    refine intervalIntegral.integral_congr fun t _ => ?_
    rw [normSq_expSum, Fintype.sum_prod_type]
  exact ((Complex.continuous_re.tendsto _).comp hC).congr fun T => Complex.ofReal_re _

/-- Under a gap condition the surviving pairs are the diagonal off Z and all of Z × Z. -/
theorem sum_freq_pairs_of_gap [DecidableEq ι] (c : ι → ℂ) (θ : ι → ℝ) (Z : Finset ι)
    (hgap : ∀ p q, θ p = θ q → p = q ∨ (p ∈ Z ∧ q ∈ Z)) (hZ : ∀ p ∈ Z, θ p = 0) :
    (∑ p, ∑ q, if θ p = θ q then c p*conj (c q) else 0).re =
      ∑ p, (if p ∈ Z then 0 else ‖c p‖^2)+‖∑ p ∈ Z, c p‖^2 := by
  have hsplit (p q : ι) : (if θ p = θ q then c p*conj (c q) else 0) =
      (if p ∉ Z ∧ q = p then c p*conj (c q) else 0)+
        (if p ∈ Z ∧ q ∈ Z then c p*conj (c q) else 0) := by
    by_cases hpq : θ p = θ q
    · rw [if_pos hpq]
      rcases hgap p q hpq with h | ⟨hp, hq⟩
      · subst h
        by_cases hp : p ∈ Z <;> simp [hp]
      · simp [hp, hq]
    · have h1 : ¬(p ∉ Z ∧ q = p) := fun h => hpq (by rw [h.2])
      have h2 : ¬(p ∈ Z ∧ q ∈ Z) := fun h => hpq (by rw [hZ p h.1, hZ q h.2])
      rw [if_neg hpq, if_neg h1, if_neg h2, add_zero]
  have hA : ∑ p, ∑ q, (if p ∉ Z ∧ q = p then c p*conj (c q) else 0) =
      ∑ p, (((if p ∈ Z then 0 else ‖c p‖^2 : ℝ)) : ℂ) := by
    refine Finset.sum_congr rfl fun p _ => ?_
    by_cases hp : p ∈ Z
    · simp [hp]
    · simp [hp, Complex.mul_conj']
  have hB : ∑ p, ∑ q, (if p ∈ Z ∧ q ∈ Z then c p*conj (c q) else 0) =
      ((‖∑ p ∈ Z, c p‖^2 : ℝ) : ℂ) := by
    have hf (p q : ι) : (if p ∈ Z ∧ q ∈ Z then c p*conj (c q) else 0) =
        (if p ∈ Z then c p else 0)*(if q ∈ Z then conj (c q) else 0) := by
      by_cases hp : p ∈ Z <;> by_cases hq : q ∈ Z <;> simp [hp, hq]
    simp_rw [hf]
    rw [← Finset.sum_mul_sum, Finset.sum_ite_mem, Finset.sum_ite_mem, Finset.univ_inter,
      ← map_sum, Complex.ofReal_pow, Complex.mul_conj']
  have htot : (∑ p, ∑ q, if θ p = θ q then c p*conj (c q) else 0) =
      ((∑ p, (if p ∈ Z then 0 else ‖c p‖^2)+‖∑ p ∈ Z, c p‖^2 : ℝ) : ℂ) := by
    simp_rw [hsplit, Finset.sum_add_distrib]
    rw [hA, hB, Complex.ofReal_add, Complex.ofReal_sum]
  rw [htot, Complex.ofReal_re]

/-- Energies without balanced integer relations have non-degenerate gaps. -/
theorem gap_of_maximallyProjective {I : Type*} [Fintype I] [DecidableEq I] {E : I → ℝ}
    (hE : MaximallyProjectiveEnergy E) {j k j' k' : I} (h : E j-E k = E j'-E k') :
    (j = j' ∧ k = k') ∨ (j = k ∧ j' = k') := by
  let v : I → ℤ := fun i => (if i = j then 1 else 0)-(if i = k then 1 else 0)-
    (if i = j' then 1 else 0)+(if i = k' then 1 else 0)
  have hbal : SpectralCharacterBalanced v := by
    show ∑ i, v i = 0
    simp only [v, Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_ite_eq',
      Finset.mem_univ, if_true]
    ring
  have hval : ∑ i, (v i:ℝ)*E i = 0 := by
    simp only [v, Int.cast_add, Int.cast_sub, Int.cast_ite, Int.cast_one, Int.cast_zero, add_mul,
      sub_mul, ite_mul, one_mul, zero_mul, Finset.sum_add_distrib, Finset.sum_sub_distrib,
      Finset.sum_ite_eq', Finset.mem_univ, if_true]
    linarith only [h]
  have e (i : I) : v i = 0 := congrFun (hE v hbal hval) i
  rcases eq_or_ne j k with hjk | hjk
  · subst hjk
    have e1 := e j'
    simp only [v] at e1
    refine Or.inr ⟨rfl, ?_⟩
    by_contra hne
    rw [if_neg hne] at e1
    split_ifs at e1 <;> omega
  · have e1 := e j
    simp only [v, if_neg hjk] at e1
    have hj : j = j' := by
      by_contra hne
      rw [if_neg hne] at e1
      split_ifs at e1 <;> omega
    subst hj
    have e2 := e k
    simp only [v, if_neg hjk.symm] at e2
    refine Or.inl ⟨rfl, ?_⟩
    by_contra hne
    rw [if_neg hne] at e2
    split_ifs at e2 <;> omega

end
end GaloisForLFunctions.HTGeometry.ShallowTargets.SpreadMaximum
