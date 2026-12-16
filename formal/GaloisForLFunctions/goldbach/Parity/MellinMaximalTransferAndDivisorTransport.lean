import GaloisForLFunctions.RHTower.Sieve.TriangularInversion
import GaloisForLFunctions.RHTower.Sieve.HarmonicLogBound
import GaloisForLFunctions.RHTower.SquarefreeCountingAsymptotic

/-!
# Polylogarithmic Mellin Maximal Endpoint Transfer and Multiplicative Divisor Transport

This module establishes the harmonic-analysis maximal-endpoint Mellin transfer inequality `(M)` and
the greedy Euclidean multiplicative divisor-transport inequality `τ_m(u) τ_n(u) ≤ τ_{m n}(u)` for
reflected marked prime root averages, together with the paired obstructions that force them:

1. **Inside-vs-outside frequency supremum gap and unsmoothed sharp-step `L¹` growth**
   (`exists_disjoint_tent_packets_sup_gap`, `unsmoothed_step_fourier_l1_lower_bound`):
   - across any nonempty finite modulus set `Qset` and bandwidth `V > 0`, disjointly supported
     continuous tent packets `F_q` on `[-V, V]` satisfy
     `∑_{q ∈ Qset} sup_{|v| ≤ V} F_q(v) = #Qset` while `sup_{|v| ≤ V} ∑_{q ∈ Qset} F_q(v) = 1`;
   - for `A < s` (`Δ = s - A > 0`) and `K ≥ 1`, the unsmoothed Fourier transform
     `∫_A^s exp(-i v y) dy` satisfies at `V = 2π K / Δ`
     `∫_{-V}^V ‖∫_A^s exp(-i v y) dy‖ dv ≥ (1 / 2) ∑_{k = 1}^K 1 / k`.

2. **Common-envelope polylogarithmic Mellin maximal endpoint transfer `(M)`**
   (`trapezoidStep_fourierInv_eq`, `norm_fourier_trapezoidStep_le`,
   `sum_root_maximal_partial_sum_le_mellin_envelope`):
   expressing the logarithmic trapezoidal cutoff as a translated difference of two triangular
   kernels (`TriangularInversion`) gives exact Fourier inversion with an endpoint-independent
   integrable frequency envelope. Uniformly for `T ≥ 4`, `‖a_n‖ ≤ B` on `[1, T]`, `Qset ⊆ [1, Q]`
   (`1 ≤ Q ≤ T`), `0 < δ ≤ 1 / 2`, `1 ≤ V`, and modulus-dependent endpoints `t(q) ∈ [T / 4, T / 2]`,
   `∑_{q ∈ Qset} ‖∑_{1 ≤ n ≤ T, T / 4 < n ≤ t(q), q ∣ (T - n)} a_n‖`
   `≤ 2 log(2 / δ) sup_{v ∈ [-V, V]} G(v) + 2 B (δ T H_Q + #Qset + (T H_Q + #Qset) / (δ V))`.

3. **Multiplicative Schreier divisor refinement and short-Vaughan moment threshold**
   (`natMultiDivisorCount_mul_le`, `natMultiDivisorCount_sq_le`, `natMultiDivisorCount_six_sq_le`,
   `short_vaughan_sixth_moment_exponent_deficit`, `exists_moment_order_for_short_vaughan`):
   greedy Euclidean `gcd` row-and-column refinement constructs an explicit injection proving
   `τ_m(u) τ_n(u) ≤ τ_{m n}(u)` (and `τ_k(u)^2 ≤ τ_{k^2}(u)`, `τ_6(u)^2 ≤ τ_{36}(u)`) for all
   `u ≥ 1`, repairing the `k = 3` (`3/10 < 1/2`) short-Vaughan length gap at `ν = 1/10` via `k = 6`
   (`3/5 > 1/2`) and for every `ν > 0` via `k = ⌊1 / (2 ν)⌋₊ + 1`.
-/

namespace GaloisForLFunctions.Goldbach.Parity

open Finset Filter MeasureTheory Complex FourierTransform
open scoped BigOperators Classical Topology

noncomputable section
set_option autoImplicit false

/-! ## §1. Inside-vs-Outside Frequency Supremum Gap and Sharp-Step `L¹` Growth -/

/-- **Inside-vs-Outside Frequency Supremum Gap:**
for every nonempty finite modulus set `Qset` and bandwidth `V > 0`, there exist continuous
nonnegative frequency profiles `F : ℕ → ℝ → ℝ` supported in `[-V, V]` such that
`∑_{q ∈ Qset} sup_{v ∈ [-V, V]} F_q(v) = #Qset` whereas
`sup_{v ∈ [-V, V]} ∑_{q ∈ Qset} F_q(v) = 1`. -/
theorem exists_disjoint_tent_packets_sup_gap
    {Qset : Finset ℕ} (hQ : Qset.Nonempty) {V : ℝ} (hV : 0 < V) :
    ∃ F : ℕ → ℝ → ℝ,
      (∀ q ∈ Qset, Continuous (F q)) ∧
      (∀ q ∈ Qset, ∀ v : ℝ, 0 ≤ F q v) ∧
      (∀ q ∈ Qset, ∀ v : ℝ, v ∉ Set.Icc (-V) V → F q v = 0) ∧
      (∑ q ∈ Qset, sSup (F q '' Set.Icc (-V) V)) = (Qset.card : ℝ) ∧
      sSup ((fun v : ℝ => ∑ q ∈ Qset, F q v) '' Set.Icc (-V) V) = 1 := by
  let M : ℕ := Qset.card
  have hM_pos : 0 < M := Finset.card_pos.mpr hQ
  have hMR_pos : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr hM_pos
  let h : ℝ := V / (M : ℝ)
  have hh_pos : 0 < h := div_pos hV hMR_pos
  let e : {q : ℕ // q ∈ Qset} ≃ Fin M := Qset.equivFin
  let center : Fin M → ℝ := fun j => (((j.1 : ℝ) + 1 / 2) * h)
  let packet : Fin M → ℝ → ℝ := fun j v => max (1 - (2 / h) * |v - center j|) 0
  let F : ℕ → ℝ → ℝ := fun q v =>
    if hq : q ∈ Qset then packet (e ⟨q, hq⟩) v else 0
  have hpacket_cont : ∀ j : Fin M, Continuous (packet j) := fun j =>
    ((continuous_const.sub (continuous_const.mul (continuous_id.sub continuous_const).abs)).max
      continuous_const)
  have hpacket_nn : ∀ (j : Fin M) (v : ℝ), 0 ≤ packet j v := fun _ _ => le_max_right _ _
  have hpacket_le_one : ∀ (j : Fin M) (v : ℝ), packet j v ≤ 1 := by
    intro j v
    dsimp only [packet]
    refine max_le ?_ zero_le_one
    have : 0 ≤ (2 / h) * |v - center j| := mul_nonneg (by positivity) (abs_nonneg _)
    linarith
  have hpacket_zero_out : ∀ (j : Fin M) (v : ℝ),
      (v ≤ (j.1 : ℝ) * h ∨ ((j.1 : ℝ) + 1) * h ≤ v) → packet j v = 0 := by
    intro j v hout
    dsimp only [packet, center]
    refine max_eq_right ?_
    have habs : h / 2 ≤ |v - ((j.1 : ℝ) + 1 / 2) * h| := by
      rcases hout with hleft | hright
      · have hneg : v - ((j.1 : ℝ) + 1 / 2) * h ≤ -(h / 2) := by linarith
        rw [abs_of_nonpos (by linarith)]
        linarith
      · have hpos : h / 2 ≤ v - ((j.1 : ℝ) + 1 / 2) * h := by linarith
        rw [abs_of_nonneg (by linarith)]
        exact hpos
    have hmul : 1 ≤ (2 / h) * |v - ((j.1 : ℝ) + 1 / 2) * h| := by
      calc
        (1 : ℝ) = (2 / h) * (h / 2) := by field_simp [hh_pos.ne']
        _ ≤ (2 / h) * |v - ((j.1 : ℝ) + 1 / 2) * h| :=
          mul_le_mul_of_nonneg_left habs (by positivity)
    linarith
  have hcenter_mem : ∀ j : Fin M, center j ∈ Set.Icc (-V) V := by
    intro j
    dsimp only [center]
    have hj_lt : (j.1 : ℝ) + 1 ≤ (M : ℝ) := by exact_mod_cast (Nat.succ_le_of_lt j.2)
    have hj_nn : (0 : ℝ) ≤ (j.1 : ℝ) := Nat.cast_nonneg j.1
    have hmul_M : (M : ℝ) * h = V := mul_div_cancel₀ V hMR_pos.ne'
    refine ⟨?_, ?_⟩
    · have : 0 ≤ ((j.1 : ℝ) + 1 / 2) * h := by positivity
      linarith
    · calc
        ((j.1 : ℝ) + 1 / 2) * h ≤ ((j.1 : ℝ) + 1) * h :=
          mul_le_mul_of_nonneg_right (by linarith) hh_pos.le
        _ ≤ (M : ℝ) * h := mul_le_mul_of_nonneg_right hj_lt hh_pos.le
        _ = V := hmul_M
  have hpacket_center : ∀ j : Fin M, packet j (center j) = 1 := by
    intro j
    dsimp only [packet]
    simp
  refine ⟨F, ?_, ?_, ?_, ?_, ?_⟩
  · intro q hq
    have heq : F q = packet (e ⟨q, hq⟩) := by
      ext v; dsimp only [F]; rw [dif_pos hq]
    rw [heq]
    exact hpacket_cont _
  · intro q hq v
    dsimp only [F]; rw [dif_pos hq]; exact hpacket_nn _ _
  · intro q hq v hv
    dsimp only [F]; rw [dif_pos hq]
    let j := e ⟨q, hq⟩
    have hj_lt : (j.1 : ℝ) + 1 ≤ (M : ℝ) := by exact_mod_cast (Nat.succ_le_of_lt j.2)
    have hmul_M : (M : ℝ) * h = V := mul_div_cancel₀ V hMR_pos.ne'
    apply hpacket_zero_out j v
    by_cases hv_le : v ≤ (j.1 : ℝ) * h
    · exact Or.inl hv_le
    · push_neg at hv_le
      right
      have h0_le : 0 ≤ (j.1 : ℝ) * h := mul_nonneg (Nat.cast_nonneg _) hh_pos.le
      have hgt_V : V < v := by
        by_contra hle_V
        push_neg at hle_V
        exact hv ⟨by linarith, hle_V⟩
      calc
        ((j.1 : ℝ) + 1) * h ≤ (M : ℝ) * h := mul_le_mul_of_nonneg_right hj_lt hh_pos.le
        _ = V := hmul_M
        _ ≤ v := hgt_V.le
  · have hper_q : ∀ q ∈ Qset, sSup (F q '' Set.Icc (-V) V) = 1 := by
      intro q hq
      let j := e ⟨q, hq⟩
      have hFq : F q = packet j := by ext v; dsimp only [F]; rw [dif_pos hq]
      rw [hFq]
      apply le_antisymm
      · refine csSup_le ⟨packet j (center j), ⟨center j, hcenter_mem j, rfl⟩⟩ ?_
        rintro _ ⟨v, _, rfl⟩
        exact hpacket_le_one j v
      · refine le_csSup ⟨1, ?_⟩ ⟨center j, hcenter_mem j, hpacket_center j⟩
        rintro _ ⟨v, _, rfl⟩
        exact hpacket_le_one j v
    rw [Finset.sum_congr rfl hper_q, Finset.sum_const, nsmul_eq_mul, mul_one]
  · have hsum_eq : ∀ v : ℝ, (∑ q ∈ Qset, F q v) = ∑ j : Fin M, packet j v := by
      intro v
      have hattach : (∑ q ∈ Qset, F q v) = ∑ q : {q // q ∈ Qset}, packet (e q) v := by
        rw [← Finset.sum_attach Qset (fun q => F q v)]
        refine Finset.sum_congr rfl fun q _ => ?_
        dsimp only [F]
        rw [dif_pos q.2]
      rw [hattach]
      exact Equiv.sum_comp e (fun j => packet j v)
    have hsum_le_one : ∀ v : ℝ, (∑ q ∈ Qset, F q v) ≤ 1 := by
      intro v
      rw [hsum_eq v]
      by_cases hex : ∃ j : Fin M, packet j v ≠ 0
      · rcases hex with ⟨j₀, hj₀⟩
        have hv_in : (j₀.1 : ℝ) * h < v ∧ v < ((j₀.1 : ℝ) + 1) * h := by
          constructor
          · by_contra hle; push_neg at hle; exact hj₀ (hpacket_zero_out j₀ v (Or.inl hle))
          · by_contra hge; push_neg at hge; exact hj₀ (hpacket_zero_out j₀ v (Or.inr hge))
        have hother : ∀ j : Fin M, j ≠ j₀ → packet j v = 0 := by
          intro j hne
          have hne_val : j.1 ≠ j₀.1 := fun hval => hne (Fin.ext hval)
          apply hpacket_zero_out j v
          rcases lt_or_gt_of_ne hne_val with hlt | hgt
          · right
            have hle_nat : (j.1 : ℝ) + 1 ≤ (j₀.1 : ℝ) := by exact_mod_cast (Nat.succ_le_of_lt hlt)
            calc
              ((j.1 : ℝ) + 1) * h ≤ (j₀.1 : ℝ) * h :=
                mul_le_mul_of_nonneg_right hle_nat hh_pos.le
              _ ≤ v := hv_in.1.le
          · left
            have hle_nat : (j₀.1 : ℝ) + 1 ≤ (j.1 : ℝ) := by exact_mod_cast (Nat.succ_le_of_lt hgt)
            calc
              v ≤ ((j₀.1 : ℝ) + 1) * h := hv_in.2.le
              _ ≤ (j.1 : ℝ) * h := mul_le_mul_of_nonneg_right hle_nat hh_pos.le
        rw [Finset.sum_eq_single j₀ (fun j _ hne => hother j hne)
          (fun hnot => False.elim (hnot (Finset.mem_univ j₀)))]
        exact hpacket_le_one j₀ v
      · push_neg at hex
        rw [Finset.sum_eq_zero fun j _ => hex j]
        exact zero_le_one
    let j0 : Fin M := ⟨0, hM_pos⟩
    have hsum_at_j0 : (∑ q ∈ Qset, F q (center j0)) = 1 := by
      apply le_antisymm (hsum_le_one _)
      rw [hsum_eq (center j0)]
      have hle : packet j0 (center j0) ≤ ∑ j : Fin M, packet j (center j0) :=
        Finset.single_le_sum (fun j _ => hpacket_nn j _) (Finset.mem_univ j0)
      rwa [hpacket_center j0] at hle
    apply le_antisymm
    · refine csSup_le ⟨1, ⟨center j0, hcenter_mem j0, hsum_at_j0⟩⟩ ?_
      rintro _ ⟨v, _, rfl⟩
      exact hsum_le_one v
    · refine le_csSup ⟨1, ?_⟩ ⟨center j0, hcenter_mem j0, hsum_at_j0⟩
      rintro _ ⟨v, _, rfl⟩
      exact hsum_le_one v

private lemma norm_integral_cexp_step {A s v : ℝ} (hv : v ≠ 0) :
    ‖∫ y in A..s, Complex.exp (-((v * y : ℝ) : ℂ) * Complex.I)‖ =
      2 * |Real.sin ((s - A) * v / 2)| / |v| := by
  let α : ℂ := -((v : ℂ) * Complex.I)
  have hα_ne : α ≠ 0 :=
    neg_ne_zero.mpr (mul_ne_zero (Complex.ofReal_ne_zero.mpr hv) Complex.I_ne_zero)
  have hrew : ∀ y : ℝ, Complex.exp (-((v * y : ℝ) : ℂ) * Complex.I) =
      Complex.exp (α * (y : ℂ)) := by
    intro y
    dsimp only [α]
    congr 1
    push_cast
    ring
  simp_rw [hrew]
  let G : ℝ → ℂ := fun y => α⁻¹ * Complex.exp (α * (y : ℂ))
  have hderiv : ∀ y ∈ Set.uIcc A s, HasDerivAt G (Complex.exp (α * (y : ℂ))) y := by
    intro y _
    have hlin : HasDerivAt (fun t : ℝ => α * (t : ℂ)) α y := by
      simpa using (Complex.ofRealCLM.hasDerivAt (x := y)).const_mul α
    have hcomp := hlin.cexp.const_mul α⁻¹
    have hsimp : α⁻¹ * (Complex.exp (α * (y : ℂ)) * α) = Complex.exp (α * (y : ℂ)) := by
      rw [mul_comm (Complex.exp _) α, ← mul_assoc, inv_mul_cancel₀ hα_ne, one_mul]
    rwa [hsimp] at hcomp
  have hint : IntervalIntegrable (fun y : ℝ => Complex.exp (α * (y : ℂ))) volume A s :=
    (Complex.continuous_exp.comp (continuous_const.mul Complex.continuous_ofReal)).intervalIntegrable
      A s
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint]
  dsimp only [G]
  rw [← mul_sub, norm_mul, norm_inv]
  have hnorm_α : ‖α‖ = |v| := by
    dsimp only [α]
    rw [norm_neg, norm_mul, Complex.norm_real, Real.norm_eq_abs, Complex.norm_I, mul_one]
  rw [hnorm_α]
  let c : ℝ := (A + s) / 2
  let θ : ℝ := (s - A) * v / 2
  have hexp_diff :
      Complex.exp (α * (s : ℂ)) - Complex.exp (α * (A : ℂ)) =
        Complex.exp (-((c * v : ℝ) : ℂ) * Complex.I) *
          (-2 * Complex.I * (Real.sin θ : ℂ)) := by
    have hs_eq : α * (s : ℂ) = -((c * v : ℝ) : ℂ) * Complex.I + (-((θ : ℝ) : ℂ) * Complex.I) := by
      dsimp only [α, c, θ]; push_cast; ring
    have hA_eq : α * (A : ℂ) = -((c * v : ℝ) : ℂ) * Complex.I + (((θ : ℝ) : ℂ) * Complex.I) := by
      dsimp only [α, c, θ]; push_cast; ring
    rw [hs_eq, hA_eq, Complex.exp_add, Complex.exp_add, ← mul_sub]
    congr 1
    have h1 : Complex.exp (-((θ : ℝ) : ℂ) * Complex.I) =
        (Real.cos θ : ℂ) - (Real.sin θ : ℂ) * Complex.I := by
      have hn : -((θ : ℝ) : ℂ) * Complex.I = (((-θ : ℝ) : ℂ)) * Complex.I := by push_cast; ring
      rw [hn, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin,
        Real.cos_neg, Real.sin_neg, Complex.ofReal_neg]
      ring
    have h2 : Complex.exp (((θ : ℝ) : ℂ) * Complex.I) =
        (Real.cos θ : ℂ) + (Real.sin θ : ℂ) * Complex.I := by
      rw [Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
    rw [h1, h2]
    ring
  rw [hexp_diff, norm_mul]
  have hnorm_c : ‖Complex.exp (-((c * v : ℝ) : ℂ) * Complex.I)‖ = 1 := by
    have hn : -((c * v : ℝ) : ℂ) * Complex.I = (((-(c * v) : ℝ) : ℂ)) * Complex.I := by
      push_cast; ring
    rw [hn]
    exact Complex.norm_exp_ofReal_mul_I _
  have hnorm_sin : ‖-2 * Complex.I * (Real.sin θ : ℂ)‖ = 2 * |Real.sin θ| := by
    rw [norm_mul, norm_mul, norm_neg, Complex.norm_ofNat, Complex.norm_I, mul_one,
      Complex.norm_real, Real.norm_eq_abs]
  rw [hnorm_c, one_mul, hnorm_sin, inv_mul_eq_div]

private lemma half_le_abs_sin_shifted_quarter_arc {k : ℕ} {θ : ℝ}
    (h1 : ((k : ℝ) * Real.pi + Real.pi / 4) ≤ θ)
    (h2 : θ ≤ ((k : ℝ) * Real.pi + 3 * Real.pi / 4)) :
    (1 / 2 : ℝ) ≤ |Real.sin θ| := by
  let φ : ℝ := θ - (k : ℝ) * Real.pi
  have hθ : θ = φ + (k : ℝ) * Real.pi := by dsimp only [φ]; ring
  have hφ1 : Real.pi / 4 ≤ φ := by dsimp only [φ]; linarith
  have hφ2 : φ ≤ 3 * Real.pi / 4 := by dsimp only [φ]; linarith
  have habs_eq : |Real.sin θ| = |Real.sin φ| := by
    rw [hθ, Real.sin_add_nat_mul_pi, abs_mul]
    have hpow : |((-1 : ℝ) ^ k)| = 1 := by
      rw [abs_pow, abs_neg, abs_one, one_pow]
    rw [hpow, mul_one]
  rw [habs_eq]
  have hsqrt : (1 / 2 : ℝ) ≤ Real.sqrt 2 / 2 := by
    have hle : (1 : ℝ) ≤ Real.sqrt 2 := by
      rw [← Real.sqrt_one]
      exact Real.sqrt_le_sqrt (by norm_num)
    linarith
  have hsin_φ : Real.sqrt 2 / 2 ≤ Real.sin φ := by
    by_cases hhalf : φ ≤ Real.pi / 2
    · rw [← Real.sin_pi_div_four]
      exact Real.sin_le_sin_of_le_of_le_pi_div_two
        (by linarith [Real.pi_pos]) hhalf hφ1
    · push_neg at hhalf
      rw [← Real.sin_pi_sub φ, ← Real.sin_pi_div_four]
      exact Real.sin_le_sin_of_le_of_le_pi_div_two
        (by linarith [Real.pi_pos]) (by linarith) (by linarith)
  have hsin_nn : 0 ≤ Real.sin φ := le_trans (by positivity) hsin_φ
  rw [abs_of_nonneg hsin_nn]
  exact hsqrt.trans hsin_φ

/-- **Unsmoothed Sharp-Step Fourier `L¹` Growth:**
for `A < s` (`Δ = s - A > 0`) and every `K ≥ 1`, at bandwidth `V = 2π K / Δ`,
`∫_{-V}^V ‖∫_A^s exp(-i v y) dy‖ dv ≥ (1 / 2) ∑_{k = 1}^K 1 / k`. -/
theorem unsmoothed_step_fourier_l1_lower_bound
    {A s : ℝ} (hAs : A < s) {K : ℕ} (hK : 1 ≤ K) :
    let Δ := s - A
    let V := 2 * Real.pi * (K : ℝ) / Δ
    (1 / 2 : ℝ) * (∑ k ∈ Finset.Icc 1 K, 1 / (k : ℝ)) ≤
      ∫ v in (-V)..V, ‖∫ y in A..s, Complex.exp (-((v * y : ℝ) : ℂ) * Complex.I)‖ := by
  intro Δ V
  have hΔ : 0 < Δ := sub_pos.mpr hAs
  have hV_pos : 0 < V := by
    dsimp only [V]
    have : (0 : ℝ) < (K : ℝ) := by exact_mod_cast hK
    positivity
  let g : ℝ → ℝ := fun v =>
    ‖∫ y in A..s, Complex.exp (-((v * y : ℝ) : ℂ) * Complex.I)‖
  have hg_nn : ∀ v : ℝ, 0 ≤ g v := fun _ => norm_nonneg _
  have hg_cont : Continuous g := by
    have hpar : Continuous (fun p : ℝ × ℝ =>
        Complex.exp (-((p.1 * p.2 : ℝ) : ℂ) * Complex.I)) :=
      Complex.continuous_exp.comp
        ((Complex.continuous_ofReal.comp (continuous_fst.mul continuous_snd)).neg.mul
          continuous_const)
    exact continuous_norm.comp
      (intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' hpar A s)
  have h0_to_V :
      (∫ v in (0 : ℝ)..V, g v) ≤ ∫ v in (-V)..V, g v := by
    have hsplit := intervalIntegral.integral_add_adjacent_intervals
      (a := -V) (b := 0) (c := V)
      (hg_cont.intervalIntegrable (-V) 0) (hg_cont.intervalIntegrable 0 V)
    rw [← hsplit]
    have hleft_nn : 0 ≤ ∫ v in (-V)..(0 : ℝ), g v :=
      intervalIntegral.integral_nonneg (by linarith) (fun v _ => hg_nn v)
    linarith
  refine le_trans ?_ h0_to_V
  -- Induction across the K lobes `[2π (j - 1) / Δ, 2π j / Δ]`
  have hlobe : ∀ m : ℕ,
      (1 / 2 : ℝ) * (∑ k ∈ Finset.Icc 1 m, 1 / (k : ℝ)) ≤
        ∫ v in (0 : ℝ)..(2 * Real.pi * (m : ℝ) / Δ), g v := by
    intro m
    induction m with
    | zero => simp
    | succ j ih =>
      let L0 : ℝ := 2 * Real.pi * (j : ℝ) / Δ
      let L1 : ℝ := 2 * Real.pi * ((j + 1 : ℕ) : ℝ) / Δ
      have hsplit := intervalIntegral.integral_add_adjacent_intervals
        (a := 0) (b := L0) (c := L1)
        (hg_cont.intervalIntegrable 0 L0) (hg_cont.intervalIntegrable L0 L1)
      rw [Finset.sum_Icc_succ_top (Nat.succ_pos j), mul_add, ← hsplit]
      refine add_le_add ih ?_
      let a₁ : ℝ := (2 * (j : ℝ) * Real.pi + Real.pi / 2) / Δ
      let b₁ : ℝ := (2 * (j : ℝ) * Real.pi + 3 * Real.pi / 2) / Δ
      have hpi : 0 < Real.pi := Real.pi_pos
      have hL0_a1 : L0 ≤ a₁ := by
        dsimp only [L0, a₁]
        exact div_le_div_of_nonneg_right (by linarith) hΔ.le
      have ha1_b1 : a₁ ≤ b₁ := by
        dsimp only [a₁, b₁]
        exact div_le_div_of_nonneg_right (by linarith) hΔ.le
      have hb1_L1 : b₁ ≤ L1 := by
        dsimp only [b₁, L1]
        push_cast
        exact div_le_div_of_nonneg_right (by linarith) hΔ.le
      have hsub_int : (∫ v in a₁..b₁, g v) ≤ ∫ v in L0..L1, g v := by
        have hs1 := intervalIntegral.integral_add_adjacent_intervals
          (hg_cont.intervalIntegrable L0 a₁) (hg_cont.intervalIntegrable a₁ b₁)
        have hs2 := intervalIntegral.integral_add_adjacent_intervals
          (hg_cont.intervalIntegrable L0 b₁) (hg_cont.intervalIntegrable b₁ L1)
        rw [← hs2, ← hs1]
        have hnn1 : 0 ≤ ∫ v in L0..a₁, g v :=
          intervalIntegral.integral_nonneg hL0_a1 (fun v _ => hg_nn v)
        have hnn2 : 0 ≤ ∫ v in b₁..L1, g v :=
          intervalIntegral.integral_nonneg hb1_L1 (fun v _ => hg_nn v)
        linarith
      refine le_trans ?_ hsub_int
      have hj1_pos : (0 : ℝ) < ((j + 1 : ℕ) : ℝ) := by positivity
      have hconst_le : ∀ v ∈ Set.Icc a₁ b₁,
          Δ / (2 * Real.pi * ((j + 1 : ℕ) : ℝ)) ≤ g v := by
        intro v hv
        have ha1_pos : 0 < a₁ := by
          dsimp only [a₁]
          have : (0 : ℝ) ≤ (j : ℝ) := Nat.cast_nonneg j
          positivity
        have hv_pos : 0 < v := lt_of_lt_of_le ha1_pos hv.1
        dsimp only [g]
        rw [norm_integral_cexp_step hv_pos.ne', abs_of_pos hv_pos]
        have hθ1 : ((j : ℝ) * Real.pi + Real.pi / 4) ≤ Δ * v / 2 := by
          have hmul : 2 * (j : ℝ) * Real.pi + Real.pi / 2 ≤ Δ * v := by
            have := (div_le_iff₀ hΔ).mp hv.1
            linarith
          linarith
        have hθ2 : Δ * v / 2 ≤ ((j : ℝ) * Real.pi + 3 * Real.pi / 4) := by
          have hmul : Δ * v ≤ 2 * (j : ℝ) * Real.pi + 3 * Real.pi / 2 := by
            have := (le_div_iff₀ hΔ).mp hv.2
            linarith
          linarith
        have hsin_ge : (1 / 2 : ℝ) ≤ |Real.sin (Δ * v / 2)| :=
          half_le_abs_sin_shifted_quarter_arc hθ1 hθ2
        have hv_le_L1 : v ≤ L1 := hv.2.trans hb1_L1
        have hL1_pos : 0 < L1 := lt_of_lt_of_le hv_pos hv_le_L1
        calc
          Δ / (2 * Real.pi * ((j + 1 : ℕ) : ℝ))
            = 1 / L1 := by
                dsimp only [L1]
                rw [one_div_div]
          _ ≤ 1 / v := one_div_le_one_div_of_le hv_pos hv_le_L1
          _ = (2 * (1 / 2 : ℝ)) / v := by ring
          _ ≤ (2 * |Real.sin (Δ * v / 2)|) / v :=
              div_le_div_of_nonneg_right (by linarith) hv_pos.le
      have hint_const :
          (∫ _v in a₁..b₁, Δ / (2 * Real.pi * ((j + 1 : ℕ) : ℝ))) ≤ ∫ v in a₁..b₁, g v :=
        intervalIntegral.integral_mono_on ha1_b1 intervalIntegrable_const
          (hg_cont.intervalIntegrable a₁ b₁) hconst_le
      rw [intervalIntegral.integral_const, smul_eq_mul] at hint_const
      have hlen : b₁ - a₁ = Real.pi / Δ := by
        dsimp only [a₁, b₁]; field_simp [hΔ.ne']; ring
      rw [hlen] at hint_const
      have hval : (Real.pi / Δ) * (Δ / (2 * Real.pi * ((j + 1 : ℕ) : ℝ))) =
          (1 / 2 : ℝ) * (1 / ((j + 1 : ℕ) : ℝ)) := by
        field_simp [hΔ.ne', hpi.ne', hj1_pos.ne']
      linarith [hint_const, hval]
  exact hlobe K

/-! ## §2. Trapezoidal Logarithmic Cutoff, Exact Fourier Inversion, and Mellin Transfer `(M)` -/

/-- Piecewise-linear trapezoidal indicator cutoff for `(A, s]` with transition half-width `η > 0`,
represented as a translated difference of two triangular kernels `tri`. -/
def trapezoidStep (A s η x : ℝ) : ℝ :=
  let c := (A + s) / 2
  let h := (s - A) / 2
  (RHTower.Sieve.tri (h + η) (x - c) - RHTower.Sieve.tri |h - η| (x - c)) / (2 * η)

/-- Complex-valued trapezoidal cutoff for Fourier inversion. -/
def trapezoidStepC (A s η : ℝ) : ℝ → ℂ :=
  fun x => ((trapezoidStep A s η x : ℝ) : ℂ)

private lemma trapezoidStep_nonneg_and_le_one {A s η : ℝ} (hAs : A ≤ s) (hη : 0 < η) (x : ℝ) :
    0 ≤ trapezoidStep A s η x ∧ trapezoidStep A s η x ≤ 1 := by
  unfold trapezoidStep RHTower.Sieve.tri
  dsimp only
  let c := (A + s) / 2
  let h := (s - A) / 2
  let u := |x - c|
  have hh : 0 ≤ h := by dsimp only [h]; linarith
  have habs_le : |h - η| ≤ h + η := by
    rcases le_or_gt η h with h1 | h1
    · rw [abs_of_nonneg (by linarith)]; linarith
    · rw [abs_of_neg (by linarith)]; linarith
  have hdiff_nn : 0 ≤ max (h + η - u) 0 - max (|h - η| - u) 0 := by
    have : max (|h - η| - u) 0 ≤ max (h + η - u) 0 :=
      max_le_max (by linarith) le_rfl
    linarith
  have hdiff_le : max (h + η - u) 0 - max (|h - η| - u) 0 ≤ 2 * η := by
    by_cases hpos : 0 ≤ h + η - u
    · rw [max_eq_left hpos]
      have h1 : h - η ≤ |h - η| := le_abs_self (h - η)
      have h2 : h - η - u ≤ max (|h - η| - u) 0 :=
        (sub_le_sub_right h1 u).trans (le_max_left _ _)
      linarith
    · push_neg at hpos
      rw [max_eq_right hpos.le]
      have : 0 ≤ max (|h - η| - u) 0 := le_max_right _ _
      linarith
  exact ⟨div_nonneg hdiff_nn (by positivity),
    (div_le_one (by positivity : (0 : ℝ) < 2 * η)).mpr hdiff_le⟩

private lemma trapezoidStep_eq_zero_of_outside {A s η x : ℝ} (hAs : A ≤ s) (hη : 0 < η)
    (hx : x ≤ A - η ∨ s + η ≤ x) :
    trapezoidStep A s η x = 0 := by
  unfold trapezoidStep
  dsimp only
  let c := (A + s) / 2
  let h := (s - A) / 2
  have hh : 0 ≤ h := by dsimp only [h]; linarith
  have hu : h + η ≤ |x - c| := by
    rcases hx with hleft | hright
    · have : x - c ≤ -(h + η) := by dsimp only [c, h]; linarith
      rw [abs_of_nonpos (by linarith)]; linarith
    · have : h + η ≤ x - c := by dsimp only [c, h]; linarith
      rw [abs_of_nonneg (by linarith)]; exact this
  have habs_le : |h - η| ≤ h + η := by
    rcases le_or_gt η h with h1 | h1
    · rw [abs_of_nonneg (by linarith)]; linarith
    · rw [abs_of_neg (by linarith)]; linarith
  rw [RHTower.Sieve.tri_eq_zero hu, RHTower.Sieve.tri_eq_zero (habs_le.trans hu), sub_self,
    zero_div]

private lemma trapezoidStep_eq_one_of_interior {A s η x : ℝ} (hη : 0 < η)
    (hx1 : A + η ≤ x) (hx2 : x ≤ s - η) :
    trapezoidStep A s η x = 1 := by
  unfold trapezoidStep
  dsimp only
  let c := (A + s) / 2
  let h := (s - A) / 2
  have hη_le_h : η ≤ h := by dsimp only [h]; linarith
  have hu : |x - c| ≤ h - η := by
    rw [abs_le]
    dsimp only [c, h]
    exact ⟨by linarith, by linarith⟩
  have habs_eq : |h - η| = h - η := abs_of_nonneg (by linarith)
  rw [habs_eq, RHTower.Sieve.tri_eq_sub (hu.trans (by linarith)), RHTower.Sieve.tri_eq_sub hu]
  field_simp [hη.ne']
  ring

private lemma abs_trapezoidStep_sub_indicator_le {A s η : ℝ} (hAs : A ≤ s) (hη : 0 < η) (x : ℝ) :
    |trapezoidStep A s η x - (if A < x ∧ x ≤ s then (1 : ℝ) else 0)| ≤
      (if A - η ≤ x ∧ x ≤ A + η then (1 : ℝ) else 0) +
        (if s - η ≤ x ∧ x ≤ s + η then (1 : ℝ) else 0) := by
  have h01 := trapezoidStep_nonneg_and_le_one hAs hη x
  have habs_le_one : |trapezoidStep A s η x - (if A < x ∧ x ≤ s then (1 : ℝ) else 0)| ≤ 1 := by
    rw [abs_le]
    split_ifs <;> exact ⟨by linarith [h01.1, h01.2], by linarith [h01.1, h01.2]⟩
  by_cases hA : A - η ≤ x ∧ x ≤ A + η
  · rw [if_pos hA]
    have : 0 ≤ (if s - η ≤ x ∧ x ≤ s + η then (1 : ℝ) else 0) := by split_ifs <;> norm_num
    linarith
  · rw [if_neg hA, zero_add]
    by_cases hs : s - η ≤ x ∧ x ≤ s + η
    · rw [if_pos hs]; exact habs_le_one
    · rw [if_neg hs]
      by_cases hleft : x < A - η
      · have hnot : ¬ (A < x ∧ x ≤ s) := fun h => by linarith
        rw [if_neg hnot, trapezoidStep_eq_zero_of_outside hAs hη (Or.inl hleft.le),
          sub_self, abs_zero]
      · push_neg at hleft
        have hgtA : A + η < x := by
          by_contra hle; push_neg at hle; exact hA ⟨hleft, hle⟩
        by_cases hright : s + η < x
        · have hnot : ¬ (A < x ∧ x ≤ s) := fun h => by linarith
          rw [if_neg hnot, trapezoidStep_eq_zero_of_outside hAs hη (Or.inr hright.le),
            sub_self, abs_zero]
        · push_neg at hright
          have hlts : x < s - η := by
            by_contra hge; push_neg at hge; exact hs ⟨hge, hright⟩
          have hin : A < x ∧ x ≤ s := ⟨by linarith, by linarith⟩
          rw [if_pos hin, trapezoidStep_eq_one_of_interior hη hgtA.le hlts.le,
            sub_self, abs_zero]

private lemma fourier_apply_cexp (f : ℝ → ℂ) (w : ℝ) :
    𝓕 f w = ∫ x : ℝ, Complex.exp (-((2 * Real.pi * x * w : ℝ) : ℂ) * Complex.I) * f x := by
  rw [Real.fourier_real_eq_integral_exp_smul]
  refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
  simp only [smul_eq_mul]
  congr 2
  push_cast
  ring

private lemma fourierInv_apply_cexp (f : ℝ → ℂ) (x : ℝ) :
    𝓕⁻ f x = ∫ w : ℝ, Complex.exp (((2 * Real.pi * w * x : ℝ) : ℂ) * Complex.I) * f w := by
  rw [Real.fourierInv_eq']
  refine integral_congr_ae (Filter.Eventually.of_forall fun w => ?_)
  simp only [smul_eq_mul, RCLike.inner_apply, conj_trivial]
  congr 3
  ring_nf

private def shiftTriC (R c : ℝ) : ℝ → ℂ :=
  fun x => RHTower.Sieve.triC R (x - c)

private lemma continuous_shiftTriC (R c : ℝ) : Continuous (shiftTriC R c) :=
  (RHTower.Sieve.continuous_triC R).comp (continuous_id.sub continuous_const)

private lemma integrable_shiftTriC {R : ℝ} (hR : 0 ≤ R) (c : ℝ) :
    Integrable (shiftTriC R c) :=
  (RHTower.Sieve.integrable_triC hR).comp_sub_right c

private lemma fourier_shiftTriC (R c w : ℝ) :
    𝓕 (shiftTriC R c) w =
      Complex.exp (-((2 * Real.pi * c * w : ℝ) : ℂ) * Complex.I) *
        𝓕 (RHTower.Sieve.triC R) w := by
  rw [fourier_apply_cexp, fourier_apply_cexp, ← MeasureTheory.integral_const_mul]
  have hsub := MeasureTheory.integral_sub_right_eq_self
    (fun u : ℝ =>
      Complex.exp (-((2 * Real.pi * (u + c) * w : ℝ) : ℂ) * Complex.I) *
        RHTower.Sieve.triC R u) c
  have hcongr :
      (∫ x : ℝ, Complex.exp (-((2 * Real.pi * x * w : ℝ) : ℂ) * Complex.I) * shiftTriC R c x) =
        ∫ x : ℝ,
          Complex.exp (-((2 * Real.pi * (x - c + c) * w : ℝ) : ℂ) * Complex.I) *
            RHTower.Sieve.triC R (x - c) := by
    refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
    dsimp only [shiftTriC]
    rw [sub_add_cancel]
  rw [hcongr, hsub]
  refine integral_congr_ae (Filter.Eventually.of_forall fun u => ?_)
  rw [← mul_assoc]
  congr 1
  rw [← Complex.exp_add]
  congr 1
  push_cast
  ring

private lemma fourier_triC_closed_form {R : ℝ} (hR : 0 ≤ R) {w : ℝ} (hw : w ≠ 0) :
    𝓕 (RHTower.Sieve.triC R) w =
      (((2 - 2 * Real.cos (2 * Real.pi * R * w)) / (2 * Real.pi * w) ^ (2 : ℕ) : ℝ) : ℂ) := by
  rcases eq_or_lt_of_le hR with rfl | hR_pos
  · have hzero : RHTower.Sieve.triC 0 = 0 := by
      ext x
      unfold RHTower.Sieve.triC RHTower.Sieve.tri
      simp [abs_nonneg x]
    rw [hzero, fourier_apply_cexp]
    simp
  · rw [RHTower.Sieve.fourier_triC hR_pos w]
    let L : ℝ := -(2 * Real.pi * w)
    have hL0 : L ≠ 0 :=
      neg_ne_zero.mpr (mul_ne_zero (mul_pos zero_lt_two Real.pi_pos).ne' hw)
    change (R : ℂ) * RHTower.Sieve.fejerWeightAt R L = _
    rw [RHTower.Sieve.fejerWeightAt, RHTower.Sieve.integral_fejer_symm_real L hL0 hR_pos]
    have hcos : Real.cos (R * L) = Real.cos (2 * Real.pi * R * w) := by
      dsimp only [L]
      rw [show R * -(2 * Real.pi * w) = -(2 * Real.pi * R * w) by ring, Real.cos_neg]
    have hL2 : L ^ (2 : ℕ) = (2 * Real.pi * w) ^ (2 : ℕ) := by dsimp only [L]; ring
    rw [hcos, hL2]
    have hRC : (R : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hR_pos.ne'
    push_cast
    field_simp [hRC]

private lemma integrable_fourier_shiftTriC {R : ℝ} (hR : 0 ≤ R) (c : ℝ) :
    Integrable (𝓕 (shiftTriC R c)) := by
  have hcont : Continuous (𝓕 (shiftTriC R c)) :=
    VectorFourier.fourierIntegral_continuous Real.continuous_fourierChar
      (L := (innerSL ℝ (E := ℝ)).toLinearMap₁₂) (by fun_prop) (integrable_shiftTriC hR c)
  rcases eq_or_lt_of_le hR with rfl | hR_pos
  · have hzero : 𝓕 (shiftTriC 0 c) = 0 := by
      ext w
      rw [fourier_shiftTriC 0 c w]
      have h0 : RHTower.Sieve.triC 0 = 0 := by
        ext x; unfold RHTower.Sieve.triC RHTower.Sieve.tri; simp [abs_nonneg x]
      rw [h0, fourier_apply_cexp]
      simp
    rw [hzero]
    exact integrable_zero _ _ _
  · refine (RHTower.Sieve.integrable_fourier_triC hR_pos).mono hcont.aestronglyMeasurable
      (Filter.Eventually.of_forall fun w => ?_)
    rw [fourier_shiftTriC R c w, norm_mul]
    have hexp : ‖Complex.exp (-((2 * Real.pi * c * w : ℝ) : ℂ) * Complex.I)‖ = 1 := by
      have hn : -((2 * Real.pi * c * w : ℝ) : ℂ) * Complex.I =
          (((-(2 * Real.pi * c * w) : ℝ) : ℂ)) * Complex.I := by push_cast; ring
      rw [hn]
      exact Complex.norm_exp_ofReal_mul_I _
    rw [hexp, one_mul]

private lemma continuous_trapezoidStepC (A s η : ℝ) : Continuous (trapezoidStepC A s η) := by
  unfold trapezoidStepC trapezoidStep
  refine Complex.continuous_ofReal.comp ?_
  exact (((RHTower.Sieve.continuous_tri _).comp (continuous_id.sub continuous_const)).sub
    ((RHTower.Sieve.continuous_tri _).comp (continuous_id.sub continuous_const))).div_const _

private lemma integrable_trapezoidStepC {A s η : ℝ} (hAs : A ≤ s) (hη : 0 < η) :
    Integrable (trapezoidStepC A s η) := by
  let c := (A + s) / 2
  let h := (s - A) / 2
  have hh : 0 ≤ h := by dsimp only [h]; linarith
  have heq : trapezoidStepC A s η =
      fun x => (((2 * η : ℝ) : ℂ))⁻¹ * (shiftTriC (h + η) c x - shiftTriC |h - η| c x) := by
    ext x
    unfold trapezoidStepC trapezoidStep shiftTriC RHTower.Sieve.triC
    dsimp only [c, h]
    push_cast
    ring
  rw [heq]
  exact ((integrable_shiftTriC (by linarith) c).sub
    (integrable_shiftTriC (abs_nonneg _) c)).const_mul _

private lemma fourier_trapezoidStepC_eq {A s η : ℝ} (hAs : A ≤ s) (hη : 0 < η) (w : ℝ) :
    let c := (A + s) / 2
    let h := (s - A) / 2
    𝓕 (trapezoidStepC A s η) w =
      (((2 * η : ℝ) : ℂ))⁻¹ *
        (𝓕 (shiftTriC (h + η) c) w - 𝓕 (shiftTriC |h - η| c) w) := by
  intro c h
  have hh : 0 ≤ h := by dsimp only [h]; linarith
  have hint1 : Integrable (fun x : ℝ =>
      Complex.exp (-((2 * Real.pi * x * w : ℝ) : ℂ) * Complex.I) * shiftTriC (h + η) c x) := by
    refine (integrable_shiftTriC (by linarith) c).mono' ?_ (Filter.Eventually.of_forall fun x => ?_)
    · exact ((Complex.continuous_exp.comp
        ((Complex.continuous_ofReal.comp
          ((continuous_const.mul continuous_id).mul continuous_const)).neg.mul
          continuous_const)).mul (continuous_shiftTriC _ _)).aestronglyMeasurable
    · rw [norm_mul]
      have hn : -((2 * Real.pi * x * w : ℝ) : ℂ) * Complex.I =
          (((-(2 * Real.pi * x * w) : ℝ) : ℂ)) * Complex.I := by push_cast; ring
      rw [hn, Complex.norm_exp_ofReal_mul_I, one_mul]
  have hint2 : Integrable (fun x : ℝ =>
      Complex.exp (-((2 * Real.pi * x * w : ℝ) : ℂ) * Complex.I) * shiftTriC |h - η| c x) := by
    refine (integrable_shiftTriC (abs_nonneg _) c).mono' ?_ (Filter.Eventually.of_forall fun x => ?_)
    · exact ((Complex.continuous_exp.comp
        ((Complex.continuous_ofReal.comp
          ((continuous_const.mul continuous_id).mul continuous_const)).neg.mul
          continuous_const)).mul (continuous_shiftTriC _ _)).aestronglyMeasurable
    · rw [norm_mul]
      have hn : -((2 * Real.pi * x * w : ℝ) : ℂ) * Complex.I =
          (((-(2 * Real.pi * x * w) : ℝ) : ℂ)) * Complex.I := by push_cast; ring
      rw [hn, Complex.norm_exp_ofReal_mul_I, one_mul]
  rw [fourier_apply_cexp, fourier_apply_cexp, fourier_apply_cexp,
    ← MeasureTheory.integral_sub hint1 hint2, ← MeasureTheory.integral_const_mul]
  refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
  unfold trapezoidStepC trapezoidStep shiftTriC RHTower.Sieve.triC
  dsimp only [c, h]
  push_cast
  ring

private lemma integrable_fourier_trapezoidStepC {A s η : ℝ} (hAs : A ≤ s) (hη : 0 < η) :
    Integrable (𝓕 (trapezoidStepC A s η)) := by
  have heq : 𝓕 (trapezoidStepC A s η) =
      fun w =>
        (((2 * η : ℝ) : ℂ))⁻¹ *
          (𝓕 (shiftTriC ((s - A) / 2 + η) ((A + s) / 2)) w -
            𝓕 (shiftTriC |(s - A) / 2 - η| ((A + s) / 2)) w) := by
    ext w
    exact fourier_trapezoidStepC_eq hAs hη w
  rw [heq]
  have hh : 0 ≤ (s - A) / 2 := by linarith
  exact ((integrable_fourier_shiftTriC (by linarith) _).sub
    (integrable_fourier_shiftTriC (abs_nonneg _) _)).const_mul _

/-- **Exact Fourier Inversion for the Trapezoidal Logarithmic Cutoff:**
for all `A ≤ s`, `η > 0`, and `x ∈ ℝ`,
`(trapezoidStep A s η x : ℂ) = ∫ w : ℝ, exp(2π i w x) 𝓕(trapezoidStepC A s η)(w)`. -/
theorem trapezoidStep_fourierInv_eq {A s η : ℝ} (hAs : A ≤ s) (hη : 0 < η) (x : ℝ) :
    ((trapezoidStep A s η x : ℝ) : ℂ) =
      ∫ w : ℝ, Complex.exp (((2 * Real.pi * w * x : ℝ) : ℂ) * Complex.I) *
        𝓕 (trapezoidStepC A s η) w := by
  have hinv : 𝓕⁻ (𝓕 (trapezoidStepC A s η)) = trapezoidStepC A s η :=
    (continuous_trapezoidStepC A s η).fourierInv_fourier_eq
      (integrable_trapezoidStepC hAs hη) (integrable_fourier_trapezoidStepC hAs hη)
  have hx := congrFun hinv x
  rw [fourierInv_apply_cexp] at hx
  exact hx.symm

/-- **Uniform Endpoint-Independent Frequency Envelope Bounds:**
for `A ≤ s ≤ A + 1` and `η = δ / 2` (`δ > 0`), `‖𝓕(trapezoidStepC A s η)(w)‖` is bounded
simultaneously by `1`, and for `w ≠ 0` by `1 / (π |w|)` and by `1 / (π^2 δ w^2)`. -/
theorem norm_fourier_trapezoidStep_le {A s δ : ℝ}
    (hAs : A ≤ s) (hs1 : s ≤ A + 1) (hδ : 0 < δ) :
    let η := δ / 2
    (∀ w : ℝ, ‖𝓕 (trapezoidStepC A s η) w‖ ≤ 1) ∧
    (∀ w : ℝ, w ≠ 0 → ‖𝓕 (trapezoidStepC A s η) w‖ ≤ 1 / (Real.pi * |w|)) ∧
    (∀ w : ℝ, w ≠ 0 → ‖𝓕 (trapezoidStepC A s η) w‖ ≤ 1 / (Real.pi ^ 2 * δ * w ^ 2)) := by
  intro η
  have hη : 0 < η := by dsimp only [η]; positivity
  let c := (A + s) / 2
  let h := (s - A) / 2
  have hh0 : 0 ≤ h := by dsimp only [h]; linarith
  have hh_half : 2 * h ≤ 1 := by dsimp only [h]; linarith
  have hclosed_ne : ∀ w : ℝ, w ≠ 0 →
      ‖𝓕 (trapezoidStepC A s η) w‖ =
        2 * |Real.sin (2 * Real.pi * h * w)| * |Real.sin (2 * Real.pi * η * w)| /
          (η * (2 * Real.pi * w) ^ 2) := by
    intro w hw
    rw [fourier_trapezoidStepC_eq hAs hη w]
    dsimp only
    rw [fourier_shiftTriC (h + η) c w, fourier_shiftTriC |h - η| c w, ← mul_sub,
      fourier_triC_closed_form (by linarith) hw,
      fourier_triC_closed_form (abs_nonneg _) hw]
    have hcos_abs : Real.cos (2 * Real.pi * |h - η| * w) =
        Real.cos (2 * Real.pi * h * w - 2 * Real.pi * η * w) := by
      rcases le_or_gt η h with hle | hgt
      · rw [abs_of_nonneg (by linarith)]
        congr 1; ring
      · rw [abs_of_neg (by linarith),
          show 2 * Real.pi * -(h - η) * w = -(2 * Real.pi * h * w - 2 * Real.pi * η * w) by ring,
          Real.cos_neg]
    have hcos_sum : Real.cos (2 * Real.pi * (h + η) * w) =
        Real.cos (2 * Real.pi * h * w + 2 * Real.pi * η * w) := by
      congr 1; ring
    have htrig :
        (2 - 2 * Real.cos (2 * Real.pi * (h + η) * w)) -
            (2 - 2 * Real.cos (2 * Real.pi * |h - η| * w)) =
          4 * Real.sin (2 * Real.pi * h * w) * Real.sin (2 * Real.pi * η * w) := by
      rw [hcos_sum, hcos_abs, Real.cos_add, Real.cos_sub]
      ring
    have hexp1 : ‖Complex.exp (-((2 * Real.pi * c * w : ℝ) : ℂ) * Complex.I)‖ = 1 := by
      have hn : -((2 * Real.pi * c * w : ℝ) : ℂ) * Complex.I =
          (((-(2 * Real.pi * c * w) : ℝ) : ℂ)) * Complex.I := by push_cast; ring
      rw [hn]
      exact Complex.norm_exp_ofReal_mul_I _
    have hsub_cast :
        (((2 - 2 * Real.cos (2 * Real.pi * (h + η) * w)) / (2 * Real.pi * w) ^ (2 : ℕ) : ℝ) : ℂ) -
          (((2 - 2 * Real.cos (2 * Real.pi * |h - η| * w)) / (2 * Real.pi * w) ^ (2 : ℕ) : ℝ) : ℂ) =
        (((4 * Real.sin (2 * Real.pi * h * w) * Real.sin (2 * Real.pi * η * w)) /
          (2 * Real.pi * w) ^ (2 : ℕ) : ℝ) : ℂ) := by
      push_cast [← sub_div, htrig]
      ring
    rw [hsub_cast, ← mul_assoc, norm_mul, norm_mul, hexp1, mul_one, norm_inv,
      Complex.norm_real, Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs,
      abs_of_pos (by positivity : (0 : ℝ) < 2 * η), abs_div,
      abs_of_pos (by positivity : (0 : ℝ) < (2 * Real.pi * w) ^ (2 : ℕ)),
      abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 4)]
    have hden_ne : (2 * Real.pi * w) ^ 2 ≠ 0 :=
      pow_ne_zero 2 (mul_ne_zero (mul_pos zero_lt_two Real.pi_pos).ne' hw)
    field_simp [hη.ne', hden_ne]
  refine ⟨?_, ?_, ?_⟩
  · intro w
    rcases eq_or_ne w 0 with rfl | hw
    · -- At `w = 0`, prove by continuity from `w → 0` or direct evaluation via `fejerWeightAt_zero`
      rw [fourier_trapezoidStepC_eq hAs hη 0]
      dsimp only
      rw [fourier_shiftTriC (h + η) c 0, fourier_shiftTriC |h - η| c 0]
      have htri_zero : ∀ {R : ℝ}, 0 ≤ R → 𝓕 (RHTower.Sieve.triC R) 0 = ((R ^ 2 : ℝ) : ℂ) := by
        intro R hR
        rcases eq_or_lt_of_le hR with rfl | hRp
        · have h0 : RHTower.Sieve.triC 0 = 0 := by
            ext x; unfold RHTower.Sieve.triC RHTower.Sieve.tri; simp [abs_nonneg x]
          rw [h0, fourier_apply_cexp]; simp
        · rw [RHTower.Sieve.fourier_triC hRp 0, mul_zero, neg_zero,
            RHTower.Sieve.fejerWeightAt_zero hRp]
          push_cast; ring
      rw [htri_zero (by linarith), htri_zero (abs_nonneg _)]
      have h0exp : Complex.exp (-((2 * Real.pi * c * 0 : ℝ) : ℂ) * Complex.I) = 1 := by simp
      rw [h0exp, one_mul, one_mul]
      have hval :
          (((2 * η : ℝ) : ℂ))⁻¹ * ((((h + η) ^ 2 : ℝ) : ℂ) - (((|h - η| ^ 2 : ℝ) : ℂ))) =
            ((2 * h : ℝ) : ℂ) := by
        rw [sq_abs]
        have hηC : ((2 * η : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (by positivity)
        push_cast
        field_simp [hηC]
        ring
      rw [hval, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
      exact hh_half
    · rw [hclosed_ne w hw]
      have h1 : |Real.sin (2 * Real.pi * h * w)| ≤ |2 * Real.pi * h * w| := Real.abs_sin_le_abs _
      have h2 : |Real.sin (2 * Real.pi * η * w)| ≤ |2 * Real.pi * η * w| := Real.abs_sin_le_abs _
      have hpi : 0 < Real.pi := Real.pi_pos
      have habs1 : |2 * Real.pi * h * w| = 2 * Real.pi * h * |w| := by
        rw [abs_mul, abs_mul, abs_mul, abs_of_pos zero_lt_two, abs_of_pos hpi, abs_of_nonneg hh0]
      have habs2 : |2 * Real.pi * η * w| = 2 * Real.pi * η * |w| := by
        rw [abs_mul, abs_mul, abs_mul, abs_of_pos zero_lt_two, abs_of_pos hpi, abs_of_pos hη]
      rw [habs1] at h1
      rw [habs2] at h2
      have hden_pos : 0 < η * (2 * Real.pi * w) ^ 2 := by
        have hw2 : 0 < w ^ 2 := sq_pos_of_ne_zero hw
        positivity
      rw [div_le_one hden_pos]
      have hprod :
          2 * |Real.sin (2 * Real.pi * h * w)| * |Real.sin (2 * Real.pi * η * w)| ≤
            2 * (2 * Real.pi * h * |w|) * (2 * Real.pi * η * |w|) := by
        have hm := mul_le_mul h1 h2 (abs_nonneg _) (by positivity)
        linarith
      have hid : 2 * (2 * Real.pi * h * |w|) * (2 * Real.pi * η * |w|) =
          (2 * h) * (η * (2 * Real.pi * w) ^ 2) := by
        have hsq : |w| * |w| = w ^ 2 := by rw [← sq, sq_abs]
        calc
          2 * (2 * Real.pi * h * |w|) * (2 * Real.pi * η * |w|)
            = (2 * h) * η * (4 * Real.pi ^ 2) * (|w| * |w|) := by ring
          _ = (2 * h) * η * (4 * Real.pi ^ 2) * w ^ 2 := by rw [hsq]
          _ = (2 * h) * (η * (2 * Real.pi * w) ^ 2) := by ring
      calc
        2 * |Real.sin (2 * Real.pi * h * w)| * |Real.sin (2 * Real.pi * η * w)|
          ≤ (2 * h) * (η * (2 * Real.pi * w) ^ 2) := by rwa [hid] at hprod
        _ ≤ 1 * (η * (2 * Real.pi * w) ^ 2) :=
            mul_le_mul_of_nonneg_right hh_half hden_pos.le
        _ = η * (2 * Real.pi * w) ^ 2 := one_mul _
  · intro w hw
    rw [hclosed_ne w hw]
    have h1 : |Real.sin (2 * Real.pi * h * w)| ≤ 1 := Real.abs_sin_le_one _
    have h2 : |Real.sin (2 * Real.pi * η * w)| ≤ 2 * Real.pi * η * |w| := by
      refine (Real.abs_sin_le_abs _).trans ?_
      rw [abs_mul, abs_mul, abs_mul, abs_of_pos zero_lt_two, abs_of_pos Real.pi_pos,
        abs_of_pos hη]
    have hw_abs : 0 < |w| := abs_pos.mpr hw
    have hden_pos : 0 < η * (2 * Real.pi * w) ^ 2 := by
      have : 0 < w ^ 2 := sq_pos_of_ne_zero hw
      positivity
    calc
      2 * |Real.sin (2 * Real.pi * h * w)| * |Real.sin (2 * Real.pi * η * w)| /
          (η * (2 * Real.pi * w) ^ 2)
        ≤ (2 * 1 * (2 * Real.pi * η * |w|)) / (η * (2 * Real.pi * w) ^ 2) := by
          refine div_le_div_of_nonneg_right ?_ hden_pos.le
          have hm := mul_le_mul h1 h2 (abs_nonneg _) zero_le_one
          linarith
      _ = 1 / (Real.pi * |w|) := by
          have hsq : w ^ 2 = |w| ^ 2 := (sq_abs w).symm
          rw [show (2 * Real.pi * w) ^ 2 = 4 * Real.pi ^ 2 * w ^ 2 by ring, hsq]
          field_simp [Real.pi_pos.ne', hη.ne', hw_abs.ne']
  · intro w hw
    rw [hclosed_ne w hw]
    have h1 : |Real.sin (2 * Real.pi * h * w)| ≤ 1 := Real.abs_sin_le_one _
    have h2 : |Real.sin (2 * Real.pi * η * w)| ≤ 1 := Real.abs_sin_le_one _
    have hden_pos : 0 < η * (2 * Real.pi * w) ^ 2 := by
      have : 0 < w ^ 2 := sq_pos_of_ne_zero hw
      positivity
    calc
      2 * |Real.sin (2 * Real.pi * h * w)| * |Real.sin (2 * Real.pi * η * w)| /
          (η * (2 * Real.pi * w) ^ 2)
        ≤ (2 * 1 * 1) / (η * (2 * Real.pi * w) ^ 2) := by
          refine div_le_div_of_nonneg_right ?_ hden_pos.le
          have hm := mul_le_mul h1 h2 (abs_nonneg _) zero_le_one
          linarith
      _ = 1 / (Real.pi ^ 2 * δ * w ^ 2) := by
          dsimp only [η]
          have hw2 : w ^ 2 ≠ 0 := pow_ne_zero 2 hw
          field_simp [Real.pi_pos.ne', hδ.ne', hw2]
          ring

/-- Continuous endpoint-independent frequency envelope in `w = v / (2π)`. -/
def mellinFreqEnvelopeW (δ w : ℝ) : ℝ :=
  if |w| ≤ 1 / Real.pi then 1
  else if |w| ≤ 1 / (Real.pi * δ) then 1 / (Real.pi * |w|)
  else 1 / (Real.pi ^ 2 * δ * w ^ 2)

private lemma mellinFreqEnvelopeW_nonneg {δ : ℝ} (hδ : 0 < δ) (w : ℝ) :
    0 ≤ mellinFreqEnvelopeW δ w := by
  unfold mellinFreqEnvelopeW
  split_ifs with h1 h2
  · exact zero_le_one
  · push_neg at h1
    have hw_pos : 0 < |w| := lt_trans (by positivity) h1
    positivity
  · push_neg at h1
    have hw_ne : w ≠ 0 := fun h0 => by simp [h0] at h1; linarith [div_pos zero_lt_one Real.pi_pos]
    have hw2 : 0 < w ^ 2 := sq_pos_of_ne_zero hw_ne
    positivity

private lemma mellinFreqEnvelopeW_even (δ w : ℝ) :
    mellinFreqEnvelopeW δ (-w) = mellinFreqEnvelopeW δ w := by
  unfold mellinFreqEnvelopeW
  simp [abs_neg]

private lemma norm_fourier_trapezoidStep_le_envelope {A s δ : ℝ}
    (hAs : A ≤ s) (hs1 : s ≤ A + 1) (hδ : 0 < δ) (w : ℝ) :
    ‖𝓕 (trapezoidStepC A s (δ / 2)) w‖ ≤ mellinFreqEnvelopeW δ w := by
  obtain ⟨hb1, hb2, hb3⟩ := norm_fourier_trapezoidStep_le hAs hs1 hδ
  unfold mellinFreqEnvelopeW
  split_ifs with h1 h2
  · exact hb1 w
  · push_neg at h1
    have hw : w ≠ 0 := fun h0 => by
      rw [h0, abs_zero] at h1
      linarith [div_pos zero_lt_one Real.pi_pos]
    exact hb2 w hw
  · push_neg at h1
    have hw : w ≠ 0 := fun h0 => by
      rw [h0, abs_zero] at h1
      linarith [div_pos zero_lt_one Real.pi_pos]
    exact hb3 w hw

private lemma continuous_mellinFreqEnvelopeW {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ ≤ 1 / 2) :
    Continuous (mellinFreqEnvelopeW δ) := by
  have hpi : 0 < Real.pi := Real.pi_pos
  have ha_lt_b : 1 / Real.pi < 1 / (Real.pi * δ) := by
    refine one_div_lt_one_div_of_lt (by positivity) ?_
    calc
      Real.pi * δ ≤ Real.pi * (1 / 2) := mul_le_mul_of_nonneg_left hδ1 hpi.le
      _ < Real.pi := by linarith
  -- Express `mellinFreqEnvelopeW δ w` as `min 1 (min (1 / (π |w|)) ...)` via `max |w| (1 / π)`
  let r : ℝ → ℝ := fun w => max |w| (1 / Real.pi)
  have hr_cont : Continuous r := continuous_abs.max continuous_const
  have hr_pos : ∀ w : ℝ, 0 < r w := fun w =>
    lt_of_lt_of_le (div_pos zero_lt_one hpi) (le_max_right _ _)
  let s1 : ℝ → ℝ := fun w => 1 / (Real.pi * r w)
  let r2 : ℝ → ℝ := fun w => max |w| (1 / (Real.pi * δ))
  have hr2_cont : Continuous r2 := continuous_abs.max continuous_const
  have hr2_pos : ∀ w : ℝ, 0 < r2 w := fun w =>
    lt_of_lt_of_le (div_pos zero_lt_one (by positivity)) (le_max_right _ _)
  let g : ℝ → ℝ := fun w =>
    if |w| ≤ 1 / (Real.pi * δ) then s1 w else 1 / (Real.pi ^ 2 * δ * (r2 w) ^ 2)
  have hs1_cont : Continuous s1 :=
    continuous_const.div (continuous_const.mul hr_cont) fun w => (mul_pos hpi (hr_pos w)).ne'
  have hs2_cont : Continuous (fun w : ℝ => 1 / (Real.pi ^ 2 * δ * (r2 w) ^ 2)) :=
    continuous_const.div (continuous_const.mul (hr2_cont.pow 2)) fun w => by
      have := hr2_pos w; positivity
  -- Direct closed continuous formula without `if`:
  -- `mellinFreqEnvelopeW δ w = (1 / (π * max |w| (1 / π))) * ((1 / (π * δ)) / max |w| (1 / (π * δ)))`!
  have hprod_eq : mellinFreqEnvelopeW δ =
      fun w : ℝ =>
        (1 / (Real.pi * r w)) * ((1 / (Real.pi * δ)) / r2 w) := by
    ext w
    unfold mellinFreqEnvelopeW
    dsimp only [r, r2]
    by_cases h1 : |w| ≤ 1 / Real.pi
    · rw [if_pos h1, max_eq_right h1, max_eq_right (h1.trans ha_lt_b.le)]
      field_simp [hpi.ne', hδ0.ne']
    · push_neg at h1
      rw [if_neg (not_le.mpr h1), max_eq_left h1.le]
      by_cases h2 : |w| ≤ 1 / (Real.pi * δ)
      · rw [if_pos h2, max_eq_right h2, div_self (div_pos zero_lt_one (by positivity)).ne', mul_one]
      · push_neg at h2
        rw [if_neg (not_le.mpr h2), max_eq_left h2.le]
        have hw_pos : 0 < |w| := lt_trans (div_pos zero_lt_one hpi) h1
        have hsq : |w| * |w| = w ^ 2 := by rw [← sq, sq_abs]
        field_simp [hpi.ne', hδ0.ne', hw_pos.ne']
        rw [hsq]
        ring
  rw [hprod_eq]
  exact hs1_cont.mul (continuous_const.div hr2_cont fun w => (hr2_pos w).ne')

private lemma integrableOn_Ioi_inv_sq {Y : ℝ} (hY : 0 < Y) :
    IntegrableOn (fun w : ℝ => 1 / w ^ 2) (Set.Ioi Y) := by
  have h := integrableOn_Ioi_rpow_of_lt (show (-2 : ℝ) < -1 by norm_num) hY
  refine h.congr_fun (fun w hw => ?_) measurableSet_Ioi
  have hw_pos : 0 < w := hY.trans hw
  rw [Real.rpow_neg hw_pos.le, one_div, Real.rpow_two]

private lemma integral_Ioi_inv_sq_eq {Y : ℝ} (hY : 0 < Y) :
    (∫ w in Set.Ioi Y, 1 / w ^ 2) = 1 / Y := by
  have h := integral_Ioi_rpow_of_lt (show (-2 : ℝ) < -1 by norm_num) hY
  rw [show (-2 : ℝ) + 1 = -1 by norm_num, Real.rpow_neg_one] at h
  rw [← setIntegral_congr_fun measurableSet_Ioi (fun w hw => by
    have hw_pos : 0 < w := hY.trans hw
    show w ^ (-2 : ℝ) = 1 / w ^ 2
    rw [Real.rpow_neg hw_pos.le, one_div, Real.rpow_two])]
  rw [h]
  field_simp [hY.ne']

private lemma integral_Icc_mellinFreqEnvelopeW_le {δ W : ℝ}
    (hδ0 : 0 < δ) (hδ1 : δ ≤ 1 / 2) (hW : 0 < W) :
    (∫ w in Set.Icc (-W) W, mellinFreqEnvelopeW δ w) ≤ 2 * Real.log (2 / δ) := by
  have hpi : 0 < Real.pi := Real.pi_pos
  have hpi3 : (3 : ℝ) < Real.pi := Real.pi_gt_three
  have hcont := continuous_mellinFreqEnvelopeW hδ0 hδ1
  let B : ℝ := max W (1 / (Real.pi * δ))
  have hW_le_B : W ≤ B := le_max_left _ _
  have hb_le_B : 1 / (Real.pi * δ) ≤ B := le_max_right _ _
  have ha_lt_b : 1 / Real.pi < 1 / (Real.pi * δ) := by
    refine one_div_lt_one_div_of_lt (by positivity) ?_
    calc
      Real.pi * δ ≤ Real.pi * (1 / 2) := mul_le_mul_of_nonneg_left hδ1 hpi.le
      _ < Real.pi := by linarith
  have hB_pos : 0 < B := lt_of_lt_of_le hW hW_le_B
  have hsub_set : Set.Icc (-W) W ⊆ Set.Icc (-B) B :=
    fun w hw => ⟨(neg_le_neg hW_le_B).trans hw.1, hw.2.trans hW_le_B⟩
  have hmono_set :
      (∫ w in Set.Icc (-W) W, mellinFreqEnvelopeW δ w) ≤
        ∫ w in Set.Icc (-B) B, mellinFreqEnvelopeW δ w :=
    MeasureTheory.setIntegral_mono_set
      (hcont.integrableOn_Icc)
      (Filter.Eventually.of_forall fun w => mellinFreqEnvelopeW_nonneg hδ0 w)
      hsub_set.eventuallyLE
  have hIcc_eq_int :
      (∫ w in Set.Icc (-B) B, mellinFreqEnvelopeW δ w) =
        ∫ w in (-B)..B, mellinFreqEnvelopeW δ w := by
    rw [MeasureTheory.integral_Icc_eq_integral_Ioc,
      ← intervalIntegral.integral_of_le (by linarith)]
  have heven_int :
      (∫ w in (-B)..B, mellinFreqEnvelopeW δ w) =
        2 * ∫ w in (0 : ℝ)..B, mellinFreqEnvelopeW δ w := by
    have hsplit := intervalIntegral.integral_add_adjacent_intervals
      (hcont.intervalIntegrable (-B) 0) (hcont.intervalIntegrable 0 B)
    rw [← hsplit]
    have hrefl : (∫ w in (-B)..(0 : ℝ), mellinFreqEnvelopeW δ w) =
        ∫ w in (0 : ℝ)..B, mellinFreqEnvelopeW δ w := by
      have hc := intervalIntegral.integral_comp_neg (f := mellinFreqEnvelopeW δ) (a := 0) (b := B)
      simp only [neg_zero, mellinFreqEnvelopeW_even] at hc
      exact hc.symm
    rw [hrefl]
    ring
  -- Split `∫_0^B` at `a = 1 / π` and `b = 1 / (π δ)`
  let a : ℝ := 1 / Real.pi
  let b : ℝ := 1 / (Real.pi * δ)
  have ha_pos : 0 < a := div_pos zero_lt_one hpi
  have hb_pos : 0 < b := div_pos zero_lt_one (by positivity)
  have hs1 := intervalIntegral.integral_add_adjacent_intervals
    (hcont.intervalIntegrable 0 a) (hcont.intervalIntegrable a b)
  have hs2 := intervalIntegral.integral_add_adjacent_intervals
    (hcont.intervalIntegrable 0 b) (hcont.intervalIntegrable b B)
  have hpart1 : (∫ w in (0 : ℝ)..a, mellinFreqEnvelopeW δ w) = 1 / Real.pi := by
    have hcongr : (∫ w in (0 : ℝ)..a, mellinFreqEnvelopeW δ w) = ∫ _w in (0 : ℝ)..a, (1 : ℝ) := by
      refine intervalIntegral.integral_congr fun w hw => ?_
      rw [Set.uIcc_of_le ha_pos.le] at hw
      unfold mellinFreqEnvelopeW
      rw [abs_of_nonneg hw.1, if_pos hw.2]
    rw [hcongr, intervalIntegral.integral_const, smul_eq_mul, sub_zero, mul_one]
  have hpart2 : (∫ w in a..b, mellinFreqEnvelopeW δ w) = (1 / Real.pi) * Real.log (1 / δ) := by
    have hcongr : (∫ w in a..b, mellinFreqEnvelopeW δ w) =
        ∫ w in a..b, (1 / Real.pi) * w⁻¹ := by
      refine intervalIntegral.integral_congr fun w hw => ?_
      rw [Set.uIcc_of_le ha_lt_b.le] at hw
      have hw_pos : 0 < w := lt_of_lt_of_le ha_pos hw.1
      unfold mellinFreqEnvelopeW
      rw [abs_of_pos hw_pos]
      by_cases hwa : w ≤ a
      · have heq_wa : w = a := le_antisymm hwa hw.1
        rw [if_pos hwa, heq_wa]
        dsimp only [a]
        field_simp [hpi.ne']
      · rw [if_neg hwa, if_pos hw.2]
        field_simp [hpi.ne', hw_pos.ne']
    rw [hcongr, intervalIntegral.integral_const_mul]
    have h0_not : (0 : ℝ) ∉ Set.uIcc a b := by
      rw [Set.uIcc_of_le ha_lt_b.le]
      intro h0
      linarith [h0.1, ha_pos]
    rw [integral_inv h0_not]
    have hdiv : b / a = 1 / δ := by
      dsimp only [a, b]
      field_simp [hpi.ne', hδ0.ne']
    rw [hdiv]
  have hpart3 : (∫ w in b..B, mellinFreqEnvelopeW δ w) ≤ 1 / Real.pi := by
    have hcongr : (∫ w in b..B, mellinFreqEnvelopeW δ w) =
        ∫ w in b..B, (1 / (Real.pi ^ 2 * δ)) * (1 / w ^ 2) := by
      refine intervalIntegral.integral_congr fun w hw => ?_
      rw [Set.uIcc_of_le hb_le_B] at hw
      have hw_pos : 0 < w := lt_of_lt_of_le hb_pos hw.1
      have hw_gt_a : ¬ w ≤ a := not_le.mpr (lt_of_lt_of_le ha_lt_b hw.1)
      unfold mellinFreqEnvelopeW
      rw [abs_of_pos hw_pos, if_neg hw_gt_a]
      by_cases hwb : w ≤ b
      · have heq_wb : w = b := le_antisymm hwb hw.1
        rw [if_pos hwb, heq_wb]
        dsimp only [b]
        field_simp [hpi.ne', hδ0.ne']
      · rw [if_neg hwb]
        field_simp [hpi.ne', hδ0.ne', hw_pos.ne']
    rw [hcongr, ← intervalIntegral.integral_of_le hb_le_B]
    have hsub_Ioi : Set.Ioc b B ⊆ Set.Ioi b := fun _ hw => hw.1
    have hle_Ioi :
        (∫ w in Set.Ioc b B, (1 / (Real.pi ^ 2 * δ)) * (1 / w ^ 2)) ≤
          ∫ w in Set.Ioi b, (1 / (Real.pi ^ 2 * δ)) * (1 / w ^ 2) :=
      MeasureTheory.setIntegral_mono_set
        (((integrableOn_Ioi_inv_sq hb_pos).const_mul _))
        (Filter.Eventually.of_forall fun w => by positivity)
        hsub_Ioi.eventuallyLE
    rw [MeasureTheory.integral_const_mul, integral_Ioi_inv_sq_eq hb_pos] at hle_Ioi
    have hval : (1 / (Real.pi ^ 2 * δ)) * (1 / b) = 1 / Real.pi := by
      dsimp only [b]
      field_simp [hpi.ne', hδ0.ne']
    linarith [hle_Ioi, hval]
  have hsum_0B :
      2 * (∫ w in (0 : ℝ)..B, mellinFreqEnvelopeW δ w) ≤
        (4 / Real.pi) + (2 / Real.pi) * Real.log (1 / δ) := by
    rw [← hs2, ← hs1, hpart1, hpart2]
    linarith [hpart3]
  have hlog2 : (1 / 2 : ℝ) ≤ Real.log 2 := by
    have hexp := Real.add_one_le_exp (1 / 2 : ℝ)
    -- `3/2 ≤ exp(1/2) => 9/4 ≤ exp(1)`, simpler: `(1 + 1/2)^2 = 9/4 > 2 => 2 ≤ exp 1`, wait:
    -- `Real.log_two_gt_d9 : 0.6931471803 < Real.log 2`!
    linarith [Real.log_two_gt_d9]
  have h1_le_log2δ : (1 : ℝ) ≤ Real.log (2 / δ) := by
    have h4 : (4 : ℝ) ≤ 2 / δ := by
      rw [le_div_iff₀ hδ0]
      linarith
    have hlog4 : Real.log 4 ≤ Real.log (2 / δ) := Real.log_le_log (by norm_num) h4
    have h4eq : Real.log 4 = 2 * Real.log 2 := by
      rw [show (4 : ℝ) = 2 ^ (2 : ℕ) by norm_num, Real.log_pow]
      norm_num
    linarith
  have hlog1δ_le : Real.log (1 / δ) ≤ Real.log (2 / δ) :=
    Real.log_le_log (div_pos zero_lt_one hδ0) (div_le_div_of_nonneg_right (by norm_num) hδ0.le)
  have h4pi : (4 / Real.pi : ℝ) ≤ 4 / 3 := by
    rw [div_le_div_iff₀ hpi (by norm_num)]
    linarith
  have h2pi : (2 / Real.pi : ℝ) ≤ 2 / 3 := by
    rw [div_le_div_iff₀ hpi (by norm_num)]
    linarith
  have hlog1δ_nn : 0 ≤ Real.log (1 / δ) :=
    Real.log_nonneg ((one_le_div hδ0).mpr (by linarith))
  calc
    (∫ w in Set.Icc (-W) W, mellinFreqEnvelopeW δ w)
      ≤ 2 * ∫ w in (0 : ℝ)..B, mellinFreqEnvelopeW δ w := by
        rwa [hIcc_eq_int, heven_int] at hmono_set
    _ ≤ (4 / Real.pi) + (2 / Real.pi) * Real.log (1 / δ) := hsum_0B
    _ ≤ (4 / 3) * 1 + (2 / 3) * Real.log (2 / δ) := by
        have hm1 : (2 / Real.pi) * Real.log (1 / δ) ≤ (2 / 3) * Real.log (1 / δ) :=
          mul_le_mul_of_nonneg_right h2pi hlog1δ_nn
        have hm2 : (2 / 3) * Real.log (1 / δ) ≤ (2 / 3) * Real.log (2 / δ) :=
          mul_le_mul_of_nonneg_left hlog1δ_le (by norm_num)
        linarith
    _ ≤ (4 / 3) * Real.log (2 / δ) + (2 / 3) * Real.log (2 / δ) := by linarith
    _ = 2 * Real.log (2 / δ) := by ring

private lemma integrableOn_compl_Icc_inv_sq {W : ℝ} (hW : 0 < W) :
    IntegrableOn (fun w : ℝ => 1 / w ^ 2) ((Set.Icc (-W) W)ᶜ) ∧
      (∫ w in (Set.Icc (-W) W)ᶜ, 1 / w ^ 2) = 2 / W := by
  have hcompl_eq : (Set.Icc (-W) W)ᶜ = Set.Iio (-W) ∪ Set.Ioi W := by
    ext w
    simp only [Set.mem_compl_iff, Set.mem_Icc, not_and_or, not_le, Set.mem_union,
      Set.mem_Iio, Set.mem_Ioi]
  have hdisj : Disjoint (Set.Iio (-W)) (Set.Ioi W) :=
    Set.disjoint_left.mpr fun w hw1 hw2 => by
      simp only [Set.mem_Iio, Set.mem_Ioi] at hw1 hw2
      linarith
  have hint_pos : IntegrableOn (fun w : ℝ => 1 / w ^ 2) (Set.Ioi W) := integrableOn_Ioi_inv_sq hW
  -- Reflect `Iio (-W)` to `Ioi W` via `w ↦ -w`
  have hpre : ((fun w : ℝ => -w) ⁻¹' Set.Ioi W) = Set.Iio (-W) := by
    ext w
    simp only [Set.mem_preimage, Set.mem_Ioi, Set.mem_Iio]
    constructor <;> intro h <;> linarith
  have hint_neg : IntegrableOn (fun w : ℝ => 1 / w ^ 2) (Set.Iio (-W)) := by
    have hcomp : IntegrableOn (fun w : ℝ => 1 / (-w) ^ 2) ((fun w : ℝ => -w) ⁻¹' Set.Ioi W) :=
      (Measure.measurePreserving_neg (volume : Measure ℝ)).integrableOn_comp_preimage
        (MeasurableEquiv.neg ℝ).measurableEmbedding |>.mpr hint_pos
    rw [hpre] at hcomp
    simpa only [neg_sq] using hcomp
  have hint_neg_val : (∫ w in Set.Iio (-W), 1 / w ^ 2) = 1 / W := by
    have hval := (Measure.measurePreserving_neg (volume : Measure ℝ)).setIntegral_preimage_emb
      (MeasurableEquiv.neg ℝ).measurableEmbedding (fun w : ℝ => 1 / w ^ 2) (Set.Ioi W)
    rw [hpre] at hval
    simp only [neg_sq] at hval
    rw [hval, integral_Ioi_inv_sq_eq hW]
  rw [hcompl_eq]
  refine ⟨hint_neg.union hint_pos, ?_⟩
  rw [MeasureTheory.setIntegral_union hdisj measurableSet_Ioi hint_neg hint_pos,
    hint_neg_val, integral_Ioi_inv_sq_eq hW]
  ring

/-- Mellin-twisted root progression sum
`F_q(v) = ∑_{1 ≤ n ≤ T, q ∣ (T - n)} a_n (n / T)^{i v}`. -/
def mellinRootSum (T : ℕ) (a : ℕ → ℂ) (q : ℕ) (v : ℝ) : ℂ :=
  ∑ n ∈ (Finset.Icc 1 T).filter (fun n => q ∣ (T - n)),
    a n * Complex.exp (((v * Real.log ((n : ℝ) / (T : ℝ)) : ℝ) : ℂ) * Complex.I)

/-- Root-summed Mellin profile `G(v) = ∑_{q ∈ Qset} ‖F_q(v)‖`. -/
def mellinRootProfile (T : ℕ) (a : ℕ → ℂ) (Qset : Finset ℕ) (v : ℝ) : ℝ :=
  ∑ q ∈ Qset, ‖mellinRootSum T a q v‖

/-- Harmonic sum `H_Q = ∑_{q = 1}^Q 1 / q`. -/
def harmonicSum (Q : ℕ) : ℝ :=
  ∑ q ∈ Finset.Icc 1 Q, 1 / (q : ℝ)

private lemma continuous_mellinRootProfile (T : ℕ) (a : ℕ → ℂ) (Qset : Finset ℕ) :
    Continuous (mellinRootProfile T a Qset) := by
  unfold mellinRootProfile mellinRootSum
  refine continuous_finset_sum Qset fun q _ => continuous_norm.comp ?_
  refine continuous_finset_sum _ fun n _ => continuous_const.mul ?_
  exact Complex.continuous_exp.comp
    ((Complex.continuous_ofReal.comp (continuous_id.mul continuous_const)).mul continuous_const)

private lemma card_progression_in_real_interval_le
    {T q : ℕ} (hq : 1 ≤ q) {L₁ L₂ W : ℝ} (hW : 0 ≤ W) (hlen : L₂ - L₁ ≤ W) :
    ((((Finset.Icc 1 T).filter (fun n => q ∣ (T - n) ∧ L₁ ≤ (n : ℝ) ∧ (n : ℝ) ≤ L₂)).card : ℕ) : ℝ) ≤
      W / (q : ℝ) + 1 := by
  let S := (Finset.Icc 1 T).filter (fun n => q ∣ (T - n) ∧ L₁ ≤ (n : ℝ) ∧ (n : ℝ) ≤ L₂)
  change (S.card : ℝ) ≤ W / (q : ℝ) + 1
  by_cases hS : S.Nonempty
  · let n₀ : ℕ := S.min' hS
    let n₁ : ℕ := S.max' hS
    have hn₀_mem : n₀ ∈ S := S.min'_mem hS
    have hn₁_mem : n₁ ∈ S := S.max'_mem hS
    rcases Finset.mem_filter.mp hn₀_mem with ⟨hn₀_Icc, hq_n₀, hL₁_n₀, _⟩
    rcases Finset.mem_filter.mp hn₁_mem with ⟨hn₁_Icc, _, _, hn₁_L₂⟩
    have hn₀_le_T : n₀ ≤ T := (Finset.mem_Icc.mp hn₀_Icc).2
    let K : ℕ := (n₁ - n₀) / q
    have hcard_le : S.card ≤ (Finset.Icc 0 K).card := by
      refine Finset.card_le_card_of_injOn (fun n => (n - n₀) / q) ?_ ?_
      · intro n hn
        have hn_le_n₁ : n ≤ n₁ := S.le_max' n hn
        exact Finset.mem_Icc.mpr ⟨Nat.zero_le _, Nat.div_le_div_right (Nat.sub_le_sub_right hn_le_n₁ n₀)⟩
      · intro x hx y hy hxy
        have hx0 : n₀ ≤ x := S.min'_le x hx
        have hy0 : n₀ ≤ y := S.min'_le y hy
        have hxT : x ≤ T := (Finset.mem_Icc.mp (Finset.mem_filter.mp hx).1).2
        have hyT : y ≤ T := (Finset.mem_Icc.mp (Finset.mem_filter.mp hy).1).2
        have hqx : q ∣ (T - x) := (Finset.mem_filter.mp hx).2.1
        have hqy : q ∣ (T - y) := (Finset.mem_filter.mp hy).2.1
        have hsub_x : x - n₀ = (T - n₀) - (T - x) := by omega
        have hsub_y : y - n₀ = (T - n₀) - (T - y) := by omega
        have hdvd_x : q ∣ (x - n₀) := by rw [hsub_x]; exact Nat.dvd_sub hq_n₀ hqx
        have hdvd_y : q ∣ (y - n₀) := by rw [hsub_y]; exact Nat.dvd_sub hq_n₀ hqy
        have heq_sub : x - n₀ = y - n₀ := by
          rw [← Nat.mul_div_cancel' hdvd_x, ← Nat.mul_div_cancel' hdvd_y, hxy]
        omega
    rw [Nat.card_Icc, Nat.sub_zero] at hcard_le
    have hKR : (K : ℝ) ≤ W / (q : ℝ) := by
      have hqR_pos : (0 : ℝ) < (q : ℝ) := by exact_mod_cast hq
      rw [le_div_iff₀ hqR_pos]
      have hmul_le : K * q ≤ n₁ - n₀ := Nat.div_mul_le_self (n₁ - n₀) q
      have hn₀_le_n₁ : n₀ ≤ n₁ := S.min'_le n₁ hn₁_mem
      have hcast : (K : ℝ) * (q : ℝ) ≤ (n₁ : ℝ) - (n₀ : ℝ) := by
        have hc : ((K * q : ℕ) : ℝ) ≤ ((n₁ - n₀ : ℕ) : ℝ) := by exact_mod_cast hmul_le
        rwa [Nat.cast_mul, Nat.cast_sub hn₀_le_n₁] at hc
      linarith
    have hcardR : (S.card : ℝ) ≤ (K : ℝ) + 1 := by exact_mod_cast hcard_le
    linarith
  · rw [Finset.not_nonempty_iff_eq_empty.mp hS, Finset.card_empty, Nat.cast_zero]
    have hq_nn : (0 : ℝ) ≤ (q : ℝ) := Nat.cast_nonneg q
    have : 0 ≤ W / (q : ℝ) := div_nonneg hW hq_nn
    linarith

private lemma exp_sub_exp_neg_le_three_mul {η : ℝ} (hη0 : 0 ≤ η) (hη : η ≤ 1 / 2) :
    Real.exp η - Real.exp (-η) ≤ 3 * η := by
  have h1 : 1 - η ≤ Real.exp (-η) := by
    have := Real.add_one_le_exp (-η)
    linarith
  have h1η_pos : 0 < 1 - η := by linarith
  have hexp_le : Real.exp η ≤ 1 + 2 * η := by
    have hprod : (1 - η) * Real.exp η ≤ (1 - η) * (1 + 2 * η) := by
      calc
        (1 - η) * Real.exp η ≤ Real.exp (-η) * Real.exp η :=
          mul_le_mul_of_nonneg_right h1 (Real.exp_pos η).le
        _ = 1 := by rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
        _ ≤ (1 - η) * (1 + 2 * η) := by nlinarith
    exact le_of_mul_le_mul_left hprod h1η_pos
  linarith

private lemma mellinRootProfile_le_trivial
    {T Q : ℕ} {a : ℕ → ℂ} {B : ℝ} (hB : 0 ≤ B)
    (ha : ∀ n ∈ Finset.Icc 1 T, ‖a n‖ ≤ B)
    {Qset : Finset ℕ} (hQsub : Qset ⊆ Finset.Icc 1 Q) (v : ℝ) :
    mellinRootProfile T a Qset v ≤ B * ((T : ℝ) * harmonicSum Q + (Qset.card : ℝ)) := by
  unfold mellinRootProfile mellinRootSum
  have hper_q : ∀ q ∈ Qset,
      ‖∑ n ∈ (Finset.Icc 1 T).filter (fun n => q ∣ (T - n)),
          a n * Complex.exp (((v * Real.log ((n : ℝ) / (T : ℝ)) : ℝ) : ℂ) * Complex.I)‖ ≤
        B * ((T : ℝ) / (q : ℝ) + 1) := by
    intro q hq
    have hq1 : 1 ≤ q := (Finset.mem_Icc.mp (hQsub hq)).1
    refine (norm_sum_le _ _).trans ?_
    have hterm : ∀ n ∈ (Finset.Icc 1 T).filter (fun n => q ∣ (T - n)),
        ‖a n * Complex.exp (((v * Real.log ((n : ℝ) / (T : ℝ)) : ℝ) : ℂ) * Complex.I)‖ ≤ B := by
      intro n hn
      rw [norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one]
      exact ha n (Finset.mem_filter.mp hn).1
    have hcard_le :
        ((((Finset.Icc 1 T).filter (fun n => q ∣ (T - n))).card : ℕ) : ℝ) ≤
          (T : ℝ) / (q : ℝ) + 1 := by
      have heq_set :
          (Finset.Icc 1 T).filter (fun n => q ∣ (T - n)) =
            (Finset.Icc 1 T).filter
              (fun n => q ∣ (T - n) ∧ (0 : ℝ) ≤ (n : ℝ) ∧ (n : ℝ) ≤ (T : ℝ)) := by
        ext n
        simp only [Finset.mem_filter, Finset.mem_Icc]
        refine ⟨fun ⟨⟨h1, h2⟩, hd⟩ => ⟨⟨h1, h2⟩, hd, Nat.cast_nonneg n, by exact_mod_cast h2⟩,
          fun ⟨hI, hd, _⟩ => ⟨hI, hd⟩⟩
      rw [heq_set]
      exact card_progression_in_real_interval_le hq1 (Nat.cast_nonneg T) (by ring_nf; exact le_rfl)
    calc
      ∑ n ∈ (Finset.Icc 1 T).filter (fun n => q ∣ (T - n)),
          ‖a n * Complex.exp (((v * Real.log ((n : ℝ) / (T : ℝ)) : ℝ) : ℂ) * Complex.I)‖
        ≤ ∑ _n ∈ (Finset.Icc 1 T).filter (fun n => q ∣ (T - n)), B := Finset.sum_le_sum hterm
      _ = ((((Finset.Icc 1 T).filter (fun n => q ∣ (T - n))).card : ℕ) : ℝ) * B := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ ((T : ℝ) / (q : ℝ) + 1) * B := mul_le_mul_of_nonneg_right hcard_le hB
      _ = B * ((T : ℝ) / (q : ℝ) + 1) := mul_comm _ _
  calc
    ∑ q ∈ Qset, ‖∑ n ∈ (Finset.Icc 1 T).filter (fun n => q ∣ (T - n)),
        a n * Complex.exp (((v * Real.log ((n : ℝ) / (T : ℝ)) : ℝ) : ℂ) * Complex.I)‖
      ≤ ∑ q ∈ Qset, B * ((T : ℝ) / (q : ℝ) + 1) := Finset.sum_le_sum hper_q
    _ = B * ((T : ℝ) * (∑ q ∈ Qset, 1 / (q : ℝ)) + (Qset.card : ℝ)) := by
        simp_rw [mul_add, Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul,
          div_eq_mul_one_div, ← mul_assoc, ← Finset.mul_sum]
        ring
    _ ≤ B * ((T : ℝ) * harmonicSum Q + (Qset.card : ℝ)) := by
        have hsub_harm : (∑ q ∈ Qset, 1 / (q : ℝ)) ≤ harmonicSum Q :=
          Finset.sum_le_sum_of_subset_of_nonneg hQsub fun _ _ _ => by positivity
        refine mul_le_mul_of_nonneg_left ?_ hB
        exact add_le_add_right (mul_le_mul_of_nonneg_left hsub_harm (Nat.cast_nonneg T)) _

/-- **Common-Envelope Polylogarithmic Mellin Maximal Endpoint Transfer `(M)`:**
for `T ≥ 4`, `‖a_n‖ ≤ B` (`B ≥ 0`) on `[1, T]`, `Qset ⊆ [1, Q]` (`1 ≤ Q ≤ T`),
`0 < δ ≤ 1 / 2`, `1 ≤ V`, and arbitrary modulus-dependent endpoints `t : ℕ → ℝ` with
`T / 4 ≤ t(q) ≤ T / 2` for all `q ∈ Qset`,
`∑_{q ∈ Qset} ‖∑_{1 ≤ n ≤ T, T / 4 < n ≤ t(q), q ∣ (T - n)} a_n‖`
`≤ 2 log(2 / δ) sup_{v ∈ [-V, V]} G(v) + 2 B (δ T H_Q + #Qset + (T H_Q + #Qset) / (δ V))`. -/
theorem sum_root_maximal_partial_sum_le_mellin_envelope
    {T Q : ℕ} (hT : 4 ≤ T) (hQ1 : 1 ≤ Q) (_hQT : Q ≤ T)
    {a : ℕ → ℂ} {B : ℝ} (hB : 0 ≤ B)
    (ha : ∀ n ∈ Finset.Icc 1 T, ‖a n‖ ≤ B)
    {Qset : Finset ℕ} (hQsub : Qset ⊆ Finset.Icc 1 Q)
    {δ V : ℝ} (hδ0 : 0 < δ) (hδ1 : δ ≤ 1 / 2) (hV : 1 ≤ V)
    (t : ℕ → ℝ) (ht : ∀ q ∈ Qset, (T : ℝ) / 4 ≤ t q ∧ t q ≤ (T : ℝ) / 2) :
    (∑ q ∈ Qset,
        ‖∑ n ∈ (Finset.Icc 1 T).filter
            (fun n => (T : ℝ) / 4 < (n : ℝ) ∧ (n : ℝ) ≤ t q ∧ q ∣ (T - n)), a n‖) ≤
      2 * Real.log (2 / δ) * sSup (mellinRootProfile T a Qset '' Set.Icc (-V) V) +
        2 * B * (δ * (T : ℝ) * harmonicSum Q + (Qset.card : ℝ) +
          ((T : ℝ) * harmonicSum Q + (Qset.card : ℝ)) / (δ * V)) := by
  let _ := hQ1
  have hTR_pos : (0 : ℝ) < (T : ℝ) := by
    have : 0 < T := by omega
    exact_mod_cast this
  let A : ℝ := Real.log (1 / 4 : ℝ)
  let η : ℝ := δ / 2
  have hη0 : 0 < η := by dsimp only [η]; positivity
  have hη_le : η ≤ 1 / 4 := by dsimp only [η]; linarith
  let s : ℕ → ℝ := fun q => Real.log (t q / (T : ℝ))
  have hs_range : ∀ q ∈ Qset, A ≤ s q ∧ s q ≤ A + 1 := by
    intro q hq
    obtain ⟨ht1, ht2⟩ := ht q hq
    have hdiv1 : (1 / 4 : ℝ) ≤ t q / (T : ℝ) := by
      rw [le_div_iff₀ hTR_pos]; linarith
    have hdiv2 : t q / (T : ℝ) ≤ 1 / 2 := by
      rw [div_le_iff₀ hTR_pos]; linarith
    refine ⟨Real.log_le_log (by norm_num) hdiv1, ?_⟩
    have hlog_half : Real.log (1 / 2 : ℝ) = A + Real.log 2 := by
      dsimp only [A]
      rw [show (1 / 2 : ℝ) = (1 / 4 : ℝ) * 2 by norm_num,
        Real.log_mul (by norm_num) (by norm_num)]
    have hlog2_lt1 : Real.log 2 ≤ 1 := by
      have := Real.add_one_le_exp (1 : ℝ)
      have h2e : (2 : ℝ) ≤ Real.exp 1 := by linarith
      simpa using Real.log_le_log zero_lt_two h2e
    calc
      s q ≤ Real.log (1 / 2 : ℝ) := Real.log_le_log (lt_of_lt_of_le (by norm_num) hdiv1) hdiv2
      _ = A + Real.log 2 := hlog_half
      _ ≤ A + 1 := by linarith
  -- Step 1: Bound the difference between the sharp partial sum and the trapezoidal smoothed sum
  let smoothSum : ℕ → ℂ := fun q =>
    ∑ n ∈ (Finset.Icc 1 T).filter (fun n => q ∣ (T - n)),
      a n * ((trapezoidStep A (s q) η (Real.log ((n : ℝ) / (T : ℝ))) : ℝ) : ℂ)
  have htrans_per_q : ∀ q ∈ Qset,
      ‖(∑ n ∈ (Finset.Icc 1 T).filter
          (fun n => (T : ℝ) / 4 < (n : ℝ) ∧ (n : ℝ) ≤ t q ∧ q ∣ (T - n)), a n) -
        smoothSum q‖ ≤ 2 * B * (δ * (T : ℝ) / (q : ℝ) + 1) := by
    intro q hq
    have hq1 : 1 ≤ q := (Finset.mem_Icc.mp (hQsub hq)).1
    obtain ⟨hAsq, _⟩ := hs_range q hq
    obtain ⟨ht1, ht2⟩ := ht q hq
    have htq_pos : 0 < t q := lt_of_lt_of_le (by positivity) ht1
    -- Rewrite the sharp partial sum over `(Icc 1 T).filter (q ∣ T - n)` with indicator
    have hsharp_eq :
        (∑ n ∈ (Finset.Icc 1 T).filter
            (fun n => (T : ℝ) / 4 < (n : ℝ) ∧ (n : ℝ) ≤ t q ∧ q ∣ (T - n)), a n) =
          ∑ n ∈ (Finset.Icc 1 T).filter (fun n => q ∣ (T - n)),
            a n * ((if A < Real.log ((n : ℝ) / (T : ℝ)) ∧
                Real.log ((n : ℝ) / (T : ℝ)) ≤ s q then (1 : ℝ) else 0 : ℝ) : ℂ) := by
      rw [Finset.sum_filter]
      conv_rhs => rw [Finset.sum_filter]
      refine Finset.sum_congr rfl fun n hn => ?_
      have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (Finset.mem_Icc.mp hn).1
      have hratio_pos : 0 < (n : ℝ) / (T : ℝ) := div_pos hn_pos hTR_pos
      have hiffA : A < Real.log ((n : ℝ) / (T : ℝ)) ↔ (T : ℝ) / 4 < (n : ℝ) := by
        dsimp only [A]
        rw [Real.log_lt_log_iff (by norm_num) hratio_pos, lt_div_iff₀ hTR_pos]
        constructor <;> intro h <;> linarith
      have hiffs : Real.log ((n : ℝ) / (T : ℝ)) ≤ s q ↔ (n : ℝ) ≤ t q := by
        dsimp only [s]
        rw [Real.log_le_log_iff hratio_pos (div_pos htq_pos hTR_pos),
          div_le_div_iff_of_pos_right hTR_pos]
      by_cases hqd : q ∣ (T - n)
      · by_cases hc : (T : ℝ) / 4 < (n : ℝ) ∧ (n : ℝ) ≤ t q
        · have hlogc : A < Real.log ((n : ℝ) / (T : ℝ)) ∧ Real.log ((n : ℝ) / (T : ℝ)) ≤ s q :=
            ⟨hiffA.mpr hc.1, hiffs.mpr hc.2⟩
          simp [hqd, hc.1, hc.2, hlogc.1, hlogc.2]
        · have hnlogc : ¬ (A < Real.log ((n : ℝ) / (T : ℝ)) ∧
              Real.log ((n : ℝ) / (T : ℝ)) ≤ s q) :=
            fun h => hc ⟨hiffA.mp h.1, hiffs.mp h.2⟩
          by_cases h1 : (T : ℝ) / 4 < (n : ℝ)
          · have h2 : ¬ (n : ℝ) ≤ t q := fun h2 => hc ⟨h1, h2⟩
            simp [hqd, h1, h2, hnlogc]
          · simp [hqd, h1, hnlogc]
      · simp [hqd]
    rw [hsharp_eq]
    dsimp only [smoothSum]
    rw [← Finset.sum_sub_distrib]
    refine (norm_sum_le _ _).trans ?_
    let zA : Finset ℕ := (Finset.Icc 1 T).filter (fun n => q ∣ (T - n) ∧
      (T : ℝ) * Real.exp (A - η) ≤ (n : ℝ) ∧ (n : ℝ) ≤ (T : ℝ) * Real.exp (A + η))
    let zs : Finset ℕ := (Finset.Icc 1 T).filter (fun n => q ∣ (T - n) ∧
      (T : ℝ) * Real.exp (s q - η) ≤ (n : ℝ) ∧ (n : ℝ) ≤ (T : ℝ) * Real.exp (s q + η))
    have hterm_le : ∀ n ∈ (Finset.Icc 1 T).filter (fun n => q ∣ (T - n)),
        ‖a n * ((if A < Real.log ((n : ℝ) / (T : ℝ)) ∧
            Real.log ((n : ℝ) / (T : ℝ)) ≤ s q then (1 : ℝ) else 0 : ℝ) : ℂ) -
          a n * ((trapezoidStep A (s q) η (Real.log ((n : ℝ) / (T : ℝ))) : ℝ) : ℂ)‖ ≤
          B * ((if n ∈ zA then (1 : ℝ) else 0) + (if n ∈ zs then (1 : ℝ) else 0)) := by
      intro n hn
      rcases Finset.mem_filter.mp hn with ⟨hnIcc, hqd⟩
      have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (Finset.mem_Icc.mp hnIcc).1
      have hratio_pos : 0 < (n : ℝ) / (T : ℝ) := div_pos hn_pos hTR_pos
      rw [← mul_sub, norm_mul]
      have hcast_sub :
          ‖((if A < Real.log ((n : ℝ) / (T : ℝ)) ∧
              Real.log ((n : ℝ) / (T : ℝ)) ≤ s q then (1 : ℝ) else 0 : ℝ) : ℂ) -
            ((trapezoidStep A (s q) η (Real.log ((n : ℝ) / (T : ℝ))) : ℝ) : ℂ)‖ =
          |trapezoidStep A (s q) η (Real.log ((n : ℝ) / (T : ℝ))) -
            (if A < Real.log ((n : ℝ) / (T : ℝ)) ∧
              Real.log ((n : ℝ) / (T : ℝ)) ≤ s q then (1 : ℝ) else 0)| := by
        rw [← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs, abs_sub_comm]
      rw [hcast_sub]
      have hzone : ∀ y₀ : ℝ,
          (y₀ - η ≤ Real.log ((n : ℝ) / (T : ℝ)) ∧ Real.log ((n : ℝ) / (T : ℝ)) ≤ y₀ + η) ↔
            ((T : ℝ) * Real.exp (y₀ - η) ≤ (n : ℝ) ∧ (n : ℝ) ≤ (T : ℝ) * Real.exp (y₀ + η)) := by
        intro y₀
        rw [Real.le_log_iff_exp_le hratio_pos, Real.log_le_iff_le_exp hratio_pos,
          le_div_iff₀ hTR_pos, div_le_iff₀ hTR_pos]
        simp only [mul_comm _ (T : ℝ)]
      have htr := abs_trapezoidStep_sub_indicator_le hAsq hη0 (Real.log ((n : ℝ) / (T : ℝ)))
      have hzA_iff : (A - η ≤ Real.log ((n : ℝ) / (T : ℝ)) ∧
          Real.log ((n : ℝ) / (T : ℝ)) ≤ A + η) ↔ n ∈ zA := by
        dsimp only [zA]
        rw [Finset.mem_filter, hzone A]
        exact ⟨fun h => ⟨hnIcc, hqd, h⟩, fun h => h.2.2⟩
      have hzs_iff : (s q - η ≤ Real.log ((n : ℝ) / (T : ℝ)) ∧
          Real.log ((n : ℝ) / (T : ℝ)) ≤ s q + η) ↔ n ∈ zs := by
        dsimp only [zs]
        rw [Finset.mem_filter, hzone (s q)]
        exact ⟨fun h => ⟨hnIcc, hqd, h⟩, fun h => h.2.2⟩
      have htr' :
          |trapezoidStep A (s q) η (Real.log ((n : ℝ) / (T : ℝ))) -
              (if A < Real.log ((n : ℝ) / (T : ℝ)) ∧
                Real.log ((n : ℝ) / (T : ℝ)) ≤ s q then (1 : ℝ) else 0)| ≤
            (if n ∈ zA then (1 : ℝ) else 0) + (if n ∈ zs then (1 : ℝ) else 0) := by
        refine htr.trans (le_of_eq ?_)
        congr 1
        · by_cases h1 : n ∈ zA
          · rw [if_pos (hzA_iff.mpr h1), if_pos h1]
          · rw [if_neg (fun h => h1 (hzA_iff.mp h)), if_neg h1]
        · by_cases h2 : n ∈ zs
          · rw [if_pos (hzs_iff.mpr h2), if_pos h2]
          · rw [if_neg (fun h => h2 (hzs_iff.mp h)), if_neg h2]
      exact mul_le_mul (ha n hnIcc) htr' (abs_nonneg _) hB
    have hzA_card : (zA.card : ℝ) ≤ δ * (T : ℝ) / (q : ℝ) + 1 := by
      dsimp only [zA]
      refine card_progression_in_real_interval_le hq1 (by positivity) ?_
      have hexpA : Real.exp A = 1 / 4 := by
        dsimp only [A]; exact Real.exp_log (by norm_num)
      have hw : (T : ℝ) * Real.exp (A + η) - (T : ℝ) * Real.exp (A - η) =
          (T : ℝ) * Real.exp A * (Real.exp η - Real.exp (-η)) := by
        rw [Real.exp_add, sub_eq_add_neg A η, Real.exp_add]
        ring
      rw [hw, hexpA]
      have hdiff := exp_sub_exp_neg_le_three_mul hη0.le (by linarith [hη_le])
      dsimp only [η] at hdiff
      nlinarith
    have hzs_card : (zs.card : ℝ) ≤ δ * (T : ℝ) / (q : ℝ) + 1 := by
      dsimp only [zs]
      refine card_progression_in_real_interval_le hq1 (by positivity) ?_
      have hexps : Real.exp (s q) = t q / (T : ℝ) := by
        dsimp only [s]; exact Real.exp_log (div_pos htq_pos hTR_pos)
      have hw : (T : ℝ) * Real.exp (s q + η) - (T : ℝ) * Real.exp (s q - η) =
          (T : ℝ) * Real.exp (s q) * (Real.exp η - Real.exp (-η)) := by
        rw [Real.exp_add, sub_eq_add_neg (s q) η, Real.exp_add]
        ring
      rw [hw, hexps, mul_div_cancel₀ _ hTR_pos.ne']
      have hdiff := exp_sub_exp_neg_le_three_mul hη0.le (by linarith [hη_le])
      have hdiff_nn : 0 ≤ Real.exp η - Real.exp (-η) := by
        have : Real.exp (-η) ≤ Real.exp η := Real.exp_le_exp.mpr (by linarith)
        linarith
      dsimp only [η] at hdiff
      calc
        t q * (Real.exp η - Real.exp (-η))
          ≤ ((T : ℝ) / 2) * (3 * (δ / 2)) :=
            mul_le_mul ht2 hdiff hdiff_nn (by positivity)
        _ ≤ δ * (T : ℝ) := by nlinarith
    have hsum_zA :
        (∑ n ∈ (Finset.Icc 1 T).filter (fun n => q ∣ (T - n)),
            if n ∈ zA then (1 : ℝ) else 0) = (zA.card : ℝ) := by
      rw [← Finset.sum_filter]
      have hfeq : ((Finset.Icc 1 T).filter (fun n => q ∣ (T - n))).filter (fun n => n ∈ zA) = zA := by
        ext n
        simp only [Finset.mem_filter, zA]
        tauto
      rw [hfeq, Finset.sum_const, nsmul_eq_mul, mul_one]
    have hsum_zs :
        (∑ n ∈ (Finset.Icc 1 T).filter (fun n => q ∣ (T - n)),
            if n ∈ zs then (1 : ℝ) else 0) = (zs.card : ℝ) := by
      rw [← Finset.sum_filter]
      have hfeq : ((Finset.Icc 1 T).filter (fun n => q ∣ (T - n))).filter (fun n => n ∈ zs) = zs := by
        ext n
        simp only [Finset.mem_filter, zs]
        tauto
      rw [hfeq, Finset.sum_const, nsmul_eq_mul, mul_one]
    calc
      ∑ n ∈ (Finset.Icc 1 T).filter (fun n => q ∣ (T - n)),
          ‖a n * ((if A < Real.log ((n : ℝ) / (T : ℝ)) ∧
              Real.log ((n : ℝ) / (T : ℝ)) ≤ s q then (1 : ℝ) else 0 : ℝ) : ℂ) -
            a n * ((trapezoidStep A (s q) η (Real.log ((n : ℝ) / (T : ℝ))) : ℝ) : ℂ)‖
        ≤ ∑ n ∈ (Finset.Icc 1 T).filter (fun n => q ∣ (T - n)),
            B * ((if n ∈ zA then (1 : ℝ) else 0) + (if n ∈ zs then (1 : ℝ) else 0)) :=
          Finset.sum_le_sum hterm_le
      _ = B * ((zA.card : ℝ) + (zs.card : ℝ)) := by
          rw [← Finset.mul_sum, Finset.sum_add_distrib, hsum_zA, hsum_zs]
      _ ≤ B * ((δ * (T : ℝ) / (q : ℝ) + 1) + (δ * (T : ℝ) / (q : ℝ) + 1)) :=
          mul_le_mul_of_nonneg_left (add_le_add hzA_card hzs_card) hB
      _ = 2 * B * (δ * (T : ℝ) / (q : ℝ) + 1) := by ring
  -- Step 2: Represent `smoothSum q` by exact Fourier inversion and apply the common envelope
  let W : ℝ := V / (2 * Real.pi)
  have hpi : 0 < Real.pi := Real.pi_pos
  have hW_pos : 0 < W := div_pos (lt_of_lt_of_le zero_lt_one hV) (by positivity)
  have hsmooth_per_q : ∀ q ∈ Qset,
      ‖smoothSum q‖ ≤
        (∫ w in Set.Icc (-W) W,
            mellinFreqEnvelopeW δ w * ‖mellinRootSum T a q (2 * Real.pi * w)‖) +
          ∫ w in (Set.Icc (-W) W)ᶜ,
            (1 / (Real.pi ^ 2 * δ * w ^ 2)) * ‖mellinRootSum T a q (2 * Real.pi * w)‖ := by
    intro q hq
    obtain ⟨hAsq, hsq1⟩ := hs_range q hq
    have hint_F : Integrable (𝓕 (trapezoidStepC A (s q) η)) :=
      integrable_fourier_trapezoidStepC hAsq hη0
    have hinv_sum :
        smoothSum q =
          ∫ w : ℝ, 𝓕 (trapezoidStepC A (s q) η) w * mellinRootSum T a q (2 * Real.pi * w) := by
      dsimp only [smoothSum, mellinRootSum]
      have hterm_int : ∀ n ∈ (Finset.Icc 1 T).filter (fun n => q ∣ (T - n)),
          Integrable (fun w : ℝ =>
            a n * (Complex.exp (((2 * Real.pi * w * Real.log ((n : ℝ) / (T : ℝ)) : ℝ) : ℂ) *
                Complex.I) * 𝓕 (trapezoidStepC A (s q) η) w)) := by
        intro n _
        refine (hint_F.const_mul ‖a n‖).mono' ?_ (Filter.Eventually.of_forall fun w => ?_)
        · exact (continuous_const.mul
            ((Complex.continuous_exp.comp
              ((Complex.continuous_ofReal.comp
                ((continuous_const.mul continuous_id).mul continuous_const)).mul
                continuous_const)).mul
              (VectorFourier.fourierIntegral_continuous Real.continuous_fourierChar
                (L := (innerSL ℝ (E := ℝ)).toLinearMap₁₂) (by fun_prop)
                (integrable_trapezoidStepC hAsq hη0)))).aestronglyMeasurable
        · rw [norm_mul, norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul]
      have hrew_terms :
          (∑ n ∈ (Finset.Icc 1 T).filter (fun n => q ∣ (T - n)),
              a n * ((trapezoidStep A (s q) η (Real.log ((n : ℝ) / (T : ℝ))) : ℝ) : ℂ)) =
            ∑ n ∈ (Finset.Icc 1 T).filter (fun n => q ∣ (T - n)),
              ∫ w : ℝ,
                a n * (Complex.exp (((2 * Real.pi * w * Real.log ((n : ℝ) / (T : ℝ)) : ℝ) : ℂ) *
                    Complex.I) * 𝓕 (trapezoidStepC A (s q) η) w) := by
        refine Finset.sum_congr rfl fun n _ => ?_
        rw [trapezoidStep_fourierInv_eq hAsq hη0, MeasureTheory.integral_const_mul]
      rw [hrew_terms, ← MeasureTheory.integral_finset_sum _ hterm_int]
      refine integral_congr_ae (Filter.Eventually.of_forall fun w => ?_)
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun n _ => by ring
    -- Integrability of `w ↦ ‖𝓕 (...) w‖ * ‖F_q(2π w)‖`
    have hFq_cont : Continuous (fun w : ℝ => ‖mellinRootSum T a q (2 * Real.pi * w)‖) := by
      unfold mellinRootSum
      refine continuous_norm.comp (continuous_finset_sum _ fun n _ => continuous_const.mul ?_)
      exact Complex.continuous_exp.comp
        ((Complex.continuous_ofReal.comp
          ((continuous_const.mul continuous_id).mul continuous_const)).mul continuous_const)
    have hFq_bdd : ∀ w : ℝ,
        ‖mellinRootSum T a q (2 * Real.pi * w)‖ ≤ B * ((T : ℝ) + 1) := by
      intro w
      unfold mellinRootSum
      refine (norm_sum_le _ _).trans ?_
      have h1 : ∀ n ∈ (Finset.Icc 1 T).filter (fun n => q ∣ (T - n)),
          ‖a n * Complex.exp ((((2 * Real.pi * w) * Real.log ((n : ℝ) / (T : ℝ)) : ℝ) : ℂ) *
              Complex.I)‖ ≤ B := by
        intro n hn
        rw [norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one]
        exact ha n (Finset.mem_filter.mp hn).1
      calc
        ∑ n ∈ (Finset.Icc 1 T).filter (fun n => q ∣ (T - n)), _
          ≤ ∑ _n ∈ (Finset.Icc 1 T).filter (fun n => q ∣ (T - n)), B := Finset.sum_le_sum h1
        _ = ((((Finset.Icc 1 T).filter (fun n => q ∣ (T - n))).card : ℕ) : ℝ) * B := by
            rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ ((T : ℝ) + 1) * B := by
            refine mul_le_mul_of_nonneg_right ?_ hB
            have hle : ((Finset.Icc 1 T).filter (fun n => q ∣ (T - n))).card ≤ T := by
              calc
                ((Finset.Icc 1 T).filter _).card ≤ (Finset.Icc 1 T).card :=
                  Finset.card_filter_le _ _
                _ = T := by rw [Nat.card_Icc]; omega
            have hleR : ((((Finset.Icc 1 T).filter _).card : ℕ) : ℝ) ≤ (T : ℝ) := by
              exact_mod_cast hle
            linarith
        _ = B * ((T : ℝ) + 1) := mul_comm _ _
    have hint_prod : Integrable (fun w : ℝ =>
        ‖𝓕 (trapezoidStepC A (s q) η) w‖ * ‖mellinRootSum T a q (2 * Real.pi * w)‖) := by
      refine (hint_F.norm.const_mul (B * ((T : ℝ) + 1))).mono' ?_
        (Filter.Eventually.of_forall fun w => ?_)
      · exact ((continuous_norm.comp
          (VectorFourier.fourierIntegral_continuous Real.continuous_fourierChar
            (L := (innerSL ℝ (E := ℝ)).toLinearMap₁₂) (by fun_prop)
            (integrable_trapezoidStepC hAsq hη0))).mul hFq_cont).aestronglyMeasurable
      · rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (norm_nonneg _) (norm_nonneg _)),
          mul_comm _ ‖𝓕 _ w‖]
        exact mul_le_mul_of_nonneg_left (hFq_bdd w) (norm_nonneg _)
    rw [hinv_sum]
    have hnorm_int :
        ‖∫ w : ℝ, 𝓕 (trapezoidStepC A (s q) η) w * mellinRootSum T a q (2 * Real.pi * w)‖ ≤
          ∫ w : ℝ, ‖𝓕 (trapezoidStepC A (s q) η) w‖ * ‖mellinRootSum T a q (2 * Real.pi * w)‖ := by
      simpa only [norm_mul] using
        (norm_integral_le_integral_norm fun w : ℝ =>
          𝓕 (trapezoidStepC A (s q) η) w * mellinRootSum T a q (2 * Real.pi * w))
    rw [← MeasureTheory.integral_add_compl measurableSet_Icc hint_prod] at hnorm_int
    refine hnorm_int.trans (add_le_add ?_ ?_)
    · refine MeasureTheory.setIntegral_mono_on
        hint_prod.integrableOn
        (((continuous_mellinFreqEnvelopeW hδ0 hδ1).mul hFq_cont).integrableOn_Icc)
        measurableSet_Icc fun w _ => ?_
      exact mul_le_mul_of_nonneg_right
        (norm_fourier_trapezoidStep_le_envelope hAsq hsq1 hδ0 w) (norm_nonneg _)
    · have hint_tail_maj : IntegrableOn
          (fun w : ℝ => (1 / (Real.pi ^ 2 * δ * w ^ 2)) * ‖mellinRootSum T a q (2 * Real.pi * w)‖)
          ((Set.Icc (-W) W)ᶜ) := by
        have hinv_compl := (integrableOn_compl_Icc_inv_sq hW_pos).1
        have hmaj : IntegrableOn
            (fun w : ℝ => ((B * ((T : ℝ) + 1)) / (Real.pi ^ 2 * δ)) * (1 / w ^ 2))
            ((Set.Icc (-W) W)ᶜ) := hinv_compl.const_mul _
        have haes : AEStronglyMeasurable
            (fun w : ℝ => (1 / (Real.pi ^ 2 * δ * w ^ 2)) * ‖mellinRootSum T a q (2 * Real.pi * w)‖)
            (volume.restrict ((Set.Icc (-W) W)ᶜ)) := by
          have hc1 : ContinuousOn (fun w : ℝ => 1 / (Real.pi ^ 2 * δ * w ^ 2)) ((Set.Icc (-W) W)ᶜ) := by
            refine continuousOn_const.div (continuousOn_const.mul (continuousOn_id.pow 2)) ?_
            intro w hw
            have hw_ne : w ≠ 0 := fun h0 => hw ⟨by linarith, by linarith⟩
            have : 0 < w ^ 2 := sq_pos_of_ne_zero hw_ne
            positivity
          exact (hc1.mul hFq_cont.continuousOn).aestronglyMeasurable measurableSet_Icc.compl
        refine hmaj.mono' haes (Filter.Eventually.of_forall fun w => ?_)
        rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
        calc
          (1 / (Real.pi ^ 2 * δ * w ^ 2)) * ‖mellinRootSum T a q (2 * Real.pi * w)‖
            ≤ (1 / (Real.pi ^ 2 * δ * w ^ 2)) * (B * ((T : ℝ) + 1)) :=
              mul_le_mul_of_nonneg_left (hFq_bdd w) (by positivity)
          _ = ((B * ((T : ℝ) + 1)) / (Real.pi ^ 2 * δ)) * (1 / w ^ 2) := by ring
      refine MeasureTheory.setIntegral_mono_on
        hint_prod.integrableOn hint_tail_maj measurableSet_Icc.compl fun w hw => ?_
      have hw_ne : w ≠ 0 := fun h0 => hw ⟨by rw [h0]; linarith, by rw [h0]; linarith⟩
      exact mul_le_mul_of_nonneg_right
        ((norm_fourier_trapezoidStep_le hAsq hsq1 hδ0).2.2 w hw_ne) (norm_nonneg _)
  -- Step 3: Sum over `q ∈ Qset`, pull `Qset`-sum inside both integrals, and apply bulk/tail bounds
  have htri_all :
      (∑ q ∈ Qset,
          ‖∑ n ∈ (Finset.Icc 1 T).filter
              (fun n => (T : ℝ) / 4 < (n : ℝ) ∧ (n : ℝ) ≤ t q ∧ q ∣ (T - n)), a n‖) ≤
        (∑ q ∈ Qset, ‖smoothSum q‖) +
          2 * B * (δ * (T : ℝ) * harmonicSum Q + (Qset.card : ℝ)) := by
    have h1 : ∀ q ∈ Qset,
        ‖∑ n ∈ (Finset.Icc 1 T).filter
            (fun n => (T : ℝ) / 4 < (n : ℝ) ∧ (n : ℝ) ≤ t q ∧ q ∣ (T - n)), a n‖ ≤
          ‖smoothSum q‖ + 2 * B * (δ * (T : ℝ) / (q : ℝ) + 1) := by
      intro q hq
      have htr := norm_sub_rev
        (∑ n ∈ (Finset.Icc 1 T).filter
            (fun n => (T : ℝ) / 4 < (n : ℝ) ∧ (n : ℝ) ≤ t q ∧ q ∣ (T - n)), a n)
        (smoothSum q)
      have hle := norm_add_le
        ((∑ n ∈ (Finset.Icc 1 T).filter
            (fun n => (T : ℝ) / 4 < (n : ℝ) ∧ (n : ℝ) ≤ t q ∧ q ∣ (T - n)), a n) - smoothSum q)
        (smoothSum q)
      rw [sub_add_cancel] at hle
      linarith [hle, htrans_per_q q hq]
    calc
      ∑ q ∈ Qset, _
        ≤ ∑ q ∈ Qset, (‖smoothSum q‖ + 2 * B * (δ * (T : ℝ) / (q : ℝ) + 1)) :=
          Finset.sum_le_sum h1
      _ = (∑ q ∈ Qset, ‖smoothSum q‖) +
            2 * B * (δ * (T : ℝ) * (∑ q ∈ Qset, 1 / (q : ℝ)) + (Qset.card : ℝ)) := by
          rw [Finset.sum_add_distrib]
          congr 1
          simp_rw [mul_add, Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul,
            div_eq_mul_one_div, ← mul_assoc, ← Finset.mul_sum]
          ring
      _ ≤ (∑ q ∈ Qset, ‖smoothSum q‖) +
            2 * B * (δ * (T : ℝ) * harmonicSum Q + (Qset.card : ℝ)) := by
          have hsub_harm : (∑ q ∈ Qset, 1 / (q : ℝ)) ≤ harmonicSum Q :=
            Finset.sum_le_sum_of_subset_of_nonneg hQsub fun _ _ _ => by positivity
          refine add_le_add_left (mul_le_mul_of_nonneg_left ?_ (by positivity)) _
          exact add_le_add_right (mul_le_mul_of_nonneg_left hsub_harm (by positivity)) _
  -- Bound `∑_{q ∈ Qset} ‖smoothSum q‖`
  let Msup : ℝ := sSup (mellinRootProfile T a Qset '' Set.Icc (-V) V)
  have hG_cont : Continuous (mellinRootProfile T a Qset) := continuous_mellinRootProfile T a Qset
  have hG_bdd : BddAbove (mellinRootProfile T a Qset '' Set.Icc (-V) V) :=
    (isCompact_Icc.image hG_cont).bddAbove
  have hMsup_nn : 0 ≤ Msup := by
    have h0_mem : (0 : ℝ) ∈ Set.Icc (-V) V := ⟨by linarith, by linarith⟩
    have hG0_nn : 0 ≤ mellinRootProfile T a Qset 0 :=
      Finset.sum_nonneg fun _ _ => norm_nonneg _
    exact hG0_nn.trans (le_csSup hG_bdd ⟨0, h0_mem, rfl⟩)
  have hbulk_sum :
      (∑ q ∈ Qset,
          ∫ w in Set.Icc (-W) W,
            mellinFreqEnvelopeW δ w * ‖mellinRootSum T a q (2 * Real.pi * w)‖) ≤
        2 * Real.log (2 / δ) * Msup := by
    have hint_q : ∀ q ∈ Qset, IntegrableOn
        (fun w : ℝ => mellinFreqEnvelopeW δ w * ‖mellinRootSum T a q (2 * Real.pi * w)‖)
        (Set.Icc (-W) W) := by
      intro q _
      refine ((continuous_mellinFreqEnvelopeW hδ0 hδ1).mul ?_).integrableOn_Icc
      unfold mellinRootSum
      refine continuous_norm.comp (continuous_finset_sum _ fun n _ => continuous_const.mul ?_)
      exact Complex.continuous_exp.comp
        ((Complex.continuous_ofReal.comp
          ((continuous_const.mul continuous_id).mul continuous_const)).mul continuous_const)
    rw [← MeasureTheory.integral_finset_sum Qset hint_q]
    have hrew :
        (∫ w in Set.Icc (-W) W,
            ∑ q ∈ Qset, mellinFreqEnvelopeW δ w * ‖mellinRootSum T a q (2 * Real.pi * w)‖) =
          ∫ w in Set.Icc (-W) W, mellinFreqEnvelopeW δ w * mellinRootProfile T a Qset (2 * Real.pi * w) := by
      refine integral_congr_ae (Filter.Eventually.of_forall fun w => ?_)
      rw [← Finset.mul_sum]
      rfl
    rw [hrew]
    have hmono :
        (∫ w in Set.Icc (-W) W,
            mellinFreqEnvelopeW δ w * mellinRootProfile T a Qset (2 * Real.pi * w)) ≤
          ∫ w in Set.Icc (-W) W, mellinFreqEnvelopeW δ w * Msup := by
      refine MeasureTheory.setIntegral_mono_on
        (((continuous_mellinFreqEnvelopeW hδ0 hδ1).mul
          (hG_cont.comp (continuous_const.mul continuous_id))).integrableOn_Icc)
        (((continuous_mellinFreqEnvelopeW hδ0 hδ1).mul continuous_const).integrableOn_Icc)
        measurableSet_Icc fun w hw => ?_
      have hv_mem : 2 * Real.pi * w ∈ Set.Icc (-V) V := by
        rcases hw with ⟨hw1, hw2⟩
        have h2pi_W : 2 * Real.pi * W = V := by
          dsimp only [W]; field_simp [hpi.ne']
        exact ⟨by nlinarith, by nlinarith⟩
      exact mul_le_mul_of_nonneg_left
        (le_csSup hG_bdd ⟨2 * Real.pi * w, hv_mem, rfl⟩)
        (mellinFreqEnvelopeW_nonneg hδ0 w)
    rw [MeasureTheory.integral_mul_const] at hmono
    exact hmono.trans (mul_le_mul_of_nonneg_right
      (integral_Icc_mellinFreqEnvelopeW_le hδ0 hδ1 hW_pos) hMsup_nn)
  have htail_sum :
      (∑ q ∈ Qset,
          ∫ w in (Set.Icc (-W) W)ᶜ,
            (1 / (Real.pi ^ 2 * δ * w ^ 2)) * ‖mellinRootSum T a q (2 * Real.pi * w)‖) ≤
        2 * B * (((T : ℝ) * harmonicSum Q + (Qset.card : ℝ)) / (δ * V)) := by
    have hinv_compl := integrableOn_compl_Icc_inv_sq hW_pos
    have hint_q : ∀ q ∈ Qset, IntegrableOn
        (fun w : ℝ => (1 / (Real.pi ^ 2 * δ * w ^ 2)) * ‖mellinRootSum T a q (2 * Real.pi * w)‖)
        ((Set.Icc (-W) W)ᶜ) := by
      intro q _
      have hFq_cont : Continuous (fun w : ℝ => ‖mellinRootSum T a q (2 * Real.pi * w)‖) := by
        unfold mellinRootSum
        refine continuous_norm.comp (continuous_finset_sum _ fun n _ => continuous_const.mul ?_)
        exact Complex.continuous_exp.comp
          ((Complex.continuous_ofReal.comp
            ((continuous_const.mul continuous_id).mul continuous_const)).mul continuous_const)
      have haes : AEStronglyMeasurable
          (fun w : ℝ => (1 / (Real.pi ^ 2 * δ * w ^ 2)) * ‖mellinRootSum T a q (2 * Real.pi * w)‖)
          (volume.restrict ((Set.Icc (-W) W)ᶜ)) := by
        have hc1 : ContinuousOn (fun w : ℝ => 1 / (Real.pi ^ 2 * δ * w ^ 2)) ((Set.Icc (-W) W)ᶜ) := by
          refine continuousOn_const.div (continuousOn_const.mul (continuousOn_id.pow 2)) ?_
          intro w hw
          have hw_ne : w ≠ 0 := fun h0 => hw ⟨by linarith, by linarith⟩
          have : 0 < w ^ 2 := sq_pos_of_ne_zero hw_ne
          positivity
        exact (hc1.mul hFq_cont.continuousOn).aestronglyMeasurable measurableSet_Icc.compl
      refine (hinv_compl.1.const_mul ((B * ((T : ℝ) * harmonicSum Q + (Qset.card : ℝ))) /
          (Real.pi ^ 2 * δ))).mono' haes (Filter.Eventually.of_forall fun w => ?_)
      rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
      have hle_G : ‖mellinRootSum T a q (2 * Real.pi * w)‖ ≤
          mellinRootProfile T a Qset (2 * Real.pi * w) :=
        Finset.single_le_sum (fun _ _ => norm_nonneg _) ‹q ∈ Qset›
      have htriv := mellinRootProfile_le_trivial hB ha hQsub (2 * Real.pi * w)
      calc
        (1 / (Real.pi ^ 2 * δ * w ^ 2)) * ‖mellinRootSum T a q (2 * Real.pi * w)‖
          ≤ (1 / (Real.pi ^ 2 * δ * w ^ 2)) * (B * ((T : ℝ) * harmonicSum Q + (Qset.card : ℝ))) :=
            mul_le_mul_of_nonneg_left (hle_G.trans htriv) (by positivity)
        _ = ((B * ((T : ℝ) * harmonicSum Q + (Qset.card : ℝ))) / (Real.pi ^ 2 * δ)) * (1 / w ^ 2) := by
            ring
    rw [← MeasureTheory.integral_finset_sum Qset hint_q]
    have hrew :
        (∫ w in (Set.Icc (-W) W)ᶜ,
            ∑ q ∈ Qset, (1 / (Real.pi ^ 2 * δ * w ^ 2)) * ‖mellinRootSum T a q (2 * Real.pi * w)‖) =
          ∫ w in (Set.Icc (-W) W)ᶜ,
            (1 / (Real.pi ^ 2 * δ * w ^ 2)) * mellinRootProfile T a Qset (2 * Real.pi * w) := by
      refine integral_congr_ae (Filter.Eventually.of_forall fun w => ?_)
      rw [← Finset.mul_sum]
      rfl
    rw [hrew]
    let C0 : ℝ := B * ((T : ℝ) * harmonicSum Q + (Qset.card : ℝ))
    have hC0_nn : 0 ≤ C0 := by
      dsimp only [C0]
      have hH_nn : 0 ≤ harmonicSum Q := Finset.sum_nonneg fun _ _ => by positivity
      positivity
    have hint_lhs : IntegrableOn
        (fun w : ℝ => (1 / (Real.pi ^ 2 * δ * w ^ 2)) * mellinRootProfile T a Qset (2 * Real.pi * w))
        ((Set.Icc (-W) W)ᶜ) := by
      have hs := Integrable.finset_sum Qset fun q hq => hint_q q hq
      refine hs.congr_fun (fun w _ => ?_) measurableSet_Icc.compl
      rw [← Finset.mul_sum]; rfl
    have hmono :
        (∫ w in (Set.Icc (-W) W)ᶜ,
            (1 / (Real.pi ^ 2 * δ * w ^ 2)) * mellinRootProfile T a Qset (2 * Real.pi * w)) ≤
          ∫ w in (Set.Icc (-W) W)ᶜ, ((C0 / (Real.pi ^ 2 * δ)) * (1 / w ^ 2)) := by
      refine MeasureTheory.setIntegral_mono_on
        hint_lhs (hinv_compl.1.const_mul _) measurableSet_Icc.compl fun w _ => ?_
      calc
        (1 / (Real.pi ^ 2 * δ * w ^ 2)) * mellinRootProfile T a Qset (2 * Real.pi * w)
          ≤ (1 / (Real.pi ^ 2 * δ * w ^ 2)) * C0 :=
            mul_le_mul_of_nonneg_left (mellinRootProfile_le_trivial hB ha hQsub _) (by positivity)
        _ = (C0 / (Real.pi ^ 2 * δ)) * (1 / w ^ 2) := by ring
    rw [MeasureTheory.integral_const_mul, hinv_compl.2] at hmono
    have hval : (C0 / (Real.pi ^ 2 * δ)) * (2 / W) = (4 / Real.pi) * (C0 / (δ * V)) := by
      dsimp only [W]
      have hV_ne : V ≠ 0 := (lt_of_lt_of_le zero_lt_one hV).ne'
      field_simp [hpi.ne', hδ0.ne', hV_ne]
      ring
    rw [hval] at hmono
    have h4pi_le2 : (4 / Real.pi : ℝ) ≤ 2 := by
      rw [div_le_iff₀ hpi]
      linarith [Real.pi_gt_three]
    have hquot_nn : 0 ≤ C0 / (δ * V) := div_nonneg hC0_nn (by positivity)
    calc
      (∫ w in (Set.Icc (-W) W)ᶜ,
          (1 / (Real.pi ^ 2 * δ * w ^ 2)) * mellinRootProfile T a Qset (2 * Real.pi * w))
        ≤ (4 / Real.pi) * (C0 / (δ * V)) := hmono
      _ ≤ 2 * (C0 / (δ * V)) := mul_le_mul_of_nonneg_right h4pi_le2 hquot_nn
      _ = 2 * B * (((T : ℝ) * harmonicSum Q + (Qset.card : ℝ)) / (δ * V)) := by
          dsimp only [C0]; ring
  have hsmooth_all :
      (∑ q ∈ Qset, ‖smoothSum q‖) ≤
        2 * Real.log (2 / δ) * Msup +
          2 * B * (((T : ℝ) * harmonicSum Q + (Qset.card : ℝ)) / (δ * V)) := by
    calc
      (∑ q ∈ Qset, ‖smoothSum q‖)
        ≤ (∑ q ∈ Qset,
              ∫ w in Set.Icc (-W) W,
                mellinFreqEnvelopeW δ w * ‖mellinRootSum T a q (2 * Real.pi * w)‖) +
            (∑ q ∈ Qset,
              ∫ w in (Set.Icc (-W) W)ᶜ,
                (1 / (Real.pi ^ 2 * δ * w ^ 2)) * ‖mellinRootSum T a q (2 * Real.pi * w)‖) := by
          rw [← Finset.sum_add_distrib]
          exact Finset.sum_le_sum hsmooth_per_q
      _ ≤ 2 * Real.log (2 / δ) * Msup +
            2 * B * (((T : ℝ) * harmonicSum Q + (Qset.card : ℝ)) / (δ * V)) :=
          add_le_add hbulk_sum htail_sum
  dsimp only [Msup] at hsmooth_all
  linarith [htri_all, hsmooth_all]

/-! ## §3. Multiplicative Schreier Divisor Refinement `τ_m(u) τ_n(u) ≤ τ_{m n}(u)` -/

/-- `k`-fold ordered divisor multiplicity `τ_k(u)`: the number of `k`-tuples of divisors of `u`
whose product equals `u`. -/
def natMultiDivisorCount (k u : ℕ) : ℕ :=
  ((Finset.univ : Finset (Fin k → {d : ℕ // d ∈ u.divisors})).filter
    (fun f => (∏ i : Fin k, (f i).1) = u)).card

private def rowRem (a : ℕ) (b : ℕ → ℕ) : ℕ → ℕ
  | 0 => a
  | j + 1 => rowRem a b j / Nat.gcd (rowRem a b j) (b j)

private def rowEntry (a : ℕ) (b : ℕ → ℕ) (j : ℕ) : ℕ :=
  Nat.gcd (rowRem a b j) (b j)

private lemma rowEntry_mul_rowRem_succ (a : ℕ) (b : ℕ → ℕ) (j : ℕ) :
    rowEntry a b j * rowRem a b (j + 1) = rowRem a b j :=
  Nat.mul_div_cancel' (Nat.gcd_dvd_left _ _)

private lemma prod_rowEntry_mul_rowRem (a : ℕ) (b : ℕ → ℕ) :
    ∀ n : ℕ, (∏ j ∈ Finset.range n, rowEntry a b j) * rowRem a b n = a
  | 0 => by simp [rowRem]
  | n + 1 => by
      rw [Finset.prod_range_succ, mul_assoc, rowEntry_mul_rowRem_succ,
        prod_rowEntry_mul_rowRem a b n]

private lemma rowEntry_dvd_b (a : ℕ) (b : ℕ → ℕ) (j : ℕ) :
    rowEntry a b j ∣ b j :=
  Nat.gcd_dvd_right _ _

private lemma rowRem_pos {a : ℕ} (ha : 0 < a) (b : ℕ → ℕ) :
    ∀ n : ℕ, 0 < rowRem a b n := by
  intro n
  have h := prod_rowEntry_mul_rowRem a b n
  by_contra h0
  rw [Nat.eq_zero_of_not_pos h0, mul_zero] at h
  omega

private lemma Ico_zero_eq_range' (n : ℕ) : Finset.Ico 0 n = Finset.range n := by
  ext l
  simp only [Finset.mem_Ico, Finset.mem_range]
  omega

private lemma Ico_eq_insert_left {j n : ℕ} (hjn : j < n) :
    Finset.Ico j n = insert j (Finset.Ico (j + 1) n) := by
  ext l
  simp only [Finset.mem_Ico, Finset.mem_insert]
  omega

private lemma rowRem_dvd_prod_Ico {a : ℕ} (ha : 0 < a) {b : ℕ → ℕ} {n : ℕ}
    (hb : ∀ j < n, 0 < b j) (hdvd : a ∣ ∏ j ∈ Finset.range n, b j) :
    ∀ k ≤ n, rowRem a b k ∣ ∏ j ∈ Finset.Ico k n, b j := by
  intro k hk
  induction k with
  | zero =>
    rw [Ico_zero_eq_range']
    exact hdvd
  | succ j ih =>
    have hj_lt : j < n := Nat.lt_of_succ_le hk
    have hih := ih (Nat.le_of_lt hj_lt)
    rw [Ico_eq_insert_left hj_lt, Finset.prod_insert (by simp)] at hih
    let r : ℕ := rowRem a b j
    let g : ℕ := Nat.gcd r (b j)
    have hr_pos : 0 < r := rowRem_pos ha b j
    have hg_pos : 0 < g := Nat.gcd_pos_of_pos_left (b j) hr_pos
    have hcop : Nat.Coprime (r / g) (b j / g) := Nat.coprime_div_gcd_div_gcd hg_pos
    have hr_eq : g * (r / g) = r := Nat.mul_div_cancel' (Nat.gcd_dvd_left r (b j))
    have hb_eq : g * (b j / g) = b j := Nat.mul_div_cancel' (Nat.gcd_dvd_right r (b j))
    have hmul_dvd : g * (r / g) ∣ g * ((b j / g) * ∏ l ∈ Finset.Ico (j + 1) n, b l) := by
      rw [hr_eq, ← mul_assoc, hb_eq]
      exact hih
    have hdvd_reduced : r / g ∣ (b j / g) * ∏ l ∈ Finset.Ico (j + 1) n, b l :=
      (Nat.mul_dvd_mul_iff_left hg_pos).mp hmul_dvd
    exact hcop.dvd_of_dvd_mul_left hdvd_reduced

private lemma prod_rowEntry_eq {a : ℕ} (ha : 0 < a) {b : ℕ → ℕ} {n : ℕ}
    (hb : ∀ j < n, 0 < b j) (hdvd : a ∣ ∏ j ∈ Finset.range n, b j) :
    (∏ j ∈ Finset.range n, rowEntry a b j) = a := by
  have hd1 : rowRem a b n ∣ 1 := by
    simpa using rowRem_dvd_prod_Ico ha hb hdvd n le_rfl
  have heq1 : rowRem a b n = 1 := Nat.eq_one_of_dvd_one hd1
  have hmul := prod_rowEntry_mul_rowRem a b n
  rwa [heq1, mul_one] at hmul

private def colRem (a b : ℕ → ℕ) : ℕ → ℕ → ℕ
  | 0, j => b j
  | i + 1, j => colRem a b i j / rowEntry (a i) (colRem a b i) j

private def transportEntry (a b : ℕ → ℕ) (i j : ℕ) : ℕ :=
  rowEntry (a i) (colRem a b i) j

private lemma transportEntry_mul_colRem_succ (a b : ℕ → ℕ) (i j : ℕ) :
    transportEntry a b i j * colRem a b (i + 1) j = colRem a b i j :=
  Nat.mul_div_cancel' (rowEntry_dvd_b (a i) (colRem a b i) j)

private lemma prod_transportEntry_mul_colRem (a b : ℕ → ℕ) (j : ℕ) :
    ∀ m : ℕ, (∏ i ∈ Finset.range m, transportEntry a b i j) * colRem a b m j = b j
  | 0 => by simp [colRem]
  | m + 1 => by
      rw [Finset.prod_range_succ, mul_assoc, transportEntry_mul_colRem_succ,
        prod_transportEntry_mul_colRem a b j m]

private lemma colRem_pos {a b : ℕ → ℕ} {n : ℕ} (hb : ∀ j < n, 0 < b j) :
    ∀ (i : ℕ) {j : ℕ}, j < n → 0 < colRem a b i j := by
  intro i j hj
  have h := prod_transportEntry_mul_colRem a b j i
  have hbj := hb j hj
  by_contra h0
  rw [Nat.eq_zero_of_not_pos h0, mul_zero] at h
  omega

private lemma transport_row_and_colRem_invariant {a b : ℕ → ℕ} {m n : ℕ}
    (ha : ∀ i < m, 0 < a i) (hb : ∀ j < n, 0 < b j)
    (hprod : (∏ i ∈ Finset.range m, a i) = ∏ j ∈ Finset.range n, b j) :
    ∀ k ≤ m,
      (∏ i ∈ Finset.Ico k m, a i) = ∏ j ∈ Finset.range n, colRem a b k j := by
  intro k hk
  induction k with
  | zero =>
    rw [Ico_zero_eq_range']
    simpa only [colRem] using hprod
  | succ i ih =>
    have hi_lt : i < m := Nat.lt_of_succ_le hk
    have hih := ih (Nat.le_of_lt hi_lt)
    rw [Ico_eq_insert_left hi_lt, Finset.prod_insert (by simp)] at hih
    have hai_pos : 0 < a i := ha i hi_lt
    have hcol_pos : ∀ j < n, 0 < colRem a b i j := fun j hj => colRem_pos hb i hj
    have hdvd_i : a i ∣ ∏ j ∈ Finset.range n, colRem a b i j :=
      ⟨∏ l ∈ Finset.Ico (i + 1) m, a l, hih.symm⟩
    have hrow : (∏ j ∈ Finset.range n, transportEntry a b i j) = a i :=
      prod_rowEntry_eq hai_pos hcol_pos hdvd_i
    have hmul_eq :
        a i * (∏ j ∈ Finset.range n, colRem a b (i + 1) j) =
          a i * ∏ l ∈ Finset.Ico (i + 1) m, a l := by
      calc
        a i * (∏ j ∈ Finset.range n, colRem a b (i + 1) j)
          = (∏ j ∈ Finset.range n, transportEntry a b i j) *
              (∏ j ∈ Finset.range n, colRem a b (i + 1) j) := by rw [hrow]
        _ = ∏ j ∈ Finset.range n, (transportEntry a b i j * colRem a b (i + 1) j) :=
              Finset.prod_mul_distrib.symm
        _ = ∏ j ∈ Finset.range n, colRem a b i j := by
              refine Finset.prod_congr rfl fun j _ => transportEntry_mul_colRem_succ a b i j
        _ = a i * ∏ l ∈ Finset.Ico (i + 1) m, a l := hih.symm
    exact (Nat.mul_right_inj hai_pos.ne').mp hmul_eq.symm

private lemma transportEntry_margins {a b : ℕ → ℕ} {m n : ℕ}
    (ha : ∀ i < m, 0 < a i) (hb : ∀ j < n, 0 < b j)
    (hprod : (∏ i ∈ Finset.range m, a i) = ∏ j ∈ Finset.range n, b j) :
    (∀ i < m, (∏ j ∈ Finset.range n, transportEntry a b i j) = a i) ∧
      (∀ j < n, (∏ i ∈ Finset.range m, transportEntry a b i j) = b j) := by
  refine ⟨?_, ?_⟩
  · intro i hi
    have hinv := transport_row_and_colRem_invariant ha hb hprod i (Nat.le_of_lt hi)
    rw [Ico_eq_insert_left hi, Finset.prod_insert (by simp)] at hinv
    exact prod_rowEntry_eq (ha i hi) (fun j hj => colRem_pos hb i hj) ⟨_, hinv.symm⟩
  · intro j hj
    have hinv_m := transport_row_and_colRem_invariant ha hb hprod m le_rfl
    simp only [Finset.Ico_self, Finset.prod_empty] at hinv_m
    have hd1 : colRem a b m j ∣ 1 := by
      rw [hinv_m]
      exact Finset.dvd_prod_of_mem _ (Finset.mem_range.mpr hj)
    have heq1 : colRem a b m j = 1 := Nat.eq_one_of_dvd_one hd1
    have hmul := prod_transportEntry_mul_colRem a b j m
    rwa [heq1, mul_one] at hmul

/-- **Multiplicative Schreier Divisor Refinement Inequality (`τ_m(u) τ_n(u) ≤ τ_{m n}(u)`):**
for all `m, n : ℕ` and every positive integer `u ≥ 1`,
`natMultiDivisorCount m u * natMultiDivisorCount n u ≤ natMultiDivisorCount (m * n) u`. -/
theorem natMultiDivisorCount_mul_le (m n : ℕ) {u : ℕ} (hu : 1 ≤ u) :
    natMultiDivisorCount m u * natMultiDivisorCount n u ≤ natMultiDivisorCount (m * n) u := by
  unfold natMultiDivisorCount
  let Dm : Finset (Fin m → {d : ℕ // d ∈ u.divisors}) :=
    Finset.univ.filter (fun f => (∏ i : Fin m, (f i).1) = u)
  let Dn : Finset (Fin n → {d : ℕ // d ∈ u.divisors}) :=
    Finset.univ.filter (fun g => (∏ j : Fin n, (g j).1) = u)
  let Dmn : Finset (Fin (m * n) → {d : ℕ // d ∈ u.divisors}) :=
    Finset.univ.filter (fun h => (∏ k : Fin (m * n), (h k).1) = u)
  change Dm.card * Dn.card ≤ Dmn.card
  rw [← Finset.card_product]
  let extFin : ∀ {k : ℕ}, (Fin k → {d : ℕ // d ∈ u.divisors}) → (ℕ → ℕ) :=
    fun {k} f idx => if h : idx < k then (f ⟨idx, h⟩).1 else 1
  have hprod_fin : ∀ {k : ℕ} (g : ℕ → ℕ),
      (∏ i : Fin k, g i.1) = ∏ idx ∈ Finset.range k, g idx := by
    intro k g
    refine Finset.prod_bij (fun (i : Fin k) _ => i.1) ?_ ?_ ?_ ?_
    · intro i _; exact Finset.mem_range.mpr i.2
    · intro i₁ _ i₂ _ h; exact Fin.ext h
    · intro idx hidx; exact ⟨⟨idx, Finset.mem_range.mp hidx⟩, Finset.mem_univ _, rfl⟩
    · intro _ _; rfl
  have hprod_ext : ∀ {k : ℕ} (f : Fin k → {d : ℕ // d ∈ u.divisors}),
      (∏ idx ∈ Finset.range k, extFin f idx) = ∏ i : Fin k, (f i).1 := by
    intro k f
    rw [← hprod_fin]
    refine Finset.prod_congr rfl fun i _ => ?_
    dsimp only [extFin]
    rw [dif_pos i.2]
  have hext_pos : ∀ {k : ℕ} (f : Fin k → {d : ℕ // d ∈ u.divisors}) {idx : ℕ},
      idx < k → 0 < extFin f idx := by
    intro k f idx hidx
    dsimp only [extFin]
    rw [dif_pos hidx]
    exact Nat.pos_of_mem_divisors (f ⟨idx, hidx⟩).2
  have h1_mem_div : 1 ∈ u.divisors := Nat.mem_divisors.mpr ⟨one_dvd u, (by omega : u ≠ 0)⟩
  let toTuple :
      (Fin m → {d : ℕ // d ∈ u.divisors}) × (Fin n → {d : ℕ // d ∈ u.divisors}) →
        (Fin (m * n) → {d : ℕ // d ∈ u.divisors}) :=
    fun fg k =>
      let ij := finProdFinEquiv.symm k
      let val := transportEntry (extFin fg.1) (extFin fg.2) ij.1.1 ij.2.1
      if hmem : val ∈ u.divisors then ⟨val, hmem⟩ else ⟨1, h1_mem_div⟩
  have htoTuple_spec : ∀ fg ∈ Dm ×ˢ Dn,
      (∀ (i : Fin m) (j : Fin n),
        (toTuple fg (finProdFinEquiv (i, j))).1 =
          transportEntry (extFin fg.1) (extFin fg.2) i.1 j.1) ∧
      toTuple fg ∈ Dmn := by
    intro fg hfg
    rcases Finset.mem_product.mp hfg with ⟨hf, hg⟩
    have hf_prod : (∏ i : Fin m, (fg.1 i).1) = u := (Finset.mem_filter.mp hf).2
    have hg_prod : (∏ j : Fin n, (fg.2 j).1) = u := (Finset.mem_filter.mp hg).2
    have hext_eq :
        (∏ i ∈ Finset.range m, extFin fg.1 i) = ∏ j ∈ Finset.range n, extFin fg.2 j := by
      rw [hprod_ext fg.1, hprod_ext fg.2, hf_prod, hg_prod]
    obtain ⟨hrows, hcols⟩ := transportEntry_margins
      (fun i hi => hext_pos fg.1 hi) (fun j hj => hext_pos fg.2 hj) hext_eq
    have hentry_mem : ∀ (i : Fin m) (j : Fin n),
        transportEntry (extFin fg.1) (extFin fg.2) i.1 j.1 ∈ u.divisors := by
      intro i j
      have hdvd_row :
          transportEntry (extFin fg.1) (extFin fg.2) i.1 j.1 ∣ (fg.1 i).1 := by
        have hr := hrows i.1 i.2
        dsimp only [extFin] at hr
        rw [dif_pos i.2] at hr
        rw [← hr]
        exact Finset.dvd_prod_of_mem _ (Finset.mem_range.mpr j.2)
      have hdvd_u : (fg.1 i).1 ∣ u := Nat.dvd_of_mem_divisors (fg.1 i).2
      exact Nat.mem_divisors.mpr ⟨hdvd_row.trans hdvd_u, (by omega : u ≠ 0)⟩
    have hval_eq : ∀ (i : Fin m) (j : Fin n),
        (toTuple fg (finProdFinEquiv (i, j))).1 =
          transportEntry (extFin fg.1) (extFin fg.2) i.1 j.1 := by
      intro i j
      dsimp only [toTuple]
      simp only [Equiv.symm_apply_apply]
      rw [dif_pos (hentry_mem i j)]
    refine ⟨hval_eq, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩⟩
    rw [← Equiv.prod_comp finProdFinEquiv (fun k => (toTuple fg k).1), Fintype.prod_prod_type]
    calc
      (∏ i : Fin m, ∏ j : Fin n, (toTuple fg (finProdFinEquiv (i, j))).1)
        = ∏ i : Fin m, ∏ j : Fin n,
            transportEntry (extFin fg.1) (extFin fg.2) i.1 j.1 := by
          refine Finset.prod_congr rfl fun i _ => Finset.prod_congr rfl fun j _ => hval_eq i j
      _ = ∏ i : Fin m, (fg.1 i).1 := by
          refine Finset.prod_congr rfl fun i _ => ?_
          rw [hprod_fin (fun j => transportEntry (extFin fg.1) (extFin fg.2) i.1 j),
            hrows i.1 i.2]
          dsimp only [extFin]
          rw [dif_pos i.2]
      _ = u := hf_prod
  refine Finset.card_le_card_of_injOn toTuple
    (fun fg hfg => (htoTuple_spec fg hfg).2) ?_
  intro fg₁ hfg₁ fg₂ hfg₂ heq
  rcases Finset.mem_product.mp hfg₁ with ⟨hf₁, hg₁⟩
  rcases Finset.mem_product.mp hfg₂ with ⟨hf₂, hg₂⟩
  have hf₁_prod : (∏ i : Fin m, (fg₁.1 i).1) = u := (Finset.mem_filter.mp hf₁).2
  have hg₁_prod : (∏ j : Fin n, (fg₁.2 j).1) = u := (Finset.mem_filter.mp hg₁).2
  have hf₂_prod : (∏ i : Fin m, (fg₂.1 i).1) = u := (Finset.mem_filter.mp hf₂).2
  have hg₂_prod : (∏ j : Fin n, (fg₂.2 j).1) = u := (Finset.mem_filter.mp hg₂).2
  obtain ⟨hrows₁, hcols₁⟩ := transportEntry_margins
    (fun i hi => hext_pos fg₁.1 hi) (fun j hj => hext_pos fg₁.2 hj)
    (by rw [hprod_ext, hprod_ext, hf₁_prod, hg₁_prod])
  obtain ⟨hrows₂, hcols₂⟩ := transportEntry_margins
    (fun i hi => hext_pos fg₂.1 hi) (fun j hj => hext_pos fg₂.2 hj)
    (by rw [hprod_ext, hprod_ext, hf₂_prod, hg₂_prod])
  have hval₁ := (htoTuple_spec fg₁ hfg₁).1
  have hval₂ := (htoTuple_spec fg₂ hfg₂).1
  have hentry_eq : ∀ (i : Fin m) (j : Fin n),
      transportEntry (extFin fg₁.1) (extFin fg₁.2) i.1 j.1 =
        transportEntry (extFin fg₂.1) (extFin fg₂.2) i.1 j.1 := by
    intro i j
    rw [← hval₁ i j, ← hval₂ i j, heq]
  apply Prod.ext
  · funext i
    apply Subtype.ext
    have hr₁ := hrows₁ i.1 i.2
    have hr₂ := hrows₂ i.1 i.2
    dsimp only [extFin] at hr₁ hr₂
    rw [dif_pos i.2] at hr₁ hr₂
    rw [← hr₁, ← hr₂, ← hprod_fin, ← hprod_fin]
    exact Finset.prod_congr rfl fun j _ => hentry_eq i j
  · funext j
    apply Subtype.ext
    have hc₁ := hcols₁ j.1 j.2
    have hc₂ := hcols₂ j.1 j.2
    dsimp only [extFin] at hc₁ hc₂
    rw [dif_pos j.2] at hc₁ hc₂
    rw [← hc₁, ← hc₂, ← hprod_fin, ← hprod_fin]
    exact Finset.prod_congr rfl fun i _ => hentry_eq i j

/-- **Squared Multi-Divisor Transport Bound (`τ_k(u)^2 ≤ τ_{k^2}(u)`):**
for every `k : ℕ` and `u ≥ 1`, `natMultiDivisorCount k u ^ 2 ≤ natMultiDivisorCount (k ^ 2) u`. -/
theorem natMultiDivisorCount_sq_le (k : ℕ) {u : ℕ} (hu : 1 ≤ u) :
    natMultiDivisorCount k u ^ 2 ≤ natMultiDivisorCount (k ^ 2) u := by
  simpa only [sq] using natMultiDivisorCount_mul_le k k hu

/-- **Twelfth-Moment Divisor Transport Bound (`τ_6(u)^2 ≤ τ_{36}(u)`):**
for every `u ≥ 1`, `natMultiDivisorCount 6 u ^ 2 ≤ natMultiDivisorCount 36 u`. -/
theorem natMultiDivisorCount_six_sq_le {u : ℕ} (hu : 1 ≤ u) :
    natMultiDivisorCount 6 u ^ 2 ≤ natMultiDivisorCount 36 u := by
  simpa using natMultiDivisorCount_sq_le 6 hu

/-- **Sixth-Moment Short-Vaughan Length Deficit vs Twelfth-Moment Repair (`ν = 1 / 10`):**
at lower Vaughan exponent `ν = 1 / 10`, the sixth-moment exponent `3 ν = 3 / 10 < 1 / 2` fails
Pólya–Vinogradov domination, whereas the twelfth-moment exponent `6 ν = 3 / 5 > 1 / 2` succeeds. -/
theorem short_vaughan_sixth_moment_exponent_deficit :
    (3 : ℝ) * (1 / 10 : ℝ) < 1 / 2 ∧ (1 / 2 : ℝ) < (6 : ℝ) * (1 / 10 : ℝ) := by
  norm_num

/-- **Arbitrary Short-Vaughan Higher-Moment Order Selection:**
for every fixed lower length exponent `ν > 0`, `k = ⌊1 / (2 ν)⌋₊ + 1 ≥ 1` satisfies
`1 / 2 < (k : ℝ) * ν`. -/
theorem exists_moment_order_for_short_vaughan {ν : ℝ} (hν : 0 < ν) :
    ∃ k : ℕ, 1 ≤ k ∧ (1 / 2 : ℝ) < (k : ℝ) * ν := by
  refine ⟨Nat.floor (1 / (2 * ν)) + 1, Nat.succ_pos _, ?_⟩
  have hlt : 1 / (2 * ν) < ((Nat.floor (1 / (2 * ν)) + 1 : ℕ) : ℝ) := by
    push_cast
    exact Nat.lt_floor_add_one (1 / (2 * ν))
  have hmul := (div_lt_iff₀ (by positivity : (0 : ℝ) < 2 * ν)).mp hlt
  linarith

#print axioms exists_disjoint_tent_packets_sup_gap
#print axioms unsmoothed_step_fourier_l1_lower_bound
#print axioms trapezoidStep_fourierInv_eq
#print axioms norm_fourier_trapezoidStep_le
#print axioms sum_root_maximal_partial_sum_le_mellin_envelope
#print axioms natMultiDivisorCount_mul_le
#print axioms natMultiDivisorCount_sq_le
#print axioms natMultiDivisorCount_six_sq_le
#print axioms short_vaughan_sixth_moment_exponent_deficit
#print axioms exists_moment_order_for_short_vaughan

end
end GaloisForLFunctions.Goldbach.Parity

