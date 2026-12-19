import GaloisForLFunctions.HTGeometry.Quantum.GaussianPath.ShallowTargets.SpreadTail.CutAverage
import GaloisForLFunctions.HTGeometry.Quantum.GaussianPath.ShallowTargets.SpreadMaximum.LateSpread

/-!
# The spread deficit has a doubly exponential tail

Each light-cone coefficient c_m(t), m = (Q, Q') with Q inside L and Q' inside A, is a
conserved diagonal part plus an off-diagonal gap sum f_m(t). The conserved parts carry
total square at most 2^{|L|}, so at a fit date of spread R

  F(t) = ∑_m |f_m(t)|² ≥ τ = (4^{|L|}(1 - 4ε²) - 2^{|L|+1})/2.

F^q is dominated by the moment majorant of cut gap products, whose long-time mean is at
most 16^q (q!)² μ^q with μ = ∑_m ∑_p |a_{m,p}|² ≤ 4^{|L|} 2^{|A|-K}. Markov's inequality
for F^q bounds the long-time density of fits by 16^q (q!)² μ^q / τ^q.

With L the first r sites and A the first K - r sites this is (q!)² (32/(2^r(1-4ε²) - 2))^q,
at most 2^{-q} once 64q² + 2 ≤ 2^r(1 - 4ε²). Choosing q of order 2^{r/2}: the dates at
which some unitary of spread K - 2r fits the evolution have density exp(-c 2^{r/2}).
No eigenvector input enters, and on the Gaussian chain this holds almost surely on
every prefix.
-/

open Filter MeasureTheory Set Topology
open scoped Matrix.Norms.L2Operator
namespace GaloisForLFunctions.HTGeometry.ShallowTargets.SpreadTail
open UntouchedSites UntouchedSites.ErrorLaw SpreadPlateau SharpOccupation SpreadMaximum
noncomputable section

private theorem norm_add_sq_le_two (x y : ℂ) : ‖x+y‖^2 ≤ 2*‖x‖^2+2*‖y‖^2 := by
  have h := norm_add_le x y
  nlinarith [mul_le_mul h h (norm_nonneg _) (by positivity), sq_nonneg (‖x‖-‖y‖)]

section Spectral
variable {S : Type*} [Fintype S] [DecidableEq S] {H : SpinMatrix S} (hH : H.IsHermitian)

/-- The image coefficient is its conserved diagonal part plus its off-diagonal gap sum. -/
theorem pauliCoeff_eq_diag_add_off (P : SpinMatrix S) (W : S → Option (Fin 3)) (t : ℝ) :
    pauliCoeff (unitaryEvolution H t*P*star (unitaryEvolution H t)) W =
      ∑ p ∈ SpreadMaximum.diagPairs, imageAmp hH P W p+offSum hH.eigenvalues (imageAmp hH P W) t := by
  rw [pauliCoeff_conj_evolution hH, offSum, SpreadMaximum.diagPairs, Finset.sum_filter,
    ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun p _ => ?_
  by_cases hp : p.1 = p.2
  · rw [if_pos hp, if_pos hp, zero_mul, add_zero, hp, sub_self, Complex.ofReal_zero, mul_zero,
      zero_mul, Complex.exp_zero, mul_one]
  · rw [if_neg hp, if_neg hp, zero_add]
    rfl

private theorem card_config_real' : (Fintype.card (S → Bool):ℝ) = (2:ℝ)^Fintype.card S := by
  rw [Fintype.card_fun, Fintype.card_bool]
  push_cast
  rfl

/-- **Amplitude mass inside A.** For unitary P the gap amplitudes of the coefficients of
U_t P U_t^* on the words inside A have total square at most 2^{|A|-N}. -/
theorem sum_normSq_imageAmp_le {P : SpinMatrix S} (hP : P ∈ unitary (SpinMatrix S))
    (A : Finset S) :
    ∑ Q : {s // s ∈ A} → Option (Fin 3), ∑ p, ‖imageAmp hH P (extendWord A Q) p‖^2 ≤
      (2:ℝ)^A.card/(2:ℝ)^Fintype.card S := by
  set V : SpinMatrix S := (hH.eigenvectorUnitary : SpinMatrix S) with hVdef
  have hV : V ∈ unitary (SpinMatrix S) := hH.eigenvectorUnitary.2
  have hPt : star V*P*V ∈ unitary (SpinMatrix S) :=
    mul_mem (mul_mem (Unitary.star_mem hV) hP) hV
  set c : ℝ := ((2:ℝ)^Fintype.card S)⁻¹ with hc
  have hcn : ‖((2:ℂ)^Fintype.card S)⁻¹‖ = c := by
    rw [norm_inv, norm_pow, Complex.norm_ofNat]
  have hamp (Q : {s // s ∈ A} → Option (Fin 3)) (p : (S → Bool) × (S → Bool)) :
      ‖imageAmp hH P (extendWord A Q) p‖^2 =
        c^2*(‖(star V*P*V) p.1 p.2‖^2*‖(star V*finitePauliMatrix (extendWord A Q)*V) p.2 p.1‖^2) := by
    rw [imageAmp, norm_mul, norm_mul, hcn]
    ring
  have htot : ∑ p : (S → Bool) × (S → Bool), ‖(star V*P*V) p.1 p.2‖^2 =
      (2:ℝ)^Fintype.card S := by
    rw [Fintype.sum_prod_type, Finset.sum_comm]
    simp only [sum_normSq_col hPt, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one]
    exact card_config_real'
  calc ∑ Q : {s // s ∈ A} → Option (Fin 3), ∑ p, ‖imageAmp hH P (extendWord A Q) p‖^2
      = ∑ p, ∑ Q : {s // s ∈ A} → Option (Fin 3), ‖imageAmp hH P (extendWord A Q) p‖^2 :=
        Finset.sum_comm
    _ ≤ ∑ p : (S → Bool) × (S → Bool), c^2*(‖(star V*P*V) p.1 p.2‖^2*(2:ℝ)^A.card) := by
        refine Finset.sum_le_sum fun p _ => ?_
        simp only [hamp]
        rw [← Finset.mul_sum, ← Finset.mul_sum]
        exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
          (sum_normSq_conj_entry_le A hV p.2 p.1) (by positivity)) (by positivity)
    _ = c^2*(2:ℝ)^A.card*∑ p : (S → Bool) × (S → Bool), ‖(star V*P*V) p.1 p.2‖^2 := by
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun p _ => by ring
    _ = (2:ℝ)^A.card/(2:ℝ)^Fintype.card S := by
        rw [htot, hc]
        field_simp

end Spectral

variable {n : ℕ}

/-- Pairs (Q, Q') of a word inside L and a word inside A. -/
abbrev WordPair (L A : Finset (Fin n)) :=
  ({s // s ∈ L} → Option (Fin 3)) × ({s // s ∈ A} → Option (Fin 3))

/-- Gap amplitudes of the coefficient on Q' of the image of Q. -/
def coneAmp (H : selfAdjoint (Register n)) (L A : Finset (Fin n)) (m : WordPair L A) :
    (Fin n → Bool) × (Fin n → Bool) → ℂ :=
  imageAmp H.2.isHermitian (finitePauliMatrix (extendWord L m.1)) (extendWord A m.2)

private theorem card_words' (L : Finset (Fin n)) :
    Fintype.card ({s // s ∈ L} → Option (Fin 3)) = 4^L.card := by
  rw [Fintype.card_fun, Fintype.card_option, Fintype.card_fin, Fintype.card_coe]

/-- **Conserved part.** The light-cone weight is at most 2^{|L|+1} plus twice the
squared off-diagonal gap sums. -/
theorem lightConeWeight_le (H : selfAdjoint (Register n)) (L A : Finset (Fin n)) (t : ℝ) :
    lightConeWeight H L A t ≤
      2*2^L.card+2*∑ m, ‖offSum H.2.isHermitian.eigenvalues (coneAmp H L A m) t‖^2 := by
  have hD : ∑ Q : {s // s ∈ L} → Option (Fin 3), ∑ Q' : {s // s ∈ A} → Option (Fin 3),
      ‖∑ p ∈ SpreadMaximum.diagPairs, imageAmp H.2.isHermitian (finitePauliMatrix (extendWord L Q))
        (extendWord A Q') p‖^2 ≤ (2:ℝ)^L.card := by
    calc _ ≤ ∑ Q : {s // s ∈ L} → Option (Fin 3),
          diagMass H.2.isHermitian (finitePauliMatrix (extendWord L Q)) :=
          Finset.sum_le_sum fun Q _ => by
            rw [← sum_normSq_diag_amp]
            exact sum_extendWord_le A (fun W => ‖∑ p ∈ SpreadMaximum.diagPairs,
              imageAmp H.2.isHermitian _ W p‖^2) fun W => by positivity
      _ ≤ _ := sum_diagMass_le H.2.isHermitian L
  unfold lightConeWeight
  rw [Fintype.sum_prod_type]
  calc _ ≤ ∑ Q : {s // s ∈ L} → Option (Fin 3), ∑ Q' : {s // s ∈ A} → Option (Fin 3),
        (2*‖∑ p ∈ SpreadMaximum.diagPairs, imageAmp H.2.isHermitian (finitePauliMatrix (extendWord L Q))
          (extendWord A Q') p‖^2+
          2*‖offSum H.2.isHermitian.eigenvalues (coneAmp H L A (Q, Q')) t‖^2) :=
        Finset.sum_le_sum fun Q _ => Finset.sum_le_sum fun Q' _ => by
          rw [pauliCoeff_eq_diag_add_off H.2.isHermitian]
          exact norm_add_sq_le_two _ _
    _ = 2*∑ Q : {s // s ∈ L} → Option (Fin 3), ∑ Q' : {s // s ∈ A} → Option (Fin 3),
          ‖∑ p ∈ SpreadMaximum.diagPairs, imageAmp H.2.isHermitian (finitePauliMatrix (extendWord L Q))
            (extendWord A Q') p‖^2+
        2*∑ Q : {s // s ∈ L} → Option (Fin 3), ∑ Q' : {s // s ∈ A} → Option (Fin 3),
          ‖offSum H.2.isHermitian.eigenvalues (coneAmp H L A (Q, Q')) t‖^2 := by
        simp only [Finset.sum_add_distrib, Finset.mul_sum]
    _ ≤ _ := by linarith [hD]

/-- **Markov step.** If B is continuous, nonnegative and at least κ > 0 at every fit date,
the fraction of fit dates is at most the window mean of B over κ. -/
theorem spreadFraction_le_of_le (H : selfAdjoint (Register n)) {R : ℕ} {ε : ℝ} {B : ℝ → ℝ}
    (hB : Continuous B) (hB0 : ∀ t, 0 ≤ B t) {κ : ℝ} (hκ : 0 < κ)
    (hfit : ∀ t ∈ spreadVisitSet H R ε, κ ≤ B t) {a T : ℝ} (hT : a < T) :
    spreadFraction H R ε a T ≤ ((∫ t in a..T, B t)/(T-a))/κ := by
  have hsub : spreadVisitSet H R ε ∩ Icc a T ⊆ {t | κ ≤ B t} ∩ Icc a T :=
    inter_subset_inter_left _ fun t ht => hfit t ht
  have h1 := measureReal_mono (μ := volume) hsub (measure_ne_top_of_subset inter_subset_right
    measure_Icc_lt_top.ne)
  have hmk := mul_meas_ge_le_integral_of_nonneg (μ := volume.restrict (Icc a T))
    (ae_of_all _ hB0) (show IntegrableOn B (Icc a T) volume from hB.integrableOn_Icc) κ
  rw [measureReal_def, Measure.restrict_apply' measurableSet_Icc, ← measureReal_def,
    integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le hT.le] at hmk
  have h2 : volume.real (spreadVisitSet H R ε ∩ Icc a T) ≤ (∫ t in a..T, B t)/κ := by
    rw [le_div_iff₀ hκ]
    calc volume.real (spreadVisitSet H R ε ∩ Icc a T)*κ
        ≤ volume.real ({t | κ ≤ B t} ∩ Icc a T)*κ := mul_le_mul_of_nonneg_right h1 hκ.le
      _ ≤ _ := by rw [mul_comm]; exact hmk
  unfold spreadFraction
  rw [div_right_comm]
  exact div_le_div_of_nonneg_right h2 (sub_pos.mpr hT).le

/-- **Moment bound on fits.** With the R-thickening of L inside A and
τ = (4^{|L|}(1 - 4ε²) - 2^{|L|+1})/2 > 0, fits of spread R occupy eventually less than any
b above 16^q (q!)² (4^{|L|} 2^{|A|-K})^q / τ^q of the observation window. -/
theorem spreadFraction_eventually_lt_moment (H : selfAdjoint (Register n))
    (hmax : MaximallyProjectiveEnergy H.2.isHermitian.eigenvalues) {R : ℕ}
    {L A : Finset (Fin n)} (hLA : thicken R L ⊆ A) {ε : ℝ}
    (hτ : 2*2^L.card < (4:ℝ)^L.card*(1-4*ε^2)) (q : ℕ) (a : ℝ) {b : ℝ}
    (hb : 16^q*(q.factorial:ℝ)^2*((4:ℝ)^L.card*(2^A.card/2^n))^q/
      (((4:ℝ)^L.card*(1-4*ε^2)-2*2^L.card)/2)^q < b) :
    ∀ᶠ T : ℝ in atTop, spreadFraction H R ε a T < b := by
  set τ : ℝ := ((4:ℝ)^L.card*(1-4*ε^2)-2*2^L.card)/2 with hτdef
  have hτ0 : 0 < τ := by rw [hτdef]; linarith
  have hfit : ∀ t ∈ spreadVisitSet H R ε, τ^q ≤
      momentMajorant H.2.isHermitian.eigenvalues (coneAmp H L A) q t := by
    intro t ht
    have h1 := le_lightConeWeight H hLA ht
    have h2 := lightConeWeight_le H L A t
    have hF : τ ≤ ∑ m, ‖offSum H.2.isHermitian.eigenvalues (coneAmp H L A m) t‖^2 := by
      rw [hτdef]
      linarith
    exact (pow_le_pow_left₀ hτ0.le hF q).trans (pow_sum_normSq_offSum_le _ _ q t)
  obtain ⟨l, hl, hle⟩ := exists_tendsto_window_majorant hmax (coneAmp H L A) q a
  have hμ : ∑ m, ∑ p, ‖coneAmp H L A m p‖^2 ≤ (4:ℝ)^L.card*(2^A.card/2^n) := by
    rw [Fintype.sum_prod_type]
    calc _ ≤ ∑ _Q : {s // s ∈ L} → Option (Fin 3), (2:ℝ)^A.card/2^n :=
          Finset.sum_le_sum fun Q _ => by
            have h := sum_normSq_imageAmp_le H.2.isHermitian
              (finitePauliMatrix_mem_unitary (extendWord L Q)) A
            rwa [Fintype.card_fin] at h
      _ = _ := by
          rw [Finset.sum_const, Finset.card_univ, card_words', nsmul_eq_mul]
          push_cast
          ring
  have hlt : l/τ^q < b := by
    refine lt_of_le_of_lt (div_le_div_of_nonneg_right ?_ (pow_pos hτ0 q).le) hb
    exact hle.trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hμ q)
      (by positivity))
  filter_upwards [(hl.div_const (τ^q)).eventually_lt_const hlt, eventually_gt_atTop a]
    with T hT hTa
  exact (spreadFraction_le_of_le H (continuous_momentMajorant _ _ q)
    (momentMajorant_nonneg _ _ q) (pow_pos hτ0 q) hfit hTa).trans_lt hT

private theorem tail_arith {u X : ℝ} {q : ℕ} (hu : 0 < u) (hq : 1 ≤ q)
    (hY : 64*(q:ℝ)^2+2 ≤ u*X) :
    16^q*(q.factorial:ℝ)^2*(u*u*(1/u))^q/((u*u*X-2*u)/2)^q ≤ (1/2)^q := by
  have hq1 : (1:ℝ) ≤ q := by exact_mod_cast hq
  have hY0 : 0 < u*X-2 := by nlinarith
  have hμ : u*u*(1/u) = u := by field_simp
  have hτ0 : 0 < (u*u*X-2*u)/2 := by nlinarith [mul_pos hu hY0]
  rw [div_le_iff₀ (pow_pos hτ0 q)]
  calc 16^q*(q.factorial:ℝ)^2*(u*u*(1/u))^q = 16^q*(q.factorial:ℝ)^2*u^q := by rw [hμ]
    _ ≤ 16^q*((q:ℝ)^2)^q*u^q := by
        gcongr
        rw [← pow_mul, mul_comm 2 q, pow_mul]
        exact pow_le_pow_left₀ (Nat.cast_nonneg _) (by exact_mod_cast Nat.factorial_le_pow q) 2
    _ = (16*(q:ℝ)^2*u)^q := by rw [mul_pow, mul_pow]
    _ ≤ ((1/2)*((u*u*X-2*u)/2))^q := by
        refine pow_le_pow_left₀ (by positivity) ?_ q
        nlinarith [mul_nonneg hu.le (by linarith : (0:ℝ) ≤ u*X-2-64*(q:ℝ)^2)]
    _ = (1/2)^q*((u*u*X-2*u)/2)^q := mul_pow _ _ _

/-- **Doubly exponential tail of the spread deficit.** If R + 2r ≤ K, q ≥ 1 and
64q² + 2 ≤ 2^r(1 - 4ε²), fits of spread R occupy eventually less than any b above 2^{-q}
of the window [a, T]. -/
theorem spreadFraction_eventually_lt_half_pow (H : selfAdjoint (Register n))
    (hmax : MaximallyProjectiveEnergy H.2.isHermitian.eigenvalues) {R r q : ℕ}
    (h : R+2*r ≤ n) (hq : 1 ≤ q) {ε : ℝ} (hqr : 64*(q:ℝ)^2+2 ≤ 2^r*(1-4*ε^2)) (a : ℝ)
    {b : ℝ} (hb : (1/2:ℝ)^q < b) :
    ∀ᶠ T : ℝ in atTop, spreadFraction H R ε a T < b := by
  have hL := card_firstSites (n := n) (m := r) (by omega)
  have hA := card_firstSites (n := n) (m := n-r) (by omega)
  have hu : (0:ℝ) < 2^r := by positivity
  have h4 : (4:ℝ)^r = 2^r*2^r := by rw [← mul_pow]; norm_num
  have h2 : (2:ℝ)^(n-r)/2^n = 1/2^r := by
    rw [div_eq_div_iff (by positivity) (by positivity), one_mul, ← pow_add,
      Nat.sub_add_cancel (by omega : r ≤ n)]
  have hq1 : (1:ℝ) ≤ q := by exact_mod_cast hq
  refine spreadFraction_eventually_lt_moment H hmax
    (thicken_firstSites_subset (m := r) (d := r) (by omega)) ?_ q a ?_
  · rw [hL, h4]
    have hY0 : 0 < (2:ℝ)^r*(1-4*ε^2)-2 := by nlinarith
    nlinarith [mul_pos hu hY0]
  · rw [hL, hA, h4, h2]
    exact (tail_arith hu hq hqr).trans_lt hb

/-- **Doubly exponential tail on the Gaussian chain.** Almost surely, on every prefix of
K sites: if R + 2r ≤ K, q ≥ 1 and 64q² + 2 ≤ 2^r(1 - 4ε²), the fits of spread R occupy
eventually less than any b above 2^{-q} of the window [a, T]. -/
theorem gaussian_spread_deficit_tail :
    ∀ᵐ ω ∂pathPauliDisorderLaw, ∀ k : ℕ,
      let N := k+3
      let H : selfAdjoint (Register N) :=
        ⟨pathHamiltonian (pathPauliDisorderShell ω (k+1)), isSelfAdjoint_pathHamiltonian _⟩
      ∀ R r q : ℕ, R+2*r ≤ N → 1 ≤ q → ∀ ε : ℝ, 64*(q:ℝ)^2+2 ≤ 2^r*(1-4*ε^2) →
        ∀ a b : ℝ, (1/2:ℝ)^q < b → ∀ᶠ T : ℝ in atTop, spreadFraction H R ε a T < b := by
  filter_upwards [gaussian_path_all_prefixes_maximally_projective] with ω hω
  intro k N H R r q h hq ε hqr a b hb
  exact spreadFraction_eventually_lt_half_pow H (hω k) h hq hqr a hb

#print axioms gaussian_spread_deficit_tail

end
end GaloisForLFunctions.HTGeometry.ShallowTargets.SpreadTail
