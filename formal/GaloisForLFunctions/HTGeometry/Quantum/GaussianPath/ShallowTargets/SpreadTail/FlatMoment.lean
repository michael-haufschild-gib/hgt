import GaloisForLFunctions.HTGeometry.Quantum.GaussianPath.ShallowTargets.SpreadTail.MomentTail

/-!
# The spread deficit tail at the rate 2^{K-R}

The long-time mean of the q-th moment of a decoupled phase chaos is a resonant pair sum.
For cut pair words s = (j, k) the resonance splits: the phases agree exactly when the first
letters j, j' have equal phases and the second letters k, k' have equal phases. Cauchy–Schwarz
over the classes of the first letters costs q! and leaves the equal-phase form of the second
letters, which is again a long-time mean, now of the one-sided sums ∑_k b_m(j,k) e^{-iE_k t}.
Their total square is a quadratic form in the phase vector, at most Λ ∑_k |e^{-iE_k t}|² = Λ D
whenever ∑_m ∑_j |∑_k b_m(j,k) z_k|² ≤ Λ ‖z‖². So the long-time mean of the moment majorant
is at most 16^q q! (Λ D)^q: one factorial instead of two.

For the Heisenberg amplitudes of the words inside L on the words inside A this operator bound
holds with Λ D = 4^{|L|} 2^{|A|-K} (mixed subsystem Parseval and unitarity of the eigenframe),
the constant of the Hilbert–Schmidt bound. A probe of two sites then suffices: with L the first
two sites and A the first R + 2, fits of spread R occupy less than any b > 2^{-q} of the late
dates once 512 q 2^R ≤ 2^K (1 - 8ε²). The tail of the spread deficit is exp(-c 2^{K-R}); at
bounded spread it is exp(-c 2^K), the order of the returns to the identity.
-/

open Finset Filter Topology MeasureTheory Set
open scoped ComplexConjugate Matrix.Norms.L2Operator
namespace GaloisForLFunctions.HTGeometry.ShallowTargets.SpreadTail
open UntouchedSites UntouchedSites.ErrorLaw SpreadPlateau SharpOccupation SpreadMaximum
noncomputable section

section Kernel
variable {ι : Type*} [Fintype ι]

/-- The equal-frequency form ∑_{k,k'} [θ_k = θ_{k'}] v_k conj(w_{k'}). -/
def eqForm (θ : ι → ℝ) (v w : ι → ℂ) : ℂ :=
  ∑ k, ∑ k', if θ k = θ k' then v k*conj (w k') else 0

/-- The window means of |∑_k v_k e^{-iθ_k t}|² converge to the equal-frequency form. -/
theorem tendsto_window_eqForm (θ : ι → ℝ) (v : ι → ℂ) (a : ℝ) :
    Tendsto (fun T : ℝ =>
        (∫ t in a..T, ‖∑ k, v k*Complex.exp (-Complex.I*(θ k:ℂ)*(t:ℂ))‖^2)/(T-a))
      atTop (𝓝 (eqForm θ v v).re) :=
  tendsto_window_normSq v θ a

theorem eqForm_self_re_nonneg (θ : ι → ℝ) (v : ι → ℂ) : 0 ≤ (eqForm θ v v).re := by
  refine ge_of_tendsto (tendsto_window_eqForm θ v 0) ?_
  filter_upwards [eventually_gt_atTop 0] with T hT
  exact div_nonneg (intervalIntegral.integral_nonneg hT.le fun t _ => by positivity)
    (by linarith)

theorem eqForm_swap (θ : ι → ℝ) (v w : ι → ℂ) : eqForm θ w v = conj (eqForm θ v w) := by
  unfold eqForm
  simp only [map_sum]
  conv_rhs => rw [Finset.sum_comm]
  refine sum_congr rfl fun k _ => sum_congr rfl fun k' _ => ?_
  by_cases h : θ k = θ k'
  · rw [if_pos h, if_pos h.symm, map_mul, Complex.conj_conj, mul_comm]
  · rw [if_neg h, if_neg fun h' => h h'.symm, map_zero]

theorem eqForm_sub_self (θ : ι → ℝ) (v w : ι → ℂ) :
    eqForm θ (v-w) (v-w) = eqForm θ v v-eqForm θ v w-eqForm θ w v+eqForm θ w w := by
  unfold eqForm
  simp only [← sum_sub_distrib, ← sum_add_distrib]
  refine sum_congr rfl fun k _ => sum_congr rfl fun k' _ => ?_
  split_ifs
  · simp only [Pi.sub_apply, map_sub]
    ring
  · ring

/-- Cauchy–Schwarz for the equal-frequency form. -/
theorem two_mul_re_eqForm_le (θ : ι → ℝ) (v w : ι → ℂ) :
    2*(eqForm θ v w).re ≤ (eqForm θ v v).re+(eqForm θ w w).re := by
  have h := eqForm_self_re_nonneg θ (v-w)
  rw [eqForm_sub_self, eqForm_swap θ v w] at h
  simp only [Complex.add_re, Complex.sub_re, Complex.conj_re] at h
  linarith

/-- **Cauchy–Schwarz over classes.** If every value of φ is taken at most N times, the
class-diagonal sum of equal-frequency forms is at most N times its diagonal. -/
theorem re_sum_class_eqForm_le {κ : Type*} [Fintype κ] (φ : κ → ℝ) (θ : ι → ℝ)
    (X : κ → ι → ℂ) (N : ℕ) (hN : ∀ j, (univ.filter fun j' => φ j' = φ j).card ≤ N) :
    (∑ j, ∑ j', if φ j = φ j' then eqForm θ (X j) (X j') else 0).re ≤
      N*∑ j, (eqForm θ (X j) (X j)).re := by
  have hd0 (j : κ) : 0 ≤ (eqForm θ (X j) (X j)).re := eqForm_self_re_nonneg θ (X j)
  have h1 : (∑ j, ∑ j', if φ j = φ j' then eqForm θ (X j) (X j') else 0).re ≤
      ∑ j, ∑ j', (if φ j = φ j' then (1:ℝ) else 0)*
        (((eqForm θ (X j) (X j)).re+(eqForm θ (X j') (X j')).re)/2) := by
    rw [Complex.re_sum]
    refine sum_le_sum fun j _ => ?_
    rw [Complex.re_sum]
    refine sum_le_sum fun j' _ => ?_
    by_cases h : φ j = φ j'
    · rw [if_pos h, if_pos h, one_mul]
      linarith [two_mul_re_eqForm_le θ (X j) (X j')]
    · rw [if_neg h, if_neg h, Complex.zero_re, zero_mul]
  have hsym : ∑ j, ∑ j', (if φ j = φ j' then (1:ℝ) else 0)*(eqForm θ (X j') (X j')).re =
      ∑ j, ∑ j', (if φ j = φ j' then (1:ℝ) else 0)*(eqForm θ (X j) (X j)).re := by
    rw [Finset.sum_comm]
    refine sum_congr rfl fun j _ => sum_congr rfl fun j' _ => ?_
    by_cases h : φ j = φ j'
    · rw [if_pos h.symm, if_pos h]
    · rw [if_neg fun h' => h h'.symm, if_neg h]
  have hrow (j : κ) : ∑ j', (if φ j = φ j' then (1:ℝ) else 0) ≤ N := by
    rw [sum_boole]
    have he : (univ.filter fun j' => φ j = φ j') = univ.filter fun j' => φ j' = φ j :=
      filter_congr fun j' _ => eq_comm
    rw [he]
    exact_mod_cast hN j
  calc _ ≤ _ := h1
    _ = ∑ j, ∑ j', (if φ j = φ j' then (1:ℝ) else 0)*(eqForm θ (X j) (X j)).re := by
        have hs : ∀ j j' : κ, (if φ j = φ j' then (1:ℝ) else 0)*
            (((eqForm θ (X j) (X j)).re+(eqForm θ (X j') (X j')).re)/2) =
            ((if φ j = φ j' then (1:ℝ) else 0)*(eqForm θ (X j) (X j)).re+
              (if φ j = φ j' then (1:ℝ) else 0)*(eqForm θ (X j') (X j')).re)/2 :=
          fun j j' => by ring
        simp only [hs, ← sum_div, sum_add_distrib, hsym]
        ring
    _ = ∑ j, (eqForm θ (X j) (X j)).re*∑ j', (if φ j = φ j' then (1:ℝ) else 0) := by
        refine sum_congr rfl fun j _ => ?_
        rw [mul_sum]
        exact sum_congr rfl fun j' _ => by ring
    _ ≤ ∑ j, (eqForm θ (X j) (X j)).re*N :=
        sum_le_sum fun j _ => mul_le_mul_of_nonneg_left (hrow j) (hd0 j)
    _ = N*∑ j, (eqForm θ (X j) (X j)).re := by
        rw [mul_sum]
        exact sum_congr rfl fun j _ => by ring

end Kernel

section Words
variable {I : Type*} [Fintype I] [DecidableEq I] {q : ℕ}

/-- Phase of a word: ∑_i E_{w_i}. -/
def wordPhase (E : I → ℝ) (w : Fin q → I) : ℝ := ∑ i, E (w i)

/-- Words of equal phase have equal letter counts, for energies without balanced relations. -/
theorem letterCount_eq_of_wordPhase_eq {E : I → ℝ} (hE : MaximallyProjectiveEnergy E)
    {w w' : Fin q → I} (h : wordPhase E w' = wordPhase E w) (l : I) :
    letterCount w' l = letterCount w l := by
  obtain ⟨v, hv⟩ : ∃ v : I → ℤ, ∀ l, v l = (letterCount w' l : ℤ)-letterCount w l :=
    ⟨_, fun _ => rfl⟩
  have hbal : SpectralCharacterBalanced v := by
    show ∑ l, v l = 0
    have hr : ((∑ l, v l : ℤ) : ℝ) = 0 := by
      push_cast
      simp only [hv]
      push_cast
      simp only [sum_sub_distrib, sum_letterCount, sub_self]
    exact_mod_cast hr
  have hval : ∑ l, (v l : ℝ)*E l = 0 := by
    simp only [hv]
    push_cast
    simp only [sub_mul, sum_sub_distrib, ← sum_comp_eq_letterCount]
    unfold wordPhase at h
    linarith
  have h0 := congrFun (hE v hbal hval) l
  rw [hv, Pi.zero_apply] at h0
  omega

/-- At most q! words share the phase of a given word. -/
theorem card_wordPhase_eq_le {E : I → ℝ} (hE : MaximallyProjectiveEnergy E) (w : Fin q → I) :
    (univ.filter fun w' : Fin q → I => wordPhase E w' = wordPhase E w).card ≤ q.factorial :=
  (Finset.card_le_card fun _ hw' => mem_filter.mpr ⟨mem_univ _,
    letterCount_eq_of_wordPhase_eq hE (mem_filter.mp hw').2⟩).trans (card_sameCount_le w)

/-- Words of pairs are pairs of words. -/
def zipWords (α β : Type*) (q : ℕ) : (Fin q → α × β) ≃ (Fin q → α) × (Fin q → β) where
  toFun s := (fun i => (s i).1, fun i => (s i).2)
  invFun w i := (w.1 i, w.2 i)
  left_inv _ := rfl
  right_inv _ := rfl

theorem sum_zipWords {α β : Type*} [Fintype α] [Fintype β] {G : Type*} [AddCommMonoid G]
    (f : (Fin q → α × β) → G) :
    ∑ s, f s = ∑ j : Fin q → α, ∑ k : Fin q → β, f (fun i => (j i, k i)) :=
  calc ∑ s, f s = ∑ x : (Fin q → α) × (Fin q → β), f ((zipWords α β q).symm x) :=
        (Equiv.sum_comp (zipWords α β q).symm f).symm
    _ = _ := Fintype.sum_prod_type _

omit [Fintype I] [DecidableEq I] in
theorem pairPhase_zip (E : I → ℝ) (j k : Fin q → I) :
    pairPhase E (fun i => (j i, k i)) = wordPhase E j-wordPhase E k := by
  unfold pairPhase wordPhase
  rw [sum_sub_distrib]

/-- **Resonance of cut words splits.** Two cut pair words have equal phase exactly when their
first letters and their second letters have equal phases. -/
theorem pairPhase_eq_iff {E : I → ℝ} (hE : MaximallyProjectiveEnergy E) {σ : I → Bool}
    {j k j' k' : Fin q → I} (hs : IsCut σ (fun i => (j i, k i)))
    (hs' : IsCut σ (fun i => (j' i, k' i))) :
    pairPhase E (fun i => (j i, k i)) = pairPhase E (fun i => (j' i, k' i)) ↔
      wordPhase E j = wordPhase E j' ∧ wordPhase E k = wordPhase E k' := by
  constructor
  · intro h
    obtain ⟨h1, h2⟩ := letterCount_eq_of_pairPhase_eq hE hs hs' h.symm
    have h1' : ∀ l, letterCount j' l = letterCount j l := h1
    have h2' : ∀ l, letterCount k' l = letterCount k l := h2
    constructor
    · unfold wordPhase
      rw [sum_comp_eq_letterCount j E, sum_comp_eq_letterCount j' E]
      exact sum_congr rfl fun l _ => by rw [h1' l]
    · unfold wordPhase
      rw [sum_comp_eq_letterCount k E, sum_comp_eq_letterCount k' E]
      exact sum_congr rfl fun l _ => by rw [h2' l]
  · rintro ⟨h1, h2⟩
    rw [pairPhase_zip, pairPhase_zip, h1, h2]

/-- The resonant pair sum of a family supported on cut words is the class-diagonal sum, over
the first letters, of the equal-phase forms of the second letters. -/
theorem eqForm_pairPhase_split {E : I → ℝ} (hE : MaximallyProjectiveEnergy E) (σ : I → Bool)
    (C : (Fin q → I × I) → ℂ) (hC : ∀ s, C s ≠ 0 → IsCut σ s) :
    eqForm (pairPhase E) C C = ∑ j : Fin q → I, ∑ j' : Fin q → I,
      if wordPhase E j = wordPhase E j' then
        eqForm (wordPhase E) (fun k => C (fun i => (j i, k i))) (fun k => C (fun i => (j' i, k i)))
      else 0 := by
  unfold eqForm
  simp only [sum_zipWords (α := I) (β := I)]
  refine sum_congr rfl fun j _ => ?_
  rw [Finset.sum_comm]
  refine sum_congr rfl fun j' _ => ?_
  by_cases hjj : wordPhase E j = wordPhase E j'
  · rw [if_pos hjj]
    refine sum_congr rfl fun k _ => sum_congr rfl fun k' _ => ?_
    by_cases h0 : C (fun i => (j i, k i))*conj (C (fun i => (j' i, k' i))) = 0
    · simp only [h0, ite_self]
    · have hc1 : C (fun i => (j i, k i)) ≠ 0 := left_ne_zero_of_mul h0
      have hc2 : C (fun i => (j' i, k' i)) ≠ 0 := fun h => h0 (by rw [h, map_zero, mul_zero])
      simp only [pairPhase_eq_iff hE (hC _ hc1) (hC _ hc2), hjj, true_and]
  · rw [if_neg hjj]
    refine sum_eq_zero fun k _ => sum_eq_zero fun k' _ => ?_
    by_cases h0 : C (fun i => (j i, k i))*conj (C (fun i => (j' i, k' i))) = 0
    · simp only [h0, ite_self]
    · have hc1 : C (fun i => (j i, k i)) ≠ 0 := left_ne_zero_of_mul h0
      have hc2 : C (fun i => (j' i, k' i)) ≠ 0 := fun h => h0 (by rw [h, map_zero, mul_zero])
      rw [if_neg fun h => hjj ((pairPhase_eq_iff hE (hC _ hc1) (hC _ hc2)).mp h).1]

variable {M : Type*} [Fintype M]

omit [DecidableEq I] in
/-- **Second letters.** If ∑_m ∑_j |∑_k b_m(j,k) z_k|² ≤ Λ ‖z‖² for every z, the equal-phase
forms of the one-sided words U_ν(k) = ∏_i b_{ν_i}(k_i) total at most (Λ |I|)^q: their sum is
the long-time mean of (∑_{m,j} |∑_k b_m(j,k) e^{-iE_k t}|²)^q. -/
theorem sum_eqForm_oneSided_le (E : I → ℝ) (b : M → I × I → ℂ) {Λ : ℝ}
    (hΛ : ∀ z : I → ℂ, ∑ m, ∑ j, ‖∑ k, b m (j, k)*z k‖^2 ≤ Λ*∑ k, ‖z k‖^2) (q : ℕ) :
    ∑ ν : Fin q → M × I, (eqForm (wordPhase E) (fun k => ∏ i, b (ν i).1 ((ν i).2, k i))
      (fun k => ∏ i, b (ν i).1 ((ν i).2, k i))).re ≤ (Λ*Fintype.card I)^q := by
  have hprod (ν : Fin q → M × I) (t : ℝ) :
      ∑ k : Fin q → I, (∏ i, b (ν i).1 ((ν i).2, k i))*
          Complex.exp (-Complex.I*(wordPhase E k:ℂ)*(t:ℂ)) =
        ∏ i, ∑ k, b (ν i).1 ((ν i).2, k)*Complex.exp (-Complex.I*(E k:ℂ)*(t:ℂ)) := by
    rw [Fintype.prod_sum]
    refine sum_congr rfl fun k _ => ?_
    rw [prod_mul_distrib]
    congr 1
    unfold wordPhase
    rw [← Complex.exp_sum]
    congr 1
    push_cast
    rw [mul_sum, sum_mul]
  have hexp (k : I) (t : ℝ) : ‖Complex.exp (-Complex.I*(E k:ℂ)*(t:ℂ))‖^2 = 1 := by
    rw [Complex.norm_exp]
    simp
  have hpt (t : ℝ) : ∑ ν : Fin q → M × I, ‖∑ k : Fin q → I, (∏ i, b (ν i).1 ((ν i).2, k i))*
      Complex.exp (-Complex.I*(wordPhase E k:ℂ)*(t:ℂ))‖^2 ≤ (Λ*Fintype.card I)^q := by
    have hφ : ∑ n : M × I, ‖∑ k, b n.1 (n.2, k)*Complex.exp (-Complex.I*(E k:ℂ)*(t:ℂ))‖^2 ≤
        Λ*Fintype.card I := by
      have h := hΛ fun k => Complex.exp (-Complex.I*(E k:ℂ)*(t:ℂ))
      rw [sum_congr rfl fun k _ => hexp k t, sum_const, card_univ, nsmul_eq_mul, mul_one] at h
      rw [Fintype.sum_prod_type]
      exact h
    calc _ = ∑ ν : Fin q → M × I, ∏ i,
          ‖∑ k, b (ν i).1 ((ν i).2, k)*Complex.exp (-Complex.I*(E k:ℂ)*(t:ℂ))‖^2 :=
          sum_congr rfl fun ν _ => by rw [hprod, norm_prod, ← Finset.prod_pow]
      _ = (∑ n : M × I, ‖∑ k, b n.1 (n.2, k)*Complex.exp (-Complex.I*(E k:ℂ)*(t:ℂ))‖^2)^q := by
          rw [← Fintype.prod_sum (fun _ : Fin q => fun n : M × I =>
            ‖∑ k, b n.1 (n.2, k)*Complex.exp (-Complex.I*(E k:ℂ)*(t:ℂ))‖^2), Fin.prod_const]
      _ ≤ _ := pow_le_pow_left₀ (by positivity) hφ q
  have hc (ν : Fin q → M × I) : Continuous fun t : ℝ => ‖∑ k : Fin q → I,
      (∏ i, b (ν i).1 ((ν i).2, k i))*Complex.exp (-Complex.I*(wordPhase E k:ℂ)*(t:ℂ))‖^2 :=
    (continuous_finsetSum _ fun k _ => continuous_const.mul (Complex.continuous_exp.comp
      (continuous_const.mul Complex.continuous_ofReal))).norm.pow 2
  have hlim := tendsto_finsetSum (univ : Finset (Fin q → M × I)) fun ν _ =>
    tendsto_window_eqForm (wordPhase E) (fun k => ∏ i, b (ν i).1 ((ν i).2, k i)) 0
  refine le_of_tendsto hlim ?_
  filter_upwards [eventually_gt_atTop 0] with T hT
  rw [← sum_div, ← intervalIntegral.integral_finsetSum fun ν _ => (hc ν).intervalIntegrable _ _,
    sub_zero, div_le_iff₀ hT]
  calc _ ≤ ∫ _t in (0:ℝ)..T, (Λ*Fintype.card I)^q :=
        intervalIntegral.integral_mono_on hT.le
          ((continuous_finsetSum _ fun ν _ => hc ν).intervalIntegrable _ _)
          intervalIntegrable_const fun t _ => hpt t
    _ = _ := by rw [intervalIntegral.integral_const, sub_zero, smul_eq_mul, mul_comm]

/-- **Flat moment bound for a decoupled chaos.** Let b_m vanish off the cut pairs of σ and
satisfy ∑_m ∑_j |∑_k b_m(j,k) z_k|² ≤ Λ ‖z‖² for every z. Then the long-time means of
|∏_i ∑_p b_{μ_i}(p) e^{-i(E_j-E_k)t}|², summed over μ : [q] → M, total at most q! (Λ |I|)^q. -/
theorem sum_eqForm_cutProd_le {E : I → ℝ} (hE : MaximallyProjectiveEnergy E) (σ : I → Bool)
    (b : M → I × I → ℂ) (hb : ∀ m p, b m p ≠ 0 → σ p.1 = true ∧ σ p.2 = false) {Λ : ℝ}
    (hΛ : ∀ z : I → ℂ, ∑ m, ∑ j, ‖∑ k, b m (j, k)*z k‖^2 ≤ Λ*∑ k, ‖z k‖^2) (q : ℕ) :
    ∑ μ : Fin q → M, (eqForm (pairPhase E) (fun s => ∏ i, b (μ i) (s i))
      (fun s => ∏ i, b (μ i) (s i))).re ≤ q.factorial*(Λ*Fintype.card I)^q := by
  have hA (μ : Fin q → M) : (eqForm (pairPhase E) (fun s => ∏ i, b (μ i) (s i))
      (fun s => ∏ i, b (μ i) (s i))).re ≤ q.factorial*∑ j : Fin q → I,
        (eqForm (wordPhase E) (fun k => ∏ i, b (μ i) (j i, k i))
          (fun k => ∏ i, b (μ i) (j i, k i))).re := by
    rw [eqForm_pairPhase_split hE σ _
      fun s hs i => hb _ (s i) fun h0 => hs (prod_eq_zero (mem_univ i) h0)]
    exact re_sum_class_eqForm_le (wordPhase E) (wordPhase E)
      (fun j k => ∏ i, b (μ i) (j i, k i)) q.factorial (card_wordPhase_eq_le hE)
  calc _ ≤ ∑ μ : Fin q → M, (q.factorial:ℝ)*∑ j : Fin q → I,
        (eqForm (wordPhase E) (fun k => ∏ i, b (μ i) (j i, k i))
          (fun k => ∏ i, b (μ i) (j i, k i))).re := sum_le_sum fun μ _ => hA μ
    _ = q.factorial*∑ ν : Fin q → M × I,
        (eqForm (wordPhase E) (fun k => ∏ i, b (ν i).1 ((ν i).2, k i))
          (fun k => ∏ i, b (ν i).1 ((ν i).2, k i))).re := by
        rw [← mul_sum]
        congr 1
        exact (sum_zipWords (α := M) (β := I) fun ν : Fin q → M × I =>
          (eqForm (wordPhase E) (fun k => ∏ i, b (ν i).1 ((ν i).2, k i))
            (fun k => ∏ i, b (ν i).1 ((ν i).2, k i))).re).symm
    _ ≤ _ := mul_le_mul_of_nonneg_left (sum_eqForm_oneSided_le E b hΛ q) (by positivity)

/-- Amplitudes of the pairs cut by σ. -/
def cutAmp (σ : I → Bool) (c : I × I → ℂ) (p : I × I) : ℂ :=
  if σ p.1 = true ∧ σ p.2 = false then c p else 0

omit [DecidableEq I] in
theorem cutSum_eq_sum_cutAmp (E : I → ℝ) (σ : I → Bool) (c : I × I → ℂ) (t : ℝ) :
    cutSum E σ c t = ∑ p, cutAmp σ c p*gapExp E p t := rfl

omit [DecidableEq I] in
/-- Cutting keeps the operator bound. -/
theorem sum_cutAmp_mulVec_le (σ : I → Bool) (c : M → I × I → ℂ) {Λ : ℝ} (hΛ0 : 0 ≤ Λ)
    (hΛ : ∀ z : I → ℂ, ∑ m, ∑ j, ‖∑ k, c m (j, k)*z k‖^2 ≤ Λ*∑ k, ‖z k‖^2) (z : I → ℂ) :
    ∑ m, ∑ j, ‖∑ k, cutAmp σ (c m) (j, k)*z k‖^2 ≤ Λ*∑ k, ‖z k‖^2 := by
  set z' : I → ℂ := fun k => if σ k = false then z k else 0
  have hterm (m : M) (j : I) :
      ‖∑ k, cutAmp σ (c m) (j, k)*z k‖^2 ≤ ‖∑ k, c m (j, k)*z' k‖^2 := by
    by_cases hj : σ j = true
    · refine le_of_eq (congrArg (fun x : ℂ => ‖x‖^2) (sum_congr rfl fun k _ => ?_))
      simp only [cutAmp, z', hj, true_and]
      split_ifs <;> simp
    · have h0 : ∑ k, cutAmp σ (c m) (j, k)*z k = 0 :=
        sum_eq_zero fun k _ => by simp [cutAmp, hj]
      rw [h0, norm_zero, zero_pow two_ne_zero]
      positivity
  have hz : ∑ k, ‖z' k‖^2 ≤ ∑ k, ‖z k‖^2 := sum_le_sum fun k _ => by
    simp only [z']
    split_ifs
    · exact le_rfl
    · rw [norm_zero, zero_pow two_ne_zero]
      positivity
  calc _ ≤ ∑ m, ∑ j, ‖∑ k, c m (j, k)*z' k‖^2 :=
        sum_le_sum fun m _ => sum_le_sum fun j _ => hterm m j
    _ ≤ Λ*∑ k, ‖z' k‖^2 := hΛ z'
    _ ≤ _ := mul_le_mul_of_nonneg_left hz hΛ0

/-- **Long-time mean of the majorant from cut bounds.** If for every cut σ the resonant pair
sums of the cut amplitudes total at most B, the window means of the moment majorant converge
to a limit at most 16^q B. -/
theorem exists_tendsto_window_majorant_le (E : I → ℝ) (c : M → I × I → ℂ) (q : ℕ) (a : ℝ)
    {B : ℝ} (hB : ∀ σ : I → Bool, ∑ μ : Fin q → M,
      (eqForm (pairPhase E) (fun s => ∏ i, cutAmp σ (c (μ i)) (s i))
        (fun s => ∏ i, cutAmp σ (c (μ i)) (s i))).re ≤ B) :
    ∃ l : ℝ, Tendsto (fun T : ℝ => (∫ t in a..T, momentMajorant E c q t)/(T-a)) atTop (𝓝 l) ∧
      l ≤ 16^q*B := by
  have hlim (σ : I → Bool) (μ : Fin q → M) :
      Tendsto (fun T : ℝ => (∫ t in a..T, ‖∏ i, cutSum E σ (c (μ i)) t‖^2)/(T-a)) atTop
        (𝓝 (eqForm (pairPhase E) (fun s => ∏ i, cutAmp σ (c (μ i)) (s i))
          (fun s => ∏ i, cutAmp σ (c (μ i)) (s i))).re) := by
    refine (tendsto_window_eqForm (pairPhase E) _ a).congr fun T => ?_
    congr 1
    exact intervalIntegral.integral_congr fun t _ => by
      simp only [cutSum_eq_sum_cutAmp, prod_gapSum]
  have hcont (σ : I → Bool) (μ : Fin q → M) :
      Continuous fun t => ‖∏ i, cutSum E σ (c (μ i)) t‖^2 :=
    (continuous_finsetProd _ fun i _ => continuous_cutSum E σ (c (μ i))).norm.pow 2
  refine ⟨∑ σ : I → Bool, ((2:ℝ)^Fintype.card I)⁻¹*(16^q*∑ μ : Fin q → M,
    (eqForm (pairPhase E) (fun s => ∏ i, cutAmp σ (c (μ i)) (s i))
      (fun s => ∏ i, cutAmp σ (c (μ i)) (s i))).re), ?_, ?_⟩
  · refine (tendsto_finsetSum _ fun σ _ => ((tendsto_finsetSum _ fun μ _ =>
      hlim σ μ).const_mul _).const_mul _).congr fun T => ?_
    have hcont2 (σ : I → Bool) : Continuous fun t => ((2:ℝ)^Fintype.card I)⁻¹*
        (16^q*∑ μ : Fin q → M, ‖∏ i, cutSum E σ (c (μ i)) t‖^2) :=
      continuous_const.mul (continuous_const.mul (continuous_finsetSum _ fun μ _ => hcont σ μ))
    unfold momentMajorant
    rw [intervalIntegral.integral_finsetSum fun σ _ => (hcont2 σ).intervalIntegrable _ _, sum_div]
    refine sum_congr rfl fun σ _ => ?_
    rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
      intervalIntegral.integral_finsetSum fun μ _ => (hcont σ μ).intervalIntegrable _ _,
      mul_div_assoc, mul_div_assoc, sum_div]
  · have hN : (0:ℝ) < 2^Fintype.card I := by positivity
    have hw : ∑ _σ : I → Bool, ((2:ℝ)^Fintype.card I)⁻¹ = 1 := by
      rw [sum_const, card_univ, Fintype.card_fun, Fintype.card_bool, nsmul_eq_mul]
      push_cast
      exact mul_inv_cancel₀ hN.ne'
    calc _ ≤ ∑ σ : I → Bool, ((2:ℝ)^Fintype.card I)⁻¹*(16^q*B) :=
          sum_le_sum fun σ _ => mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
            (hB σ) (by positivity)) (by positivity)
      _ = _ := by rw [← sum_mul, hw, one_mul]

/-- **Long-time mean of the majorant, flat form.** If ∑_m ∑_j |∑_k c_m(j,k) z_k|² ≤ Λ ‖z‖²
for every z, the window means of the moment majorant converge to a limit at most
16^q q! (Λ |I|)^q. -/
theorem exists_tendsto_window_majorant_flat {E : I → ℝ} (hE : MaximallyProjectiveEnergy E)
    (c : M → I × I → ℂ) {Λ : ℝ} (hΛ0 : 0 ≤ Λ)
    (hΛ : ∀ z : I → ℂ, ∑ m, ∑ j, ‖∑ k, c m (j, k)*z k‖^2 ≤ Λ*∑ k, ‖z k‖^2) (q : ℕ) (a : ℝ) :
    ∃ l : ℝ, Tendsto (fun T : ℝ => (∫ t in a..T, momentMajorant E c q t)/(T-a)) atTop (𝓝 l) ∧
      l ≤ 16^q*(q.factorial:ℝ)*(Λ*Fintype.card I)^q := by
  obtain ⟨l, hl, hle⟩ := exists_tendsto_window_majorant_le E c q a fun σ =>
    sum_eqForm_cutProd_le hE σ (fun m => cutAmp σ (c m))
      (fun m p hp => by
        by_contra h'
        exact hp (if_neg h'))
      (sum_cutAmp_mulVec_le σ c hΛ0 hΛ) q
  exact ⟨l, hl, hle.trans_eq (mul_assoc _ _ _).symm⟩

end Words

section Amplitudes
variable {S : Type*} [Fintype S] [DecidableEq S]

/-- Unitaries preserve the Euclidean norm. -/
theorem sum_normSq_unitary_mulVec {V : SpinMatrix S} (hV : V ∈ unitary (SpinMatrix S))
    (w : (S → Bool) → ℂ) : ∑ x, ‖∑ k, V x k*w k‖^2 = ∑ k, ‖w k‖^2 := by
  have hVV : star V*V = 1 := Unitary.star_mul_self_of_mem hV
  have horth (k k' : S → Bool) : ∑ x, conj (V x k)*V x k' = if k = k' then 1 else 0 := by
    have h := congrFun (congrFun hVV k) k'
    rw [Matrix.mul_apply, Matrix.one_apply] at h
    rw [← h]
    exact sum_congr rfl fun x _ => by rw [Matrix.star_apply, RCLike.star_def]
  apply Complex.ofReal_injective
  push_cast
  calc ∑ x, ((‖∑ k, V x k*w k‖:ℂ))^2 =
        ∑ x, ∑ k, ∑ k', (conj (V x k)*V x k')*(conj (w k)*w k') := by
        refine sum_congr rfl fun x _ => ?_
        rw [← Complex.conj_mul', map_sum, sum_mul_sum]
        refine sum_congr rfl fun k _ => sum_congr rfl fun k' _ => ?_
        rw [map_mul]
        ring
    _ = ∑ k, ∑ k', (∑ x, conj (V x k)*V x k')*(conj (w k)*w k') := by
        rw [Finset.sum_comm]
        refine sum_congr rfl fun k _ => ?_
        rw [Finset.sum_comm]
        exact sum_congr rfl fun k' _ => by rw [sum_mul]
    _ = ∑ k, conj (w k)*w k := by
        simp only [horth, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, if_true]
    _ = _ := sum_congr rfl fun k _ => by rw [Complex.conj_mul']

/-- A frame entry sum as a mixed matrix element. -/
theorem frame_sum_eq (V W P : SpinMatrix S) (z : (S → Bool) → ℂ) (j : S → Bool) :
    ∑ k, (star V*W*V) k j*P j k*z k =
      ∑ x, ∑ y, conj (∑ k, V x k*conj (P j k*z k))*W x y*V y j := by
  simp only [SpreadMaximum.conj_entry, map_sum, map_mul, Complex.conj_conj, sum_mul]
  rw [Finset.sum_comm]
  refine sum_congr rfl fun x _ => ?_
  rw [Finset.sum_comm]
  exact sum_congr rfl fun y _ => sum_congr rfl fun k _ => by ring

/-- **Mixed Parseval along a row.** In a unitary frame the words inside A carry
∑_{Q'} |∑_k (V^* Q' V)_{kj} P_{jk} z_k|² ≤ 2^{|A|} ∑_k |P_{jk}|² |z_k|². -/
theorem sum_frame_normSq_le {V : SpinMatrix S} (hV : V ∈ unitary (SpinMatrix S)) (A : Finset S)
    (P : SpinMatrix S) (z : (S → Bool) → ℂ) (j : S → Bool) :
    ∑ Q' : {s // s ∈ A} → Option (Fin 3),
      ‖∑ k, (star V*finitePauliMatrix (extendWord A Q')*V) k j*P j k*z k‖^2 ≤
        (2:ℝ)^A.card*∑ k, ‖P j k‖^2*‖z k‖^2 := by
  have h := sum_normSq_mixed_le A (fun x => ∑ k, V x k*conj (P j k*z k)) (fun y => V y j)
  beta_reduce at h
  rw [sum_normSq_col hV, mul_one, sum_normSq_unitary_mulVec hV] at h
  simp only [frame_sum_eq]
  refine h.trans_eq ?_
  congr 1
  exact sum_congr rfl fun k _ => by rw [RCLike.norm_conj, norm_mul, mul_pow]

/-- The amplitude sums of a Heisenberg image as frame entry sums. -/
theorem imageAmp_mulVec_eq {H : SpinMatrix S} (hH : H.IsHermitian) (P : SpinMatrix S)
    (W : S → Option (Fin 3)) (j : S → Bool) (z : (S → Bool) → ℂ) :
    ∑ k, imageAmp hH P W (j, k)*z k = ((2:ℂ)^Fintype.card S)⁻¹*
      ∑ k, (star (hH.eigenvectorUnitary : SpinMatrix S)*finitePauliMatrix W*
        (hH.eigenvectorUnitary : SpinMatrix S)) k j*
        (star (hH.eigenvectorUnitary : SpinMatrix S)*P*(hH.eigenvectorUnitary : SpinMatrix S)) j k*
          z k := by
  rw [mul_sum]
  refine sum_congr rfl fun k _ => ?_
  unfold imageAmp
  ring

/-- **Row bound for one word inside L.** ∑_{Q'} ∑_j |∑_k a_{Q,Q'}(j,k) z_k|² ≤ 4^{-N} 2^{|A|} ‖z‖². -/
theorem sum_imageAmp_row_le {H : SpinMatrix S} (hH : H.IsHermitian) {P : SpinMatrix S}
    (hP : P ∈ unitary (SpinMatrix S)) (A : Finset S) (z : (S → Bool) → ℂ) :
    ∑ Q' : {s // s ∈ A} → Option (Fin 3), ∑ j, ‖∑ k, imageAmp hH P (extendWord A Q') (j, k)*z k‖^2 ≤
      ((2:ℝ)^Fintype.card S)⁻¹^2*((2:ℝ)^A.card*∑ k, ‖z k‖^2) := by
  have hV : (hH.eigenvectorUnitary : SpinMatrix S) ∈ unitary (SpinMatrix S) :=
    hH.eigenvectorUnitary.2
  have hPt : star (hH.eigenvectorUnitary : SpinMatrix S)*P*(hH.eigenvectorUnitary : SpinMatrix S) ∈
      unitary (SpinMatrix S) := mul_mem (mul_mem (Unitary.star_mem hV) hP) hV
  have hc : ‖((2:ℂ)^Fintype.card S)⁻¹‖ = ((2:ℝ)^Fintype.card S)⁻¹ := by
    rw [norm_inv, norm_pow, Complex.norm_ofNat]
  rw [Finset.sum_comm]
  calc _ = ∑ j, ((2:ℝ)^Fintype.card S)⁻¹^2*∑ Q' : {s // s ∈ A} → Option (Fin 3),
        ‖∑ k, (star (hH.eigenvectorUnitary : SpinMatrix S)*finitePauliMatrix (extendWord A Q')*
          (hH.eigenvectorUnitary : SpinMatrix S)) k j*
          (star (hH.eigenvectorUnitary : SpinMatrix S)*P*(hH.eigenvectorUnitary : SpinMatrix S)) j k*
            z k‖^2 := by
        refine sum_congr rfl fun j _ => ?_
        rw [mul_sum]
        refine sum_congr rfl fun Q' _ => ?_
        rw [imageAmp_mulVec_eq, norm_mul, mul_pow, hc]
    _ ≤ ∑ j, ((2:ℝ)^Fintype.card S)⁻¹^2*((2:ℝ)^A.card*∑ k,
        ‖(star (hH.eigenvectorUnitary : SpinMatrix S)*P*(hH.eigenvectorUnitary : SpinMatrix S)) j k‖^2*
          ‖z k‖^2) :=
        sum_le_sum fun j _ => mul_le_mul_of_nonneg_left (sum_frame_normSq_le hV A _ z j)
          (by positivity)
    _ = ((2:ℝ)^Fintype.card S)⁻¹^2*((2:ℝ)^A.card*∑ k, (∑ j,
        ‖(star (hH.eigenvectorUnitary : SpinMatrix S)*P*(hH.eigenvectorUnitary : SpinMatrix S)) j k‖^2)*
          ‖z k‖^2) := by
        rw [← mul_sum]
        congr 1
        rw [← mul_sum]
        congr 1
        rw [Finset.sum_comm]
        exact sum_congr rfl fun k _ => by rw [sum_mul]
    _ = _ := by simp only [sum_normSq_col hPt, one_mul]

end Amplitudes

variable {n : ℕ}

private theorem card_words_real (L : Finset (Fin n)) :
    (Fintype.card ({s // s ∈ L} → Option (Fin 3)) : ℝ) = 4^L.card := by
  rw [Fintype.card_fun, Fintype.card_option, Fintype.card_fin, Fintype.card_coe]
  push_cast
  ring

/-- **Operator bound for the light-cone amplitudes.** For the amplitudes of the words inside
L on the words inside A, ∑_m ∑_j |∑_k a_m(j,k) z_k|² ≤ 4^{|L|} 2^{|A|} 4^{-K} ‖z‖². -/
theorem sum_coneAmp_mulVec_le (H : selfAdjoint (Register n)) (L A : Finset (Fin n))
    (z : (Fin n → Bool) → ℂ) :
    ∑ m : WordPair L A, ∑ j, ‖∑ k, coneAmp H L A m (j, k)*z k‖^2 ≤
      (4:ℝ)^L.card*2^A.card/((2:ℝ)^n)^2*∑ k, ‖z k‖^2 := by
  have hrow (Q : {s // s ∈ L} → Option (Fin 3)) :
      ∑ Q' : {s // s ∈ A} → Option (Fin 3), ∑ j, ‖∑ k, coneAmp H L A (Q, Q') (j, k)*z k‖^2 ≤
        ((2:ℝ)^n)⁻¹^2*((2:ℝ)^A.card*∑ k, ‖z k‖^2) := by
    have h := sum_imageAmp_row_le H.2.isHermitian
      (finitePauliMatrix_mem_unitary (extendWord L Q)) A z
    rw [Fintype.card_fin] at h
    simp only [coneAmp]
    exact h
  rw [Fintype.sum_prod_type]
  refine (sum_le_sum fun Q _ => hrow Q).trans_eq ?_
  rw [sum_const, card_univ, nsmul_eq_mul, card_words_real]
  field_simp

/-- **Flat moment bound on fits.** With the R-thickening of L inside A and
τ = (4^{|L|}(1 - 4ε²) - 2^{|L|+1})/2 > 0, fits of spread R occupy eventually less than any
b above 16^q q! (4^{|L|} 2^{|A|-K})^q / τ^q of the observation window. -/
theorem spreadFraction_eventually_lt_flat (H : selfAdjoint (Register n))
    (hmax : MaximallyProjectiveEnergy H.2.isHermitian.eigenvalues) {R : ℕ}
    {L A : Finset (Fin n)} (hLA : thicken R L ⊆ A) {ε : ℝ}
    (hτ : 2*2^L.card < (4:ℝ)^L.card*(1-4*ε^2)) (q : ℕ) (a : ℝ) {b : ℝ}
    (hb : 16^q*(q.factorial:ℝ)*((4:ℝ)^L.card*(2^A.card/2^n))^q/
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
  obtain ⟨l, hl, hle⟩ := exists_tendsto_window_majorant_flat hmax (coneAmp H L A)
    (by positivity : (0:ℝ) ≤ (4:ℝ)^L.card*2^A.card/((2:ℝ)^n)^2)
    (sum_coneAmp_mulVec_le H L A) q a
  have hcard : (Fintype.card (Fin n → Bool) : ℝ) = 2^n := by
    rw [Fintype.card_fun, Fintype.card_bool, Fintype.card_fin]
    push_cast
    rfl
  have hΛD : (4:ℝ)^L.card*2^A.card/((2:ℝ)^n)^2*Fintype.card (Fin n → Bool) =
      (4:ℝ)^L.card*(2^A.card/2^n) := by
    rw [hcard]
    field_simp
  have hlt : l/τ^q < b := by
    refine lt_of_le_of_lt (div_le_div_of_nonneg_right ?_ (pow_pos hτ0 q).le) hb
    rw [← hΛD]
    exact hle
  filter_upwards [(hl.div_const (τ^q)).eventually_lt_const hlt, eventually_gt_atTop a]
    with T hT hTa
  exact (spreadFraction_le_of_le H (continuous_momentMajorant _ _ q)
    (momentMajorant_nonneg _ _ q) (pow_pos hτ0 q) hfit hTa).trans_lt hT

private theorem flat_arith {R q : ℕ} (hq : 1 ≤ q) {ε : ℝ}
    (h : 512*(q:ℝ)*2^R ≤ 2^n*(1-8*ε^2)) :
    16^q*(q.factorial:ℝ)*((4:ℝ)^2*(2^(R+2)/2^n))^q/
      (((4:ℝ)^2*(1-4*ε^2)-2*2^2)/2)^q ≤ (1/2)^q := by
  have hv : (0:ℝ) < 2^n := by positivity
  have hq1 : (1:ℝ) ≤ q := by exact_mod_cast hq
  have h0 : 0 < 512*(q:ℝ)*2^R := mul_pos (by linarith) (by positivity)
  have hw : 0 < 1-8*ε^2 := by nlinarith
  have hden : ((4:ℝ)^2*(1-4*ε^2)-2*2^2)/2 = 4*(1-8*ε^2) := by ring
  have hnum : (4:ℝ)^2*(2^(R+2)/2^n) = 64*2^R/2^n := by
    rw [pow_add]
    ring
  rw [hden, hnum, div_le_iff₀ (pow_pos (by linarith) q)]
  calc 16^q*(q.factorial:ℝ)*(64*2^R/2^n)^q ≤ 16^q*(q:ℝ)^q*(64*2^R/2^n)^q := by
        gcongr
        exact_mod_cast Nat.factorial_le_pow q
    _ = (16*q*(64*2^R/2^n))^q := by rw [mul_pow, mul_pow]
    _ ≤ (2*(1-8*ε^2))^q := by
        refine pow_le_pow_left₀ (by positivity) ?_ q
        rw [show (16:ℝ)*q*(64*2^R/2^n) = 1024*q*2^R/2^n by ring, div_le_iff₀ hv]
        nlinarith
    _ = (1/2)^q*(4*(1-8*ε^2))^q := by
        rw [← mul_pow]
        congr 1
        ring

/-- **The spread deficit tail at the rate 2^{K-R}.** If R + 2 ≤ K, q ≥ 1 and
512 q 2^R ≤ 2^K (1 - 8ε²), fits of spread R occupy eventually less than any b above 2^{-q}
of the window [a, T], for every Hamiltonian with maximally projective energies. -/
theorem spreadFraction_eventually_lt_two_site (H : selfAdjoint (Register n))
    (hmax : MaximallyProjectiveEnergy H.2.isHermitian.eigenvalues) {R q : ℕ}
    (h : R+2 ≤ n) (hq : 1 ≤ q) {ε : ℝ} (hqR : 512*(q:ℝ)*2^R ≤ 2^n*(1-8*ε^2)) (a : ℝ)
    {b : ℝ} (hb : (1/2:ℝ)^q < b) :
    ∀ᶠ T : ℝ in atTop, spreadFraction H R ε a T < b := by
  have hL := card_firstSites (n := n) (m := 2) (by omega)
  have hA : (firstSites n (n-(n-(R+2)))).card = R+2 := by
    rw [card_firstSites (by omega)]
    omega
  have hq1 : (1:ℝ) ≤ q := by exact_mod_cast hq
  have h0 : 0 < 512*(q:ℝ)*2^R := mul_pos (by linarith) (by positivity)
  have hv : (0:ℝ) < 2^n := by positivity
  have hw : 0 < 1-8*ε^2 := by nlinarith
  refine spreadFraction_eventually_lt_flat H hmax
    (thicken_firstSites_subset (m := 2) (d := n-(R+2)) (by omega)) ?_ q a ?_
  · rw [hL]
    nlinarith
  · rw [hL, hA]
    exact (flat_arith hq hqR).trans_lt hb

/-- **The spread deficit tail on the Gaussian chain.** Almost surely, on every prefix of K
sites: if R + 2 ≤ K, q ≥ 1 and 512 q 2^R ≤ 2^K (1 - 8ε²), the fits of spread R occupy
eventually less than any b above 2^{-q} of the window [a, T]. -/
theorem gaussian_spread_deficit_sharp_tail :
    ∀ᵐ ω ∂pathPauliDisorderLaw, ∀ k : ℕ,
      let N := k+3
      let H : selfAdjoint (Register N) :=
        ⟨pathHamiltonian (pathPauliDisorderShell ω (k+1)), isSelfAdjoint_pathHamiltonian _⟩
      ∀ R q : ℕ, R+2 ≤ N → 1 ≤ q → ∀ ε : ℝ, 512*(q:ℝ)*2^R ≤ 2^N*(1-8*ε^2) →
        ∀ a b : ℝ, (1/2:ℝ)^q < b → ∀ᶠ T : ℝ in atTop, spreadFraction H R ε a T < b := by
  filter_upwards [gaussian_path_all_prefixes_maximally_projective] with ω hω
  intro k N H R q h hq ε hqR a b hb
  exact spreadFraction_eventually_lt_two_site H (hω k) h hq hqR a hb

#print axioms gaussian_spread_deficit_sharp_tail

end
end GaloisForLFunctions.HTGeometry.ShallowTargets.SpreadTail
