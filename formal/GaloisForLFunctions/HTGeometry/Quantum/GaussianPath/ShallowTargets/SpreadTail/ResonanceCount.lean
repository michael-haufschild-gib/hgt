import GaloisForLFunctions.HTGeometry.Quantum.GaussianPath.ShallowTargets.SpreadMaximum.WindowMeans

/-!
# Resonances of cut gap words

A pair word s : [q] → I × I has phase Θ_s = ∑_i (E_{j_i} - E_{k_i}). It is cut by
σ : I → Bool when its first letters lie in σ⁻¹(true) and its second letters in
σ⁻¹(false). For energies without balanced integer relations, Θ_s = Θ_{s'} for two
cut words forces equal letter counts of the first and of the second letters: the
difference of their count vectors is balanced and annihilates E. Words with equal
letter counts differ by a permutation of positions, so at most (q!)² cut words
resonate with a given one.

Consequently, for q gap sums with amplitudes supported on cut pairs, the long-time
mean of |∏_i ∑_p b_{ip} e^{-i(E_j-E_k)t}|² is at most (q!)² ∏_i ∑_p |b_{ip}|², the
moment bound of a decoupled phase chaos.
-/

open Finset Filter Topology
open scoped ComplexConjugate
namespace GaloisForLFunctions.HTGeometry.ShallowTargets.SpreadTail
open SpreadMaximum
noncomputable section

section Counts
variable {α : Type*} [DecidableEq α] {q : ℕ}

/-- Number of positions of a word carrying the letter l. -/
def letterCount (w : Fin q → α) (l : α) : ℕ := (univ.filter fun i => w i = l).card

/-- Words with the same letter counts differ by a permutation of positions. -/
theorem exists_perm_of_letterCount_eq {w w' : Fin q → α}
    (h : ∀ l, letterCount w' l = letterCount w l) :
    ∃ π : Equiv.Perm (Fin q), ∀ i, w' i = w (π i) := by
  have e (l : α) : {i // w' i = l} ≃ {i // w i = l} :=
    Fintype.equivOfCardEq (by rw [Fintype.card_subtype, Fintype.card_subtype]; exact h l)
  exact ⟨Equiv.ofFiberEquiv e, fun i => (Equiv.ofFiberEquiv_map e i).symm⟩

variable [Fintype α]

/-- At most q! words share the letter counts of a given word. -/
theorem card_sameCount_le (w : Fin q → α) :
    (univ.filter fun w' : Fin q → α => ∀ l, letterCount w' l = letterCount w l).card ≤
      q.factorial := by
  calc _ ≤ (univ.image fun π : Equiv.Perm (Fin q) => w ∘ π).card := by
        refine card_le_card fun w' hw' => ?_
        obtain ⟨π, hπ⟩ := exists_perm_of_letterCount_eq (mem_filter.mp hw').2
        exact mem_image.mpr ⟨π, mem_univ _, funext fun i => (hπ i).symm⟩
    _ ≤ (univ : Finset (Equiv.Perm (Fin q))).card := card_image_le
    _ = q.factorial := by rw [card_univ, Fintype.card_perm, Fintype.card_fin]

/-- A function summed along a word is its letter-count weighted sum. -/
theorem sum_comp_eq_letterCount (w : Fin q → α) (E : α → ℝ) :
    ∑ i, E (w i) = ∑ l, (letterCount w l : ℝ)*E l := by
  calc ∑ i, E (w i) = ∑ i, ∑ l, if w i = l then E l else 0 := by
        refine sum_congr rfl fun i _ => ?_
        rw [sum_ite_eq, if_pos (mem_univ _)]
    _ = ∑ l, ∑ i, if w i = l then E l else 0 := sum_comm
    _ = _ := by
        refine sum_congr rfl fun l _ => ?_
        rw [← sum_filter, sum_const, nsmul_eq_mul, letterCount]

theorem sum_letterCount (w : Fin q → α) : ∑ l, (letterCount w l : ℝ) = q := by
  have h := sum_comp_eq_letterCount w fun _ => (1:ℝ)
  simp only [mul_one, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul] at h
  exact h.symm

end Counts

section Resonance
variable {I : Type*} [Fintype I] [DecidableEq I] {q : ℕ}

/-- Phase of a pair word: the sum of its gaps. -/
def pairPhase (E : I → ℝ) (s : Fin q → I × I) : ℝ := ∑ i, (E (s i).1-E (s i).2)

/-- A pair word is cut by σ when its first letters lie in σ⁻¹(true) and its second
letters in σ⁻¹(false). -/
abbrev IsCut (σ : I → Bool) (s : Fin q → I × I) : Prop :=
  ∀ i, σ (s i).1 = true ∧ σ (s i).2 = false

/-- **Resonant cut words have equal letter counts.** -/
theorem letterCount_eq_of_pairPhase_eq {E : I → ℝ} (hE : MaximallyProjectiveEnergy E)
    {σ : I → Bool} {s s' : Fin q → I × I} (hs : IsCut σ s) (hs' : IsCut σ s')
    (h : pairPhase E s' = pairPhase E s) :
    (∀ l, letterCount (fun i => (s' i).1) l = letterCount (fun i => (s i).1) l) ∧
      ∀ l, letterCount (fun i => (s' i).2) l = letterCount (fun i => (s i).2) l := by
  obtain ⟨v, hv⟩ : ∃ v : I → ℤ, ∀ l, v l = (letterCount (fun i => (s' i).1) l : ℤ)-
      letterCount (fun i => (s' i).2) l-letterCount (fun i => (s i).1) l+
        letterCount (fun i => (s i).2) l := ⟨_, fun _ => rfl⟩
  have hbal : SpectralCharacterBalanced v := by
    show ∑ l, v l = 0
    have hr : ((∑ l, v l : ℤ) : ℝ) = 0 := by
      push_cast
      simp only [hv]
      push_cast
      simp only [sum_add_distrib, sum_sub_distrib, sum_letterCount]
      ring
    exact_mod_cast hr
  have hval : ∑ l, (v l : ℝ)*E l = 0 := by
    simp only [hv]
    push_cast
    simp only [add_mul, sub_mul, sum_add_distrib, sum_sub_distrib,
      ← sum_comp_eq_letterCount]
    unfold pairPhase at h
    rw [sum_sub_distrib, sum_sub_distrib] at h
    linarith
  have hv0 := hE v hbal hval
  have hzero (w : Fin q → I) (l : I) (hw : ∀ i, w i ≠ l) : letterCount w l = 0 :=
    card_eq_zero.mpr (filter_eq_empty_iff.mpr fun i _ => hw i)
  have e (l : I) := (hv l).symm.trans (congrFun hv0 l)
  have hT (w : Fin q → I) (hw : ∀ i, σ (w i) = true) (l : I) (hl : σ l = false) :
      letterCount w l = 0 :=
    hzero w l fun i hi => by have := hw i; rw [hi, hl] at this; exact Bool.false_ne_true this
  have hF (w : Fin q → I) (hw : ∀ i, σ (w i) = false) (l : I) (hl : σ l = true) :
      letterCount w l = 0 :=
    hzero w l fun i hi => by have := hw i; rw [hi, hl] at this; exact absurd this (by decide)
  constructor
  · intro l
    cases hl : σ l
    · rw [hT _ (fun i => (hs' i).1) l hl, hT _ (fun i => (hs i).1) l hl]
    · have el := e l
      rw [hF _ (fun i => (hs' i).2) l hl, hF _ (fun i => (hs i).2) l hl] at el
      simp only [Pi.zero_apply] at el
      omega
  · intro l
    cases hl : σ l
    · have el := e l
      rw [hT _ (fun i => (hs' i).1) l hl, hT _ (fun i => (hs i).1) l hl] at el
      simp only [Pi.zero_apply] at el
      omega
    · rw [hF _ (fun i => (hs' i).2) l hl, hF _ (fun i => (hs i).2) l hl]

/-- **Resonance count.** At most (q!)² cut words share the phase of a cut word. -/
theorem card_resonant_le {E : I → ℝ} (hE : MaximallyProjectiveEnergy E) {σ : I → Bool}
    {s : Fin q → I × I} (hs : IsCut σ s) :
    (univ.filter fun s' : Fin q → I × I => IsCut σ s' ∧ pairPhase E s' = pairPhase E s).card ≤
      q.factorial^2 := by
  set A₁ := univ.filter fun w : Fin q → I =>
    ∀ l, letterCount w l = letterCount (fun i => (s i).1) l
  set A₂ := univ.filter fun w : Fin q → I =>
    ∀ l, letterCount w l = letterCount (fun i => (s i).2) l
  calc _ ≤ ((A₁ ×ˢ A₂).image fun w : (Fin q → I) × (Fin q → I) => fun i => (w.1 i, w.2 i)).card := by
        refine card_le_card fun s' hs' => ?_
        obtain ⟨hcut, hph⟩ := (mem_filter.mp hs').2
        obtain ⟨h1, h2⟩ := letterCount_eq_of_pairPhase_eq hE hs hcut hph
        exact mem_image.mpr ⟨((fun i => (s' i).1), fun i => (s' i).2),
          mem_product.mpr ⟨mem_filter.mpr ⟨mem_univ _, h1⟩, mem_filter.mpr ⟨mem_univ _, h2⟩⟩, rfl⟩
    _ ≤ (A₁ ×ˢ A₂).card := card_image_le
    _ ≤ q.factorial^2 := by
        rw [card_product, sq]
        exact Nat.mul_le_mul (card_sameCount_le _) (card_sameCount_le _)

end Resonance

/-- **Resonant sums.** If at most N indices with nonzero coefficient share the frequency
of any index with nonzero coefficient, the resonant pair sum is at most N ∑_p |c_p|². -/
theorem resonant_sum_le {ι : Type*} [Fintype ι] [DecidableEq ι] (c : ι → ℂ) (θ : ι → ℝ)
    (N : ℕ) (hN : ∀ p, c p ≠ 0 → (univ.filter fun p' => c p' ≠ 0 ∧ θ p' = θ p).card ≤ N) :
    (∑ p, ∑ p', if θ p = θ p' then c p*conj (c p') else 0).re ≤ N*∑ p, ‖c p‖^2 := by
  obtain ⟨G, hG⟩ : ∃ G : ι → ι → ℝ, ∀ p p',
      G p p' = if c p ≠ 0 ∧ c p' ≠ 0 ∧ θ p' = θ p then 1 else 0 := ⟨_, fun _ _ => rfl⟩
  have hG0 (p p' : ι) : 0 ≤ G p p' := by rw [hG]; split_ifs <;> norm_num
  have hGs (p p' : ι) : G p p' = G p' p := by
    rw [hG, hG]
    by_cases h : c p ≠ 0 ∧ c p' ≠ 0 ∧ θ p' = θ p
    · rw [if_pos h, if_pos ⟨h.2.1, h.1, h.2.2.symm⟩]
    · rw [if_neg h, if_neg fun h' => h ⟨h'.2.1, h'.1, h'.2.2.symm⟩]
  have h1 : (∑ p, ∑ p', if θ p = θ p' then c p*conj (c p') else 0).re ≤
      ∑ p, ∑ p', G p p'*(‖c p‖*‖c p'‖) := by
    rw [Complex.re_sum]
    refine sum_le_sum fun p _ => ?_
    rw [Complex.re_sum]
    refine sum_le_sum fun p' _ => ?_
    by_cases hθ : θ p = θ p'
    · rw [if_pos hθ]
      by_cases hp : c p = 0
      · simp [hp]
      by_cases hp' : c p' = 0
      · simp [hp']
      rw [hG, if_pos ⟨hp, hp', hθ.symm⟩, one_mul]
      calc (c p*conj (c p')).re ≤ ‖c p*conj (c p')‖ := Complex.re_le_norm _
        _ = ‖c p‖*‖c p'‖ := by rw [norm_mul, Complex.norm_conj]
    · rw [if_neg hθ, Complex.zero_re]
      exact mul_nonneg (hG0 p p') (by positivity)
  have hrow (p : ι) : ∑ p', G p p' ≤ N := by
    by_cases hp : c p = 0
    · simp only [hG, hp, ne_eq, not_true_eq_false, false_and, if_false, sum_const_zero]
      positivity
    · have hc : ∑ p', G p p' = ((univ.filter fun p' => c p' ≠ 0 ∧ θ p' = θ p).card : ℝ) := by
        simp only [hG, ne_eq, hp, not_false_eq_true, true_and]
        rw [sum_boole]
      rw [hc]
      exact_mod_cast hN p hp
  have hsym : ∑ p, ∑ p', G p p'*‖c p'‖^2 = ∑ p, ∑ p', G p p'*‖c p‖^2 := by
    rw [Finset.sum_comm]
    exact sum_congr rfl fun p _ => sum_congr rfl fun p' _ => by rw [hGs]
  calc _ ≤ ∑ p, ∑ p', G p p'*(‖c p‖*‖c p'‖) := h1
    _ ≤ ∑ p, ∑ p', (G p p'*‖c p‖^2/2+G p p'*‖c p'‖^2/2) := by
        refine sum_le_sum fun p _ => sum_le_sum fun p' _ => ?_
        nlinarith [mul_nonneg (hG0 p p') (sq_nonneg (‖c p‖-‖c p'‖))]
    _ = ∑ p, ∑ p', G p p'*‖c p‖^2 := by
        simp only [sum_add_distrib, ← sum_div, hsym]
        ring
    _ = ∑ p, ‖c p‖^2*∑ p', G p p' := by
        refine sum_congr rfl fun p _ => ?_
        rw [mul_sum]
        exact sum_congr rfl fun p' _ => by ring
    _ ≤ ∑ p, ‖c p‖^2*N := sum_le_sum fun p _ => mul_le_mul_of_nonneg_left (hrow p) (by positivity)
    _ = N*∑ p, ‖c p‖^2 := by
        rw [mul_sum]
        exact sum_congr rfl fun p _ => by ring

section Window
variable {I : Type*} [Fintype I] [DecidableEq I] {q : ℕ}

/-- Gap exponential e^{-i(E_j - E_k)t} of a pair p = (j, k). -/
def gapExp (E : I → ℝ) (p : I × I) (t : ℝ) : ℂ :=
  Complex.exp (-Complex.I*((E p.1-E p.2:ℝ):ℂ)*(t:ℂ))

omit [Fintype I] [DecidableEq I] in
theorem continuous_gapExp (E : I → ℝ) (p : I × I) : Continuous (gapExp E p) := by
  unfold gapExp
  fun_prop

omit [DecidableEq I] in
/-- A product of q gap sums is a gap sum over pair words. -/
theorem prod_gapSum (E : I → ℝ) (b : Fin q → I × I → ℂ) (t : ℝ) :
    ∏ i, ∑ p, b i p*gapExp E p t =
      ∑ s : Fin q → I × I, (∏ i, b i (s i))*
        Complex.exp (-Complex.I*(pairPhase E s:ℂ)*(t:ℂ)) := by
  rw [Fintype.prod_sum]
  refine sum_congr rfl fun s _ => ?_
  rw [prod_mul_distrib]
  congr 1
  unfold gapExp pairPhase
  rw [← Complex.exp_sum]
  congr 1
  push_cast
  rw [mul_sum, sum_mul]

/-- **Long-time mean square of a decoupled gap product.** For q gap sums whose
amplitudes vanish off the cut pairs of σ, the window means of
|∏_i ∑_p b_{ip} e^{-i(E_j-E_k)t}|² converge to a limit at most (q!)² ∏_i ∑_p |b_{ip}|². -/
theorem exists_tendsto_window_cutProd {E : I → ℝ} (hE : MaximallyProjectiveEnergy E)
    (σ : I → Bool) (b : Fin q → I × I → ℂ)
    (hb : ∀ i p, b i p ≠ 0 → σ p.1 = true ∧ σ p.2 = false) (a : ℝ) :
    ∃ l : ℝ, Tendsto (fun T : ℝ => (∫ t in a..T, ‖∏ i, ∑ p, b i p*gapExp E p t‖^2)/(T-a))
        atTop (𝓝 l) ∧ l ≤ (q.factorial:ℝ)^2*∏ i, ∑ p, ‖b i p‖^2 := by
  refine ⟨_, (tendsto_window_normSq (fun s : Fin q → I × I => ∏ i, b i (s i))
    (pairPhase E) a).congr fun T => ?_, ?_⟩
  · congr 1
    exact intervalIntegral.integral_congr fun t _ => by simp only [prod_gapSum]
  · refine (resonant_sum_le _ (pairPhase E) (q.factorial^2) fun s hs => ?_).trans_eq ?_
    · have hcut : IsCut σ s := fun i => hb i (s i) fun h0 => hs (prod_eq_zero (mem_univ i) h0)
      refine (card_le_card fun s' hs' => ?_).trans (card_resonant_le hE hcut)
      obtain ⟨h1, h2⟩ := (mem_filter.mp hs').2
      exact mem_filter.mpr ⟨mem_univ _,
        fun i => hb i (s' i) fun h0 => h1 (prod_eq_zero (mem_univ i) h0), h2⟩
    · push_cast
      congr 1
      rw [Fintype.prod_sum]
      refine sum_congr rfl fun s _ => ?_
      rw [norm_prod, ← prod_pow]

end Window

end
end GaloisForLFunctions.HTGeometry.ShallowTargets.SpreadTail
