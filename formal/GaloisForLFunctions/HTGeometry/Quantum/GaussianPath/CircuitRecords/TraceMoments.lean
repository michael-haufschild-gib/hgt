import GaloisForLFunctions.HTGeometry.Quantum.GaussianPath.ShallowTargets.SpreadRecords.SparseOnset
import GaloisForLFunctions.HTGeometry.Quantum.CircuitWindows.SharpOccupation.BudgetOccupation
import GaloisForLFunctions.HTGeometry.UniformFixedErrorSpectralTorusCircuitHardnessLaw
import GaloisForLFunctions.HTGeometry.SpectralObservedOrbitDimension
import GaloisForLFunctions.HTGeometry.EternityObservableHorizonLaw

/-!
# Trace moments of circuit fits on finite records

If e^{-itH} is within 7/20 of z W for a unitary W, then |tr(W* e^{-itH})| ≥ (13/20) D. In the
eigenbasis tr(W* e^{-itH}) = ∑_j w_j e^{-iE_j t} with ∑_j |w_j|² ≤ D, because the diagonal of the
unitary V* W* V has entries of modulus at most one. The 2q-th power of this single-level sum is
a nonnegative exponential sum over pairs of words of q levels, with frequencies
Θ(j) - Θ(j'). With maximally projective energies at most q! words share a phase, so its
long-time mean is at most q! D^q, against the threshold (13/20)^{2q} D^{2q} at a fit.

On a record the slow frequencies are coded by the two multisets of the letters of j and j' on
a set S of exceptional levels, and the differences of two harmonics are charges of ℓ¹-norm at
most 4q. So if these charges are δ-separated off S, every record of length 4 D^{2q}/δ, from any
origin, spends at most
  N_s · ((|S| + q choose q)^2 + 2) · q! · (400/(169 D))^q
of its time within ε ≤ 1/10 of circuits of at most s gates, where N_s bounds the quarter net
of s-gate circuits. With q of order K the factor is 2^{-K²(1-o(1))} and the budget can reach
order K²/log K: superlinear complexity on records of length 2^{O(K²)}/δ.
-/

open Finset Filter Topology MeasureTheory Set
open scoped Matrix.Norms.L2Operator ComplexConjugate
namespace GaloisForLFunctions.HTGeometry.CircuitRecords
open ShallowTargets ShallowTargets.SpreadTail ShallowTargets.SpreadRecords SharpOccupation
noncomputable section

section Words
variable {I : Type*} [Fintype I] [DecidableEq I] {q : ℕ}

/-- Signed letter counts of a pair of words. -/
def wordHarmonic (w : (Fin q → I) × (Fin q → I)) (j : I) : ℤ :=
  (letterCount w.1 j:ℤ)-letterCount w.2 j

theorem wordPhase_sub_eq (E : I → ℝ) (w : (Fin q → I) × (Fin q → I)) :
    wordPhase E w.1-wordPhase E w.2 = ∑ j, (wordHarmonic w j:ℝ)*E j := by
  unfold wordPhase wordHarmonic
  rw [sum_comp_eq_letterCount w.1 E, sum_comp_eq_letterCount w.2 E, ← sum_sub_distrib]
  refine sum_congr rfl fun j _ => ?_
  push_cast
  ring

theorem sum_wordHarmonic (w : (Fin q → I) × (Fin q → I)) : ∑ j, wordHarmonic w j = 0 := by
  have h : ((∑ j, wordHarmonic w j : ℤ) : ℝ) = 0 := by
    unfold wordHarmonic
    push_cast
    rw [sum_sub_distrib, sum_letterCount, sum_letterCount, sub_self]
  exact_mod_cast h

theorem sum_natAbs_wordHarmonic_le (w : (Fin q → I) × (Fin q → I)) :
    ∑ j, (wordHarmonic w j).natAbs ≤ 2*q := by
  have h1 := sum_letterCount_nat w.1
  have h2 := sum_letterCount_nat w.2
  calc ∑ j, (wordHarmonic w j).natAbs ≤ ∑ j, (letterCount w.1 j + letterCount w.2 j) :=
        Finset.sum_le_sum fun j _ => by unfold wordHarmonic; omega
    _ = 2*q := by rw [Finset.sum_add_distrib, h1, h2]; ring

omit [Fintype I] in
theorem wordHarmonic_eq_of_key_eq (S : Finset I) {w w' : (Fin q → I) × (Fin q → I)}
    (h : (wordKey S w.1, wordKey S w.2) = (wordKey S w'.1, wordKey S w'.2)) {j : I}
    (hj : j ∈ S) : wordHarmonic w j = wordHarmonic w' j := by
  simp only [Prod.mk.injEq] at h
  obtain ⟨h1, h2⟩ := h
  unfold wordHarmonic
  rw [← count_wordKey S _ hj, ← count_wordKey S _ hj, h1, h2, count_wordKey S _ hj,
    count_wordKey S _ hj]

/-- **Slow word frequencies.** If every nonzero balanced charge of ℓ¹-norm at most 4q
vanishing on S has |∑_j m_j E_j| ≥ δ, the frequencies Θ(j) - Θ(j') below δ/2 number at most
the square of the number of multisets of size q on S plus a blank. -/
theorem card_slow_le_words (E : I → ℝ) (S : Finset I) {δ : ℝ}
    (hsep : ∀ m : I → ℤ, m ≠ 0 → (∀ j ∈ S, m j = 0) → ∑ j, m j = 0 →
      ∑ j, (m j).natAbs ≤ 4*q → δ ≤ |∑ j, (m j:ℝ)*E j|) :
    ((Finset.univ.image fun w : (Fin q → I) × (Fin q → I) => wordPhase E w.1-wordPhase E w.2).filter
      fun x => |x| < δ/2).card ≤ (Fintype.card (Sym (Option S) q))^2 := by
  classical
  set W := (Finset.univ : Finset ((Fin q → I) × (Fin q → I))).filter
    fun w => |wordPhase E w.1-wordPhase E w.2| < δ/2 with hW
  let kp := fun w : (Fin q → I) × (Fin q → I) =>
    ((wordKey S w.1, wordKey S w.2), wordPhase E w.1-wordPhase E w.2)
  have hsub : ((Finset.univ.image fun w : (Fin q → I) × (Fin q → I) =>
      wordPhase E w.1-wordPhase E w.2).filter fun x => |x| < δ/2) ⊆ (W.image kp).image Prod.snd := by
    intro x hx
    obtain ⟨hx1, hx2⟩ := mem_filter.mp hx
    obtain ⟨b, _, hb⟩ := Finset.mem_image.mp hx1
    rw [Finset.image_image]
    exact Finset.mem_image.mpr ⟨b, mem_filter.mpr ⟨Finset.mem_univ _, hb ▸ hx2⟩, hb⟩
  have hinj : Set.InjOn (fun p : (Sym (Option S) q × Sym (Option S) q) × ℝ => p.1)
      (W.image kp : Set ((Sym (Option S) q × Sym (Option S) q) × ℝ)) := by
    intro p hp p' hp' hpp
    obtain ⟨w, hw, rfl⟩ := Finset.mem_image.mp hp
    obtain ⟨w', hw', rfl⟩ := Finset.mem_image.mp hp'
    have hk : (wordKey S w.1, wordKey S w.2) = (wordKey S w'.1, wordKey S w'.2) := hpp
    have hw1 := (mem_filter.mp hw).2
    have hw2 := (mem_filter.mp hw').2
    refine Prod.ext hk ?_
    show wordPhase E w.1-wordPhase E w.2 = wordPhase E w'.1-wordPhase E w'.2
    by_contra hne
    set m : I → ℤ := fun j => wordHarmonic w j-wordHarmonic w' j
    have hm : m ≠ 0 := by
      intro h0
      apply hne
      rw [wordPhase_sub_eq, wordPhase_sub_eq]
      refine sum_congr rfl fun j _ => ?_
      have := congrFun h0 j
      simp only [m, Pi.zero_apply, sub_eq_zero] at this
      rw [this]
    have hz : ∀ j ∈ S, m j = 0 := fun j hj => by
      simp only [m, wordHarmonic_eq_of_key_eq S hk hj, sub_self]
    have hb : ∑ j, m j = 0 := by
      simp only [m, sum_sub_distrib, sum_wordHarmonic, sub_self]
    have hl1 : ∑ j, (m j).natAbs ≤ 4*q := by
      have h1 := sum_natAbs_wordHarmonic_le w
      have h2 := sum_natAbs_wordHarmonic_le w'
      calc ∑ j, (m j).natAbs ≤ ∑ j, ((wordHarmonic w j).natAbs + (wordHarmonic w' j).natAbs) :=
            Finset.sum_le_sum fun j _ => by simp only [m]; omega
        _ ≤ 4*q := by rw [Finset.sum_add_distrib]; omega
    have hs := hsep m hm hz hb hl1
    have heq : ∑ j, (m j:ℝ)*E j =
        (wordPhase E w.1-wordPhase E w.2)-(wordPhase E w'.1-wordPhase E w'.2) := by
      rw [wordPhase_sub_eq, wordPhase_sub_eq, ← sum_sub_distrib]
      refine sum_congr rfl fun j _ => ?_
      simp only [m]
      push_cast
      ring
    rw [heq] at hs
    have := abs_sub (wordPhase E w.1-wordPhase E w.2) (wordPhase E w'.1-wordPhase E w'.2)
    linarith
  calc _ ≤ ((W.image kp).image Prod.snd).card := Finset.card_le_card hsub
    _ ≤ (W.image kp).card := card_image_le
    _ = ((W.image kp).image fun p => p.1).card := (card_image_of_injOn hinj).symm
    _ ≤ Fintype.card (Sym (Option S) q × Sym (Option S) q) := card_le_univ _
    _ = _ := by simp only [Fintype.card_prod]; ring

/-- At most q! words share a phase, so the equal-frequency form of a word sum is at most q!
times its diagonal. -/
theorem re_eqForm_wordPhase_le {E : I → ℝ} (hE : MaximallyProjectiveEnergy E)
    (X : (Fin q → I) → ℂ) :
    (eqForm (wordPhase E) X X).re ≤ q.factorial*∑ J, ‖X J‖^2 := by
  have h := re_sum_class_eqForm_le (ι := Unit) (wordPhase E) (fun _ => 0) (fun J _ => X J)
    q.factorial (card_wordPhase_eq_le hE)
  have hl : (∑ j, ∑ j', if wordPhase E j = wordPhase E j' then
      eqForm (fun _ : Unit => (0:ℝ)) (fun _ => X j) (fun _ => X j') else 0) =
      eqForm (wordPhase E) X X := by
    unfold eqForm
    simp
  have hr (J : Fin q → I) : (eqForm (fun _ : Unit => (0:ℝ)) (fun _ => X J) (fun _ => X J)).re =
      ‖X J‖^2 := by
    unfold eqForm
    simp only [Finset.univ_unique, Finset.sum_singleton, if_true]
    rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_re]
  rw [hl] at h
  simpa only [hr] using h

end Words

variable {n : ℕ}

/-- Diagonal coefficients of W* in the eigenbasis of H. -/
def traceCoeff (H : selfAdjoint (Register n)) (W : Register n) (j : Fin n → Bool) : ℂ :=
  (star (H.2.isHermitian.eigenvectorUnitary : Register n)*star W*
    (H.2.isHermitian.eigenvectorUnitary : Register n)) j j

/-- tr(W* e^{-itH}) in the eigenbasis. -/
theorem trace_star_mul_evolution (H : selfAdjoint (Register n)) (W : Register n) (t : ℝ) :
    Matrix.trace (star W*unitaryEvolution H.val t) =
      ∑ j, traceCoeff H W j*Complex.exp (-(Complex.I*(t*H.2.isHermitian.eigenvalues j))) := by
  set V := (H.2.isHermitian.eigenvectorUnitary : Register n)
  rw [unitaryEvolution_spectral H.2.isHermitian t]
  rw [show star W*(V*Matrix.diagonal (fun i => Complex.exp (-(Complex.I*(t*H.2.isHermitian.eigenvalues i))))*
      star V) = (star W*V*Matrix.diagonal (fun i => Complex.exp (-(Complex.I*(t*H.2.isHermitian.eigenvalues i)))))*
      star V by simp only [Matrix.mul_assoc]]
  rw [Matrix.trace_mul_comm, ← Matrix.mul_assoc, ← Matrix.mul_assoc]
  simp only [Matrix.trace, Matrix.diag, Matrix.mul_diagonal]
  rfl

theorem norm_traceCoeff_le (H : selfAdjoint (Register n)) {W : Register n}
    (hW : W ∈ unitary (Register n)) (j : Fin n → Bool) : ‖traceCoeff H W j‖ ≤ 1 := by
  have hV := (H.2.isHermitian.eigenvectorUnitary).2
  have hM : star (H.2.isHermitian.eigenvectorUnitary : Register n)*star W*
      (H.2.isHermitian.eigenvectorUnitary : Register n) ∈ unitary (Register n) :=
    mul_mem (mul_mem (Unitary.star_mem hV) (Unitary.star_mem hW)) hV
  exact (norm_entry_le_l2_opNorm _ j j).trans (CStarRing.norm_of_mem_unitary hM).le

/-- A fit within e < 1 of z W forces |tr(W* e^{-itH})| ≥ (1 - e) D. -/
theorem norm_trace_ge_of_fit (H : selfAdjoint (Register n)) {W : Register n}
    (hW : W ∈ unitary (Register n)) {z : ℂ} (hz : ‖z‖ = 1) {t e : ℝ}
    (h : ‖unitaryEvolution H.val t-z • W‖ ≤ e) :
    (1-e)*2^n ≤ ‖Matrix.trace (star W*unitaryEvolution H.val t)‖ := by
  set D : ℝ := 2^n with hD
  have hcard : (Fintype.card (Fin n → Bool) : ℝ) = D := by simp [hD]
  have hWW : star W*W = 1 := Unitary.star_mul_self_of_mem hW
  have hsplit : star W*unitaryEvolution H.val t =
      z • (1:Register n)+star W*(unitaryEvolution H.val t-z • W) := by
    rw [Matrix.mul_sub, Matrix.mul_smul, hWW]
    abel
  have htr1 : Matrix.trace (z • (1:Register n)) = z*D := by
    rw [Matrix.trace_smul, Matrix.trace_one, smul_eq_mul, ← hcard]
    push_cast
    ring
  have hB : ‖Matrix.trace (star W*(unitaryEvolution H.val t-z • W))‖ ≤ D*e := by
    set B := star W*(unitaryEvolution H.val t-z • W)
    have hBn : ‖B‖ ≤ e := by
      calc ‖B‖ ≤ ‖star W‖*‖unitaryEvolution H.val t-z • W‖ := norm_mul_le _ _
        _ ≤ 1*e := by
            refine mul_le_mul (CStarRing.norm_of_mem_unitary (Unitary.star_mem hW)).le h
              (norm_nonneg _) zero_le_one
        _ = e := one_mul e
    calc ‖Matrix.trace B‖ ≤ ∑ i, ‖B i i‖ := norm_sum_le _ _
      _ ≤ ∑ _i : Fin n → Bool, e := Finset.sum_le_sum fun i _ =>
          (norm_entry_le_l2_opNorm B i i).trans hBn
      _ = D*e := by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, hcard]
  rw [hsplit, Matrix.trace_add, htr1]
  have h1 : ‖z*D‖ = D := by rw [norm_mul, hz, one_mul, Complex.norm_real, Real.norm_eq_abs,
    abs_of_pos (by positivity)]
  have h2 := norm_sub_norm_le (z*D) (-(Matrix.trace (star W*(unitaryEvolution H.val t-z • W))))
  rw [sub_neg_eq_add, norm_neg, h1] at h2
  nlinarith [h2, hB]

/-- The normalized trace moment |tr(W* e^{-itH})/D|^{2q}. -/
def traceMoment (H : selfAdjoint (Register n)) (W : Register n) (q : ℕ) (t : ℝ) : ℝ :=
  (‖Matrix.trace (star W*unitaryEvolution H.val t)‖/2^n)^(2*q)

/-- Word coefficients ∏_i w_{J_i} with w = traceCoeff/D. -/
def wordCoeff (H : selfAdjoint (Register n)) (W : Register n) {q : ℕ} (J : Fin q → Fin n → Bool) : ℂ :=
  ∏ i, traceCoeff H W (J i)/2^n

/-- The trace moment is the squared modulus of a word sum. -/
theorem traceMoment_eq (H : selfAdjoint (Register n)) (W : Register n) (q : ℕ) (t : ℝ) :
    traceMoment H W q t = ‖∑ J : Fin q → Fin n → Bool, wordCoeff H W J*
      Complex.exp (-Complex.I*(wordPhase H.2.isHermitian.eigenvalues J:ℂ)*(t:ℂ))‖^2 := by
  set E := H.2.isHermitian.eigenvalues
  have hsum : Matrix.trace (star W*unitaryEvolution H.val t)/2^n =
      ∑ j, traceCoeff H W j/2^n*Complex.exp (-Complex.I*(E j:ℂ)*(t:ℂ)) := by
    rw [trace_star_mul_evolution, Finset.sum_div]
    refine sum_congr rfl fun j _ => ?_
    rw [div_mul_eq_mul_div]
    congr 2
    ring_nf
    rfl
  have hpow : (Matrix.trace (star W*unitaryEvolution H.val t)/2^n)^q =
      ∑ J : Fin q → Fin n → Bool, wordCoeff H W J*
        Complex.exp (-Complex.I*(wordPhase E J:ℂ)*(t:ℂ)) := by
    rw [hsum, Fintype.sum_pow]
    refine sum_congr rfl fun J _ => ?_
    rw [Finset.prod_mul_distrib]
    unfold wordCoeff wordPhase
    congr 1
    rw [← Complex.exp_sum]
    congr 1
    push_cast
    rw [Finset.mul_sum, Finset.sum_mul]
  unfold traceMoment
  rw [← hpow, norm_pow, norm_div, Complex.norm_pow, Complex.norm_ofNat, ← pow_mul, mul_comm q 2]

theorem sum_normSq_wordCoeff_le (H : selfAdjoint (Register n)) {W : Register n}
    (hW : W ∈ unitary (Register n)) (q : ℕ) :
    ∑ J : Fin q → Fin n → Bool, ‖wordCoeff H W J‖^2 ≤ (1/(2:ℝ)^n)^q := by
  have hw : ∑ j, ‖traceCoeff H W j/2^n‖^2 ≤ 1/(2:ℝ)^n := by
    have hD : (0:ℝ) < 2^n := by positivity
    calc ∑ j, ‖traceCoeff H W j/2^n‖^2 ≤ ∑ _j : Fin n → Bool, (1/(2:ℝ)^n)^2 :=
          Finset.sum_le_sum fun j _ => by
            rw [norm_div, Complex.norm_pow, Complex.norm_ofNat, div_pow]
            rw [one_div, inv_pow, ← one_div]
            exact div_le_div_of_nonneg_right (pow_le_one₀ (norm_nonneg _)
              (norm_traceCoeff_le H hW j)) (by positivity)
      _ = 1/(2:ℝ)^n := by
          rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
          simp only [Fintype.card_fun, Fintype.card_bool, Fintype.card_fin]
          push_cast
          field_simp
  calc ∑ J : Fin q → Fin n → Bool, ‖wordCoeff H W J‖^2 =
        ∑ J : Fin q → Fin n → Bool, ∏ i, ‖traceCoeff H W (J i)/2^n‖^2 :=
        sum_congr rfl fun J _ => by unfold wordCoeff; rw [norm_prod, ← Finset.prod_pow]
    _ = (∑ j, ‖traceCoeff H W j/2^n‖^2)^q := by
        rw [Fintype.sum_pow]
    _ ≤ _ := pow_le_pow_left₀ (by positivity) hw q

/-- **Trace moments on one target.** With maximally projective energies and the charges of
ℓ¹-norm at most 4q δ-separated off S, the dates of a record of length 4 D^{2q}/δ at which
|tr(W* e^{-itH})| ≥ (13/20) D occupy at most ((|S| + q choose q)^2 + 2) q!/((169/400) D)^q of it. -/
theorem traceMoment_record_le (H : selfAdjoint (Register n))
    (hmax : MaximallyProjectiveEnergy H.2.isHermitian.eigenvalues) {q : ℕ}
    {S : Finset (Fin n → Bool)} {δ : ℝ} (hδ : 0 < δ)
    (hsep : ∀ m : (Fin n → Bool) → ℤ, m ≠ 0 → (∀ j ∈ S, m j = 0) → ∑ j, m j = 0 →
      ∑ j, (m j).natAbs ≤ 4*q → δ ≤ |∑ j, (m j:ℝ)*H.2.isHermitian.eigenvalues j|)
    {W : Register n} (hW : W ∈ unitary (Register n)) (u T : ℝ)
    (hT : 4*((2:ℝ)^n)^(2*q) ≤ T*δ) :
    volume.real ({t | (13/20:ℝ)^(2*q) ≤ traceMoment H W q t} ∩ Icc u (u+T)) ≤
      (((((S.card+q).choose q)^2 : ℕ) : ℝ)+2)*(q.factorial/((169/400)*(2:ℝ)^n)^q)*T := by
  set E := H.2.isHermitian.eigenvalues
  let a : (Fin q → Fin n → Bool) × (Fin q → Fin n → Bool) → ℂ :=
    fun w => wordCoeff H W w.1*conj (wordCoeff H W w.2)
  let θ : (Fin q → Fin n → Bool) × (Fin q → Fin n → Bool) → ℝ :=
    fun w => wordPhase E w.1-wordPhase E w.2
  have hG : ∀ t, (traceMoment H W q t : ℂ) = SpreadRecords.expSum a θ t :=
    fun t => by rw [traceMoment_eq, normSq_expSum_eq]; rfl
  have hG0 : ∀ t, 0 ≤ traceMoment H W q t := fun t => by unfold traceMoment; positivity
  have hl : Tendsto (fun T : ℝ => (∫ t in (0:ℝ)..T, traceMoment H W q t)/(T-0)) atTop
      (𝓝 (eqForm (wordPhase E) (wordCoeff (q := q) H W) (wordCoeff (q := q) H W)).re) := by
    refine (tendsto_window_eqForm (wordPhase E) (wordCoeff (q := q) H W) 0).congr fun T => ?_
    congr 1
    exact intervalIntegral.integral_congr fun t _ => (traceMoment_eq H W q t).symm
  have hle : (eqForm (wordPhase E) (wordCoeff (q := q) H W) (wordCoeff (q := q) H W)).re ≤
      q.factorial*(1/(2:ℝ)^n)^q :=
    (re_eqForm_wordPhase_le hmax _).trans
      (mul_le_mul_of_nonneg_left (sum_normSq_wordCoeff_le H hW q) (by positivity))
  have hslow : ((Finset.univ.image θ).filter fun x => |x| < δ/2).card ≤
      ((S.card+q).choose q)^2 := by
    have h := card_slow_le_words E S hsep
    rw [card_sym_option] at h
    exact h
  have hT0 : 0 < T := by
    have : (0:ℝ) < 4*((2:ℝ)^n)^(2*q) := by positivity
    by_contra h
    push Not at h
    nlinarith
  have himg : ((Finset.univ.image θ).card : ℝ) ≤ ((2:ℝ)^n)^(2*q) := by
    have h2 := Finset.card_image_le (s := (Finset.univ : Finset ((Fin q → Fin n → Bool) ×
      (Fin q → Fin n → Bool)))) (f := θ)
    rw [Finset.card_univ] at h2
    have h3 : Fintype.card ((Fin q → Fin n → Bool) × (Fin q → Fin n → Bool)) = (2^n)^(2*q) := by
      simp only [Fintype.card_prod, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin]
      ring
    rw [h3] at h2
    exact_mod_cast h2
  have hpay : 2*((Finset.univ.image θ).card : ℝ) ≤ T*(δ/2) := by linarith
  have hκ : (0:ℝ) < (13/20)^(2*q) := by positivity
  have hcont : Continuous (traceMoment H W q) := continuous_of_expSum hG
  have hU : MeasurableSet {t | (13/20:ℝ)^(2*q) ≤ traceMoment H W q t} :=
    (isClosed_le continuous_const hcont).measurableSet
  have hvol := volume_le_of_expSum_image hU hG hG0 hκ (fun t ht => ht) hl (half_pos hδ) hT0
    hpay hslow u
  refine hvol.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left ?_ (by positivity))
    hT0.le)
  rw [div_le_div_iff₀ hκ (by positivity)]
  calc (eqForm (wordPhase E) (wordCoeff (q := q) H W) (wordCoeff (q := q) H W)).re*((169/400)*(2:ℝ)^n)^q
      ≤ (q.factorial*(1/(2:ℝ)^n)^q)*((169/400)*(2:ℝ)^n)^q :=
        mul_le_mul_of_nonneg_right hle (by positivity)
    _ = q.factorial*((1/(2:ℝ)^n)*((169/400)*(2:ℝ)^n))^q := by ring
    _ = q.factorial*(13/20:ℝ)^(2*q) := by
        rw [show (1/(2:ℝ)^n)*((169/400)*(2:ℝ)^n) = 169/400 by field_simp, pow_mul]
        norm_num

/-- **Superlinear complexity on records under sparse separation.** With maximally projective
energies and the charges of ℓ¹-norm at most 4q δ-separated off S, every record [u, u + T] with
4 D^{2q} ≤ Tδ spends at most N_s ((|S| + q choose q)^2 + 2) q!/((169/400) D)^q of its time within
ε ≤ 1/10 of circuits of at most s gates, N_s the quarter-net bound of s-gate circuits. -/
theorem circuit_record_sparse (H : selfAdjoint (Register n))
    (hmax : MaximallyProjectiveEnergy H.2.isHermitian.eigenvalues) {q : ℕ}
    {S : Finset (Fin n → Bool)} {δ : ℝ} (hδ : 0 < δ)
    (hsep : ∀ m : (Fin n → Bool) → ℤ, m ≠ 0 → (∀ j ∈ S, m j = 0) → ∑ j, m j = 0 →
      ∑ j, (m j).natAbs ≤ 4*q → δ ≤ |∑ j, (m j:ℝ)*H.2.isHermitian.eigenvalues j|)
    (s : ℕ) {ε : ℝ} (hε : ε ≤ 1/10) (u T : ℝ) (hT : 4*((2:ℝ)^n)^(2*q) ≤ T*δ) :
    volume.real (visitSet H s ε ∩ Icc u (u+T)) ≤ atMostQuarterCircuitEntropyBound n s*
      ((((((S.card+q).choose q)^2 : ℕ) : ℝ)+2)*(q.factorial/((169/400)*(2:ℝ)^n)^q))*T := by
  classical
  set Net := atMostQuarterCircuitNet n s
  have hsub : visitSet H s ε ∩ Icc u (u+T) ⊆ ⋃ W ∈ Net,
      {t | (13/20:ℝ)^(2*q) ≤ traceMoment H W.val q t} ∩ Icc u (u+T) := by
    rintro t ⟨⟨z, hz, C, hC, hfit⟩, htI⟩
    obtain ⟨W, hW, hdist⟩ := atMostQuarterCircuitNet_cover C hC
    refine mem_iUnion₂.mpr ⟨W, hW, ?_, htI⟩
    have hb : ‖z • (C.eval : Register n)-z • (W : Register n)‖ ≤ 1/4 := by
      rw [← smul_sub, norm_smul, hz, one_mul]
      simpa only [dist_eq_norm] using hdist
    have hfit' : ‖unitaryEvolution H.val t-z • (W : Register n)‖ ≤ 7/20 := by
      calc ‖unitaryEvolution H.val t-z • (W : Register n)‖ ≤
            ‖unitaryEvolution H.val t-z • (C.eval : Register n)‖+
              ‖z • (C.eval : Register n)-z • (W : Register n)‖ := norm_sub_le_norm_sub_add_norm_sub _ _ _
        _ ≤ ε+1/4 := add_le_add hfit hb
        _ ≤ 7/20 := by linarith
    have htr := norm_trace_ge_of_fit H W.2 hz hfit'
    show (13/20:ℝ)^(2*q) ≤ traceMoment H W.val q t
    unfold traceMoment
    refine pow_le_pow_left₀ (by norm_num) ?_ _
    rw [le_div_iff₀ (by positivity)]
    linarith
  have hfin : ∀ W ∈ Net, volume ({t | (13/20:ℝ)^(2*q) ≤ traceMoment H W.val q t} ∩
      Icc u (u+T)) ≠ ⊤ := fun W _ =>
    measure_ne_top_of_subset inter_subset_right measure_Icc_lt_top.ne
  have hT0 : 0 ≤ T := by
    have : (0:ℝ) < 4*((2:ℝ)^n)^(2*q) := by positivity
    by_contra h
    push Not at h
    nlinarith
  calc volume.real (visitSet H s ε ∩ Icc u (u+T))
      ≤ volume.real (⋃ W ∈ Net, {t | (13/20:ℝ)^(2*q) ≤ traceMoment H W.val q t} ∩ Icc u (u+T)) :=
        measureReal_mono hsub (measure_ne_top_of_subset (iUnion₂_subset fun _ _ => inter_subset_right)
          measure_Icc_lt_top.ne)
    _ ≤ ∑ W ∈ Net, volume.real ({t | (13/20:ℝ)^(2*q) ≤ traceMoment H W.val q t} ∩ Icc u (u+T)) :=
        measureReal_biUnion_finset_le _ _
    _ ≤ ∑ _W ∈ Net, (((((S.card+q).choose q)^2 : ℕ) : ℝ)+2)*(q.factorial/((169/400)*(2:ℝ)^n)^q)*T :=
        Finset.sum_le_sum fun W _ => traceMoment_record_le H hmax hδ hsep W.2 u T hT
    _ = (Net.card:ℝ)*((((((S.card+q).choose q)^2 : ℕ) : ℝ)+2)*(q.factorial/((169/400)*(2:ℝ)^n)^q)*T) := by
        rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ _ := by
        rw [← mul_assoc]
        exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
          (atMostQuarterCircuitNet_card_real_le n s) (by positivity)) hT0

/-- **Without exceptional levels.** If every nonzero balanced charge of ℓ¹-norm at most 4q is
δ-separated, every record of length 4 D^{2q}/δ spends at most 3 N_s q!/((169/400) D)^q of its
time within ε ≤ 1/10 of circuits of at most s gates. -/
theorem circuit_record_sparse_free (H : selfAdjoint (Register n))
    (hmax : MaximallyProjectiveEnergy H.2.isHermitian.eigenvalues) {q : ℕ} {δ : ℝ} (hδ : 0 < δ)
    (hsep : ∀ m : (Fin n → Bool) → ℤ, m ≠ 0 → ∑ j, m j = 0 → ∑ j, (m j).natAbs ≤ 4*q →
      δ ≤ |∑ j, (m j:ℝ)*H.2.isHermitian.eigenvalues j|)
    (s : ℕ) {ε : ℝ} (hε : ε ≤ 1/10) (u T : ℝ) (hT : 4*((2:ℝ)^n)^(2*q) ≤ T*δ) :
    volume.real (visitSet H s ε ∩ Icc u (u+T)) ≤
      atMostQuarterCircuitEntropyBound n s*(3*(q.factorial/((169/400)*(2:ℝ)^n)^q))*T := by
  have h := circuit_record_sparse H hmax (S := ∅) hδ (fun m hm _ hb hl => hsep m hm hb hl) s hε u T hT
  simp only [Finset.card_empty, zero_add, Nat.choose_self, one_pow, Nat.cast_one] at h
  norm_num at h
  linarith

#print axioms circuit_record_sparse
#print axioms circuit_record_sparse_free

end
end GaloisForLFunctions.HTGeometry.CircuitRecords
