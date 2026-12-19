import GaloisForLFunctions.HTGeometry.Quantum.GaussianPath.ShallowTargets.SpreadRecords.FiniteMajorant
import GaloisForLFunctions.HTGeometry.Quantum.GaussianPath.ShallowTargets.SpreadTail.FlatMoment

/-!
# Harmonics of the moment majorant and the slow ones

The moment majorant 16^q 2^{-|I|} ∑_σ ∑_μ |∏_i cut_{σ, μ_i}|² is an exponential sum over
α = (σ, μ, s, s') with frequencies pairPhase s - pairPhase s' = ∑_j n_j E_j, where the
harmonic n = n(s, s') counts the letters of the pair words with signs:
n_j = #{s_i.1 = j} - #{s_i.2 = j} - #{s'_i.1 = j} + #{s'_i.2 = j}. Each n is balanced with
entries at most 2q in size.

Suppose every nonzero balanced integer vector of height at most H vanishing on a set S of
levels has |∑_j m_j E_j| ≥ δ. Then a slow frequency, |x| < δ/2, is determined by the
restriction of its harmonic to S. That restriction is read off the four multisets of the
letters of s and s' that lie in S. So the slow frequencies number at most the fourth
power of the number of multisets of size q on S plus one point.
-/

open Finset
open scoped ComplexConjugate
namespace GaloisForLFunctions.HTGeometry.ShallowTargets.SpreadRecords
open SpreadTail
noncomputable section

variable {I : Type*} [Fintype I] [DecidableEq I] {M : Type*} [Fintype M] {q : ℕ}

/-- Index of the terms of the moment majorant. -/
abbrev MajIndex (I M : Type*) (q : ℕ) :=
  (I → Bool) × (Fin q → M) × ((Fin q → I × I) × (Fin q → I × I))

/-- Coefficient of the term α = (σ, μ, s, s') of the moment majorant. -/
def majCoeff (c : M → I × I → ℂ) (q : ℕ) (α : MajIndex I M q) : ℂ :=
  ((((2:ℝ)^Fintype.card I)⁻¹*16^q : ℝ) : ℂ)*((∏ i, cutAmp α.1 (c (α.2.1 i)) (α.2.2.1 i))*
    conj (∏ i, cutAmp α.1 (c (α.2.1 i)) (α.2.2.2 i)))

/-- Frequency of a pair of pair words. -/
def pairFreq (E : I → ℝ) (w : (Fin q → I × I) × (Fin q → I × I)) : ℝ :=
  pairPhase E w.1-pairPhase E w.2

omit [DecidableEq I] in
/-- |z|² of an exponential sum is the double sum of its coefficient products. -/
theorem normSq_expSum_eq {ι : Type*} [Fintype ι] (v : ι → ℂ) (θ : ι → ℝ) (t : ℝ) :
    ((‖∑ k, v k*Complex.exp (-Complex.I*(θ k:ℂ)*(t:ℂ))‖^2 : ℝ) : ℂ) =
      ∑ w : ι × ι, v w.1*conj (v w.2)*Complex.exp (-Complex.I*((θ w.1-θ w.2:ℝ):ℂ)*(t:ℂ)) := by
  rw [← Complex.normSq_eq_norm_sq, ← Complex.mul_conj, map_sum, sum_mul_sum,
    Fintype.sum_prod_type]
  refine sum_congr rfl fun k _ => sum_congr rfl fun k' _ => ?_
  rw [map_mul, ← Complex.exp_conj]
  have hc : conj (-Complex.I*(θ k':ℂ)*(t:ℂ)) = Complex.I*(θ k':ℂ)*(t:ℂ) := by
    simp [Complex.conj_ofReal]
  rw [hc]
  calc v k*Complex.exp (-Complex.I*(θ k:ℂ)*(t:ℂ))*(conj (v k')*Complex.exp (Complex.I*(θ k':ℂ)*(t:ℂ)))
      = v k*conj (v k')*(Complex.exp (-Complex.I*(θ k:ℂ)*(t:ℂ))*
          Complex.exp (Complex.I*(θ k':ℂ)*(t:ℂ))) := by ring
    _ = _ := by
        rw [← Complex.exp_add]
        congr 2
        push_cast
        ring

/-- **The moment majorant is an exponential sum** over (σ, μ, s, s'). -/
theorem momentMajorant_eq_expSum (E : I → ℝ) (c : M → I × I → ℂ) (q : ℕ) (t : ℝ) :
    ((momentMajorant E c q t : ℝ) : ℂ) =
      expSum (majCoeff c q) (fun α => pairFreq E α.2.2) t := by
  have hP (σ : I → Bool) (μ : Fin q → M) :
      ((‖∏ i, cutSum E σ (c (μ i)) t‖ : ℝ) : ℂ)^2 =
        ∑ w : (Fin q → I × I) × (Fin q → I × I), (∏ i, cutAmp σ (c (μ i)) (w.1 i))*
          conj (∏ i, cutAmp σ (c (μ i)) (w.2 i))*
            Complex.exp (-Complex.I*(pairFreq E w:ℂ)*(t:ℂ)) := by
    have h := prod_gapSum E (fun i => cutAmp σ (c (μ i))) t
    simp only [← cutSum_eq_sum_cutAmp] at h
    rw [← Complex.ofReal_pow, h, normSq_expSum_eq]
    rfl
  unfold momentMajorant expSum
  push_cast
  rw [Fintype.sum_prod_type]
  refine sum_congr rfl fun σ _ => ?_
  rw [Fintype.sum_prod_type, mul_sum, mul_sum]
  refine sum_congr rfl fun μ _ => ?_
  rw [hP σ μ, mul_sum, mul_sum]
  refine sum_congr rfl fun w _ => ?_
  unfold majCoeff
  dsimp only
  push_cast
  ring

/-- Signed letter counts of a pair of pair words. -/
def harmonic (w : (Fin q → I × I) × (Fin q → I × I)) (j : I) : ℤ :=
  (letterCount (fun i => (w.1 i).1) j:ℤ)-letterCount (fun i => (w.1 i).2) j-
    letterCount (fun i => (w.2 i).1) j+letterCount (fun i => (w.2 i).2) j

private theorem sum_comp_eq (w : Fin q → I) (E : I → ℝ) :
    ∑ i, E (w i) = ∑ l, (letterCount w l : ℝ)*E l := sum_comp_eq_letterCount w E

/-- The frequency is the harmonic paired with the energies. -/
theorem pairFreq_eq (E : I → ℝ) (w : (Fin q → I × I) × (Fin q → I × I)) :
    pairFreq E w = ∑ j, (harmonic w j:ℝ)*E j := by
  have h1 := sum_comp_eq (fun i => (w.1 i).1) E
  have h2 := sum_comp_eq (fun i => (w.1 i).2) E
  have h3 := sum_comp_eq (fun i => (w.2 i).1) E
  have h4 := sum_comp_eq (fun i => (w.2 i).2) E
  unfold pairFreq pairPhase harmonic
  simp only [sum_sub_distrib]
  rw [h1, h2, h3, h4, ← sum_sub_distrib, ← sum_sub_distrib, ← sum_sub_distrib]
  refine sum_congr rfl fun j _ => ?_
  push_cast
  ring

/-- Harmonics are balanced. -/
theorem sum_harmonic (w : (Fin q → I × I) × (Fin q → I × I)) : ∑ j, harmonic w j = 0 := by
  have h : ((∑ j, harmonic w j : ℤ) : ℝ) = 0 := by
    unfold harmonic
    push_cast
    simp only [sum_add_distrib, sum_sub_distrib, sum_letterCount]
    ring
  exact_mod_cast h

omit [Fintype I] in
theorem letterCount_le (v : Fin q → I) (j : I) : letterCount v j ≤ q := by
  unfold letterCount
  exact (card_filter_le _ _).trans (by rw [card_univ, Fintype.card_fin])

omit [Fintype I] in
theorem natAbs_harmonic_le (w : (Fin q → I × I) × (Fin q → I × I)) (j : I) :
    (harmonic w j).natAbs ≤ 2*q := by
  have h1 := letterCount_le (fun i => (w.1 i).1) j
  have h2 := letterCount_le (fun i => (w.1 i).2) j
  have h3 := letterCount_le (fun i => (w.2 i).1) j
  have h4 := letterCount_le (fun i => (w.2 i).2) j
  unfold harmonic
  omega

section Keys
variable (S : Finset I)

/-- A letter seen through S: itself inside S, a blank outside. -/
def proj (x : I) : Option S := if h : x ∈ S then some ⟨x, h⟩ else none

/-- The multiset of the letters of a word seen through S. -/
def wordKey (v : Fin q → I) : Sym (Option S) q :=
  ⟨Multiset.map (proj S ∘ v) Finset.univ.val, by simp⟩

omit [Fintype I] in
theorem count_wordKey (v : Fin q → I) {j : I} (hj : j ∈ S) :
    Multiset.count (some ⟨j, hj⟩) (wordKey S v).val = letterCount v j := by
  unfold wordKey letterCount
  simp only
  rw [Multiset.count_map, ← Finset.filter_val, Finset.card_val]
  congr 1
  refine Finset.filter_congr fun i _ => ?_
  unfold proj
  simp only [Function.comp_apply]
  constructor
  · intro h
    by_cases hv : v i ∈ S
    · rw [dif_pos hv] at h
      exact (Subtype.ext_iff.mp (Option.some_injective _ h)).symm
    · rw [dif_neg hv] at h
      exact absurd h (Option.some_ne_none _)
  · intro h
    rw [dif_pos (h ▸ hj)]
    exact congrArg some (Subtype.ext h.symm)

/-- The four letter multisets of a pair of pair words, seen through S. -/
def harmKey (w : (Fin q → I × I) × (Fin q → I × I)) :
    Sym (Option S) q × Sym (Option S) q × Sym (Option S) q × Sym (Option S) q :=
  (wordKey S fun i => (w.1 i).1, wordKey S fun i => (w.1 i).2,
    wordKey S fun i => (w.2 i).1, wordKey S fun i => (w.2 i).2)

omit [Fintype I] in
/-- Equal keys give equal harmonics on S. -/
theorem harmonic_eq_of_harmKey_eq {w w' : (Fin q → I × I) × (Fin q → I × I)}
    (h : harmKey S w = harmKey S w') {j : I} (hj : j ∈ S) : harmonic w j = harmonic w' j := by
  simp only [harmKey, Prod.mk.injEq] at h
  obtain ⟨h1, h2, h3, h4⟩ := h
  unfold harmonic
  rw [← count_wordKey S _ hj, ← count_wordKey S _ hj, ← count_wordKey S _ hj,
    ← count_wordKey S _ hj, h1, h2, h3, h4, count_wordKey S _ hj, count_wordKey S _ hj,
    count_wordKey S _ hj, count_wordKey S _ hj]

end Keys

/-- **Slow frequencies are coded on the deleted levels.** If every nonzero balanced integer
vector of height at most H vanishing on S has |∑_j m_j E_j| ≥ δ, and 4q ≤ H, then the
frequencies of any family of pair words below δ/2 number at most the fourth power of the
number of multisets of size q on S plus one point. -/
theorem card_slow_le (E : I → ℝ) (S : Finset I) {H : ℕ} (hH : 4*q ≤ H) {δ : ℝ}
    (hsep : ∀ m : I → ℤ, m ≠ 0 → (∀ j ∈ S, m j = 0) → ∑ j, m j = 0 →
      (∀ j, (m j).natAbs ≤ H) → δ ≤ |∑ j, (m j:ℝ)*E j|)
    {β : Type*} [Fintype β] (π : β → (Fin q → I × I) × (Fin q → I × I)) :
    ((Finset.univ.image fun b => pairFreq E (π b)).filter fun x => |x| < δ/2).card ≤
      (Fintype.card (Sym (Option S) q))^4 := by
  classical
  set W := (Finset.univ : Finset ((Fin q → I × I) × (Fin q → I × I))).filter
    fun w => |pairFreq E w| < δ/2 with hW
  let kp := fun w : (Fin q → I × I) × (Fin q → I × I) => (harmKey S w, pairFreq E w)
  have hsub : ((Finset.univ.image fun b => pairFreq E (π b)).filter fun x => |x| < δ/2) ⊆
      (W.image kp).image Prod.snd := by
    intro x hx
    obtain ⟨hx1, hx2⟩ := mem_filter.mp hx
    obtain ⟨b, _, hb⟩ := mem_image.mp hx1
    rw [image_image]
    exact mem_image.mpr ⟨π b, mem_filter.mpr ⟨Finset.mem_univ _, hb ▸ hx2⟩, hb⟩
  have hinj : Set.InjOn (fun p : (Sym (Option S) q × Sym (Option S) q × Sym (Option S) q ×
      Sym (Option S) q) × ℝ => p.1) (W.image kp : Set ((Sym (Option S) q × Sym (Option S) q ×
        Sym (Option S) q × Sym (Option S) q) × ℝ)) := by
    intro p hp p' hp' hpp
    obtain ⟨w, hw, rfl⟩ := mem_image.mp hp
    obtain ⟨w', hw', rfl⟩ := mem_image.mp hp'
    have hk : harmKey S w = harmKey S w' := hpp
    have hw1 := (mem_filter.mp hw).2
    have hw2 := (mem_filter.mp hw').2
    refine Prod.ext hk ?_
    show pairFreq E w = pairFreq E w'
    by_contra hne
    set m : I → ℤ := fun j => harmonic w j-harmonic w' j
    have hm : m ≠ 0 := by
      intro h0
      apply hne
      rw [pairFreq_eq, pairFreq_eq]
      refine sum_congr rfl fun j _ => ?_
      have := congrFun h0 j
      simp only [m, Pi.zero_apply, sub_eq_zero] at this
      rw [this]
    have hz : ∀ j ∈ S, m j = 0 := fun j hj => by
      simp only [m, harmonic_eq_of_harmKey_eq S hk hj, sub_self]
    have hb : ∑ j, m j = 0 := by
      simp only [m, sum_sub_distrib, sum_harmonic, sub_self]
    have hh : ∀ j, (m j).natAbs ≤ H := fun j => by
      have h1 := natAbs_harmonic_le w j
      have h2 := natAbs_harmonic_le w' j
      simp only [m]
      omega
    have hs := hsep m hm hz hb hh
    have heq : ∑ j, (m j:ℝ)*E j = pairFreq E w-pairFreq E w' := by
      rw [pairFreq_eq, pairFreq_eq, ← sum_sub_distrib]
      refine sum_congr rfl fun j _ => ?_
      simp only [m]
      push_cast
      ring
    rw [heq] at hs
    have := abs_sub (pairFreq E w) (pairFreq E w')
    linarith
  calc _ ≤ ((W.image kp).image Prod.snd).card := card_le_card hsub
    _ ≤ (W.image kp).card := card_image_le
    _ = ((W.image kp).image fun p => p.1).card := (card_image_of_injOn hinj).symm
    _ ≤ Fintype.card (Sym (Option S) q × Sym (Option S) q × Sym (Option S) q ×
          Sym (Option S) q) := card_le_univ _
    _ = _ := by simp only [Fintype.card_prod]; ring

omit [Fintype I] in
/-- Multisets of size q on S plus a blank. -/
theorem card_sym_option (S : Finset I) (q : ℕ) :
    Fintype.card (Sym (Option S) q) = (S.card+q).choose q := by
  rw [Sym.card_sym_eq_multichoose, Fintype.card_option, Fintype.card_coe, Nat.multichoose_eq]
  congr 1
  omega

end
end GaloisForLFunctions.HTGeometry.ShallowTargets.SpreadRecords
