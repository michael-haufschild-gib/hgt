import GaloisForLFunctions.HTGeometry.Quantum.GaussianPath.ShallowTargets.SpreadRecords.FlatRecords

/-!
# Sparse separation and the onset of the spread plateau

The finite-record bound only needs the separation of the integer charges that occur as
differences of two harmonics of the moment majorant. At order q these have ℓ¹-norm at most 8q:
each harmonic counts 4q letters. So it suffices to separate, away from an exceptional set S of
levels, the nonzero balanced charges m with ∑_j |m_j| ≤ 8q, by some δ > 0. Records then pay
their frequencies once their length is 4 D^{4q}/δ, since a frequency depends only on the two
pair words.

Under this hypothesis every record of length 4 D^{4q}/δ, from every origin, spends at most
((|S| + q choose q)^4 + 2) 2^{-q} of its time within ε of unitaries of spread R, whenever
128(4·2^R + q) ≤ 2^K(1 - 8ε²). With S = ∅ and q = 2 this is at most 3/4. So if the 16-sparse
balanced charges of the spectrum are separated by δ, the spread exceeds every R ≤ K - 11 at
some date of every record of length 4D^8/δ. An exponential plateau onset follows from
separation at scale e^{-O(K)} of charges on at most 16 levels.
-/

open Finset Filter Topology MeasureTheory Set
open scoped Matrix.Norms.L2Operator
namespace GaloisForLFunctions.HTGeometry.ShallowTargets.SpreadRecords
open SpreadTail UntouchedSites UntouchedSites.ErrorLaw SpreadPlateau SharpOccupation SpreadMaximum
open private rising_arith from
  GaloisForLFunctions.HTGeometry.Quantum.GaussianPath.ShallowTargets.SpreadTail.RisingMoment
noncomputable section

section Harmonics
variable {I : Type*} [Fintype I] [DecidableEq I] {q : ℕ}

theorem sum_letterCount_nat (v : Fin q → I) : ∑ l, letterCount v l = q := by
  unfold letterCount
  rw [← Finset.card_eq_sum_card_fiberwise (s := Finset.univ) (t := Finset.univ) (f := v)
    (fun _ _ => Finset.mem_univ _), Finset.card_univ, Fintype.card_fin]

/-- A harmonic counts 4q letters: its ℓ¹-norm is at most 4q. -/
theorem sum_natAbs_harmonic_le (w : (Fin q → I × I) × (Fin q → I × I)) :
    ∑ j, (harmonic w j).natAbs ≤ 4*q := by
  have h1 := sum_letterCount_nat (fun i => (w.1 i).1)
  have h2 := sum_letterCount_nat (fun i => (w.1 i).2)
  have h3 := sum_letterCount_nat (fun i => (w.2 i).1)
  have h4 := sum_letterCount_nat (fun i => (w.2 i).2)
  calc ∑ j, (harmonic w j).natAbs ≤ ∑ j, (letterCount (fun i => (w.1 i).1) j +
        letterCount (fun i => (w.1 i).2) j + letterCount (fun i => (w.2 i).1) j +
        letterCount (fun i => (w.2 i).2) j) := Finset.sum_le_sum fun j _ => by
          unfold harmonic
          omega
    _ = 4*q := by
        rw [Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_add_distrib, h1, h2, h3, h4]
        ring

/-- **Slow frequencies under sparse separation.** If every nonzero balanced charge of
ℓ¹-norm at most 8q vanishing on S has |∑_j m_j E_j| ≥ δ, the frequencies below δ/2 number at
most the fourth power of the number of multisets of size q on S plus a blank. -/
theorem card_slow_le_sparse (E : I → ℝ) (S : Finset I) {δ : ℝ}
    (hsep : ∀ m : I → ℤ, m ≠ 0 → (∀ j ∈ S, m j = 0) → ∑ j, m j = 0 →
      ∑ j, (m j).natAbs ≤ 8*q → δ ≤ |∑ j, (m j:ℝ)*E j|)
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
    obtain ⟨b, _, hb⟩ := Finset.mem_image.mp hx1
    rw [Finset.image_image]
    exact Finset.mem_image.mpr ⟨π b, mem_filter.mpr ⟨Finset.mem_univ _, hb ▸ hx2⟩, hb⟩
  have hinj : Set.InjOn (fun p : (Sym (Option S) q × Sym (Option S) q × Sym (Option S) q ×
      Sym (Option S) q) × ℝ => p.1) (W.image kp : Set ((Sym (Option S) q × Sym (Option S) q ×
        Sym (Option S) q × Sym (Option S) q) × ℝ)) := by
    intro p hp p' hp' hpp
    obtain ⟨w, hw, rfl⟩ := Finset.mem_image.mp hp
    obtain ⟨w', hw', rfl⟩ := Finset.mem_image.mp hp'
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
    have hl1 : ∑ j, (m j).natAbs ≤ 8*q := by
      have h1 := sum_natAbs_harmonic_le w
      have h2 := sum_natAbs_harmonic_le w'
      calc ∑ j, (m j).natAbs ≤ ∑ j, ((harmonic w j).natAbs + (harmonic w' j).natAbs) :=
            Finset.sum_le_sum fun j _ => by simp only [m]; omega
        _ ≤ 8*q := by rw [Finset.sum_add_distrib]; omega
    have hs := hsep m hm hz hb hl1
    have heq : ∑ j, (m j:ℝ)*E j = pairFreq E w-pairFreq E w' := by
      rw [pairFreq_eq, pairFreq_eq, ← sum_sub_distrib]
      refine sum_congr rfl fun j _ => ?_
      simp only [m]
      push_cast
      ring
    rw [heq] at hs
    have := abs_sub (pairFreq E w) (pairFreq E w')
    linarith
  calc _ ≤ ((W.image kp).image Prod.snd).card := Finset.card_le_card hsub
    _ ≤ (W.image kp).card := card_image_le
    _ = ((W.image kp).image fun p => p.1).card := (card_image_of_injOn hinj).symm
    _ ≤ Fintype.card (Sym (Option S) q × Sym (Option S) q × Sym (Option S) q ×
          Sym (Option S) q) := card_le_univ _
    _ = _ := by simp only [Fintype.card_prod]; ring

end Harmonics

section Records
variable {Λ : Type*} [Fintype Λ] {G : ℝ → ℝ} {a : Λ → ℂ} {θ : Λ → ℝ}

/-- The finite-record bound with the frequencies, not the terms, paid. -/
theorem volume_le_of_expSum_image {U : Set ℝ} (hU : MeasurableSet U)
    (hG : ∀ t, (G t : ℂ) = expSum a θ t) (hG0 : ∀ t, 0 ≤ G t) {κ : ℝ} (hκ : 0 < κ)
    (hfit : ∀ t ∈ U, κ ≤ G t) {l a₀ : ℝ}
    (hl : Tendsto (fun T : ℝ => (∫ t in a₀..T, G t)/(T-a₀)) atTop (𝓝 l)) {δ T : ℝ}
    (hδ : 0 < δ) (hT : 0 < T) (hpay : 2*((Finset.univ.image θ).card:ℝ) ≤ T*δ) {N : ℕ}
    (hN : ((Finset.univ.image θ).filter fun x => |x| < δ).card ≤ N) (u : ℝ) :
    volume.real (U ∩ Icc u (u+T)) ≤ ((N:ℝ)+2)*(l/κ)*T := by
  classical
  set X := Finset.univ.image θ with hX
  let a' : X → ℂ := fun x => freqCoeff a θ x.val
  let θ' : X → ℝ := fun x => x.val
  have hG' : ∀ t, (G t : ℂ) = expSum a' θ' t := fun t => by
    rw [hG t, expSum_eq_sum_image]
    unfold expSum
    exact (Finset.sum_coe_sort X fun x => freqCoeff a θ x*Complex.exp (-Complex.I*(x:ℂ)*(t:ℂ))).symm
  have himg : Finset.univ.image θ' = X := by
    ext x
    simp only [Finset.mem_image, Finset.mem_univ, true_and, θ']
    exact ⟨fun ⟨y, hy⟩ => hy ▸ y.2, fun hx => ⟨⟨x, hx⟩, rfl⟩⟩
  have hcard : (Fintype.card X : ℝ) = X.card := by rw [Fintype.card_coe]
  refine volume_le_of_expSum hU hG' hG0 hκ hfit hl hδ hT (by rw [hcard]; exact hpay)
    (N := N) ?_ u
  rw [himg]
  exact hN

end Records

variable {n : ℕ}

/-- **The spread on finite records under sparse separation.** Let H have maximally projective
energies, and let every nonzero balanced charge of ℓ¹-norm at most 8q vanishing on S be
separated from zero by δ > 0. If R + 2 ≤ K and 128(4·2^R + q) ≤ 2^K(1 - 8ε²), every record
[u, u + T] with 4 D^{4q} ≤ Tδ spends at most ((|S| + q choose q)^4 + 2) 2^{-q} T of its time
within ε of unitaries of spread R. -/
theorem spread_record_sparse (H : selfAdjoint (Register n))
    (hmax : MaximallyProjectiveEnergy H.2.isHermitian.eigenvalues) {q : ℕ}
    {S : Finset (Fin n → Bool)} {δ : ℝ} (hδ : 0 < δ)
    (hsep : ∀ m : (Fin n → Bool) → ℤ, m ≠ 0 → (∀ j ∈ S, m j = 0) → ∑ j, m j = 0 →
      ∑ j, (m j).natAbs ≤ 8*q → δ ≤ |∑ j, (m j:ℝ)*H.2.isHermitian.eigenvalues j|)
    {R : ℕ} (hR : R+2 ≤ n) {ε : ℝ} (hqR : 128*(4*2^R+(q:ℝ)) ≤ 2^n*(1-8*ε^2))
    (u T : ℝ) (hT : 4*((2:ℝ)^n)^(4*q) ≤ T*δ) :
    volume.real (spreadVisitSet H R ε ∩ Icc u (u+T)) ≤
      (((((S.card+q).choose q)^4 : ℕ) : ℝ)+2)*(1/2:ℝ)^q*T := by
  set E := H.2.isHermitian.eigenvalues with hE
  set L := firstSites n 2 with hLdef
  set A := firstSites n (n-(n-(R+2))) with hAdef
  have hLc : L.card = 2 := card_firstSites (by omega)
  have hAc : A.card = R+2 := by rw [hAdef, card_firstSites (by omega)]; omega
  have hLA : thicken R L ⊆ A := thicken_firstSites_subset (m := 2) (d := n-(R+2)) (by omega)
  have hw : 0 < 1-8*ε^2 := by
    have : (0:ℝ) < 128*(4*2^R+q) := by positivity
    have h2 : (0:ℝ) < 2^n := by positivity
    nlinarith
  set τ : ℝ := ((4:ℝ)^L.card*(1-4*ε^2)-2*2^L.card)/2 with hτdef
  have hτ : τ = 4*(1-8*ε^2) := by rw [hτdef, hLc]; ring
  have hτ0 : 0 < τ := by rw [hτ]; linarith
  have hfit : ∀ t ∈ spreadVisitSet H R ε, τ^q ≤ momentMajorant E (coneAmp H L A) q t := by
    intro t ht
    have h1 := le_lightConeWeight H hLA ht
    have h2 := lightConeWeight_le H L A t
    have hF : τ ≤ ∑ m, ‖offSum E (coneAmp H L A m) t‖^2 := by
      rw [hτdef]
      linarith
    exact (pow_le_pow_left₀ hτ0.le hF q).trans (pow_sum_normSq_offSum_le _ _ q t)
  obtain ⟨l, hl, hle⟩ := exists_tendsto_window_majorant_rising hmax (coneAmp H L A)
    (by positivity : (0:ℝ) ≤ (4:ℝ)^L.card*2^A.card/((2:ℝ)^n)^2)
    (sum_coneAmp_mulVec_le H L A) (by positivity : (0:ℝ) ≤ (4:ℝ)^L.card/2^n)
    (fun y hy c' => sum_coneAmp_gamma_le H L A c' y hy) q 0
  have hcard : (Fintype.card (Fin n → Bool) : ℝ) = 2^n := by
    rw [Fintype.card_fun, Fintype.card_bool, Fintype.card_fin]
    push_cast
    rfl
  have hΛD : (4:ℝ)^L.card*2^A.card/((2:ℝ)^n)^2*Fintype.card (Fin n → Bool) =
      (4:ℝ)^L.card*(2^A.card/2^n) := by
    rw [hcard]
    field_simp
  have hlκ : l/τ^q ≤ (1/2:ℝ)^q := by
    have hr := rising_arith (n := n) hqR
    have hτ' : τ = ((4:ℝ)^2*(1-4*ε^2)-2*2^2)/2 := by rw [hτdef, hLc]
    have hle' : l ≤ 16^q*∏ i ∈ Finset.range q, ((4:ℝ)^2*(2^(R+2)/2^n)+i*((4:ℝ)^2/2^n)) := by
      have h := hle
      rw [hΛD, hLc, hAc] at h
      exact h
    rw [hτ']
    exact (div_le_div_of_nonneg_right hle' (pow_pos (hτ' ▸ hτ0) q).le).trans hr
  have hslow := card_slow_le_sparse E S hsep
    (fun α : MajIndex (Fin n → Bool) (WordPair L A) q => α.2.2)
  rw [card_sym_option] at hslow
  have hT0 : 0 < T := by
    have : (0:ℝ) < 4*((2:ℝ)^n)^(4*q) := by positivity
    by_contra h
    push Not at h
    nlinarith
  have himg : ((Finset.univ.image fun α : MajIndex (Fin n → Bool) (WordPair L A) q =>
      pairFreq E α.2.2).card : ℝ) ≤ ((2:ℝ)^n)^(4*q) := by
    have h1 : (Finset.univ.image fun α : MajIndex (Fin n → Bool) (WordPair L A) q =>
        pairFreq E α.2.2) ⊆ Finset.univ.image (pairFreq (q := q) E) := by
      intro x hx
      obtain ⟨α, _, hα⟩ := Finset.mem_image.mp hx
      exact Finset.mem_image.mpr ⟨α.2.2, Finset.mem_univ _, hα⟩
    have h2 := (Finset.card_le_card h1).trans
      (Finset.card_image_le (s := Finset.univ) (f := pairFreq (q := q) E))
    rw [Finset.card_univ] at h2
    have h3 : Fintype.card ((Fin q → (Fin n → Bool) × (Fin n → Bool)) ×
        (Fin q → (Fin n → Bool) × (Fin n → Bool))) = (2^n)^(4*q) := by
      simp only [Fintype.card_prod, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin]
      ring
    rw [h3] at h2
    exact_mod_cast h2
  have hpay : 2*((Finset.univ.image fun α : MajIndex (Fin n → Bool) (WordPair L A) q =>
      pairFreq E α.2.2).card : ℝ) ≤ T*(δ/2) := by linarith
  have hU : MeasurableSet {t | τ^q ≤ momentMajorant E (coneAmp H L A) q t} :=
    (isClosed_le continuous_const (continuous_momentMajorant _ _ q)).measurableSet
  have hvol := volume_le_of_expSum_image hU (momentMajorant_eq_expSum E (coneAmp H L A) q)
    (momentMajorant_nonneg _ _ q) (pow_pos hτ0 q) (fun t ht => ht) hl (half_pos hδ) hT0
    hpay hslow u
  calc volume.real (spreadVisitSet H R ε ∩ Icc u (u+T))
      ≤ volume.real ({t | τ^q ≤ momentMajorant E (coneAmp H L A) q t} ∩ Icc u (u+T)) :=
        measureReal_mono (inter_subset_inter_left _ hfit)
          (measure_ne_top_of_subset inter_subset_right measure_Icc_lt_top.ne)
    _ ≤ _ := hvol
    _ ≤ _ := by
        refine mul_le_mul_of_nonneg_right ?_ hT0.le
        exact mul_le_mul_of_nonneg_left hlκ (by positivity)

/-- **Sparse separation forces the plateau onset.** If every nonzero balanced charge of
ℓ¹-norm at most 16 is separated from zero by δ > 0, then for every R ≤ K - 11 and ε² ≤ 1/64,
every record of length 4 D^8/δ, from every origin, contains a date at which no unitary of
spread R is within ε of the evolution. -/
theorem spread_onset_of_sparse (H : selfAdjoint (Register n))
    (hmax : MaximallyProjectiveEnergy H.2.isHermitian.eigenvalues) {δ : ℝ} (hδ : 0 < δ)
    (hsep : ∀ m : (Fin n → Bool) → ℤ, m ≠ 0 → ∑ j, m j = 0 → ∑ j, (m j).natAbs ≤ 16 →
      δ ≤ |∑ j, (m j:ℝ)*H.2.isHermitian.eigenvalues j|)
    {R : ℕ} (hR : R+11 ≤ n) {ε : ℝ} (hε : ε^2 ≤ 1/64) (u T : ℝ)
    (hT : 4*((2:ℝ)^n)^8 ≤ T*δ) :
    ∃ t ∈ Icc u (u+T), t ∉ spreadVisitSet H R ε := by
  have hqR : 128*(4*2^R+((2:ℕ):ℝ)) ≤ 2^n*(1-8*ε^2) := by
    have h2R : (2:ℝ)^R*2^11 ≤ 2^n := by
      rw [← pow_add]
      exact pow_le_pow_right₀ (by norm_num) (by omega)
    have h11 : (2:ℝ)^11 = 2048 := by norm_num
    have h1 : (1:ℝ) ≤ 2^R := one_le_pow₀ (by norm_num)
    push_cast
    nlinarith
  have hv := spread_record_sparse H hmax (q := 2) (S := ∅) hδ
    (fun m hm _ hb hl => hsep m hm hb (by simpa using hl)) (by omega) hqR u T
    (by simpa using hT)
  have hT0 : 0 < T := by
    have : (0:ℝ) < 4*((2:ℝ)^n)^8 := by positivity
    by_contra h
    push Not at h
    nlinarith
  by_contra hall
  push Not at hall
  have hsub : Icc u (u+T) ⊆ spreadVisitSet H R ε ∩ Icc u (u+T) := fun t ht => ⟨hall t ht, ht⟩
  have hfull := measureReal_mono (μ := volume) hsub (measure_ne_top_of_subset inter_subset_right
    measure_Icc_lt_top.ne)
  rw [Real.volume_real_Icc_of_le (by linarith)] at hfull
  simp only [Finset.card_empty, zero_add, Nat.choose_self, one_pow, Nat.cast_one] at hv
  norm_num at hv
  linarith

#print axioms spread_record_sparse
#print axioms spread_onset_of_sparse

end
end GaloisForLFunctions.HTGeometry.ShallowTargets.SpreadRecords
