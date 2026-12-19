import GaloisForLFunctions.HTGeometry.Quantum.GaussianPath.ShallowTargets.SpreadRecords.SparseOnset

/-!
# Gap clusters and the onset of the spread plateau

A fit of spread R ≤ K - 11 at every date of a record [u, u + T] forces the oscillating
light-cone weight F(t) = ∑_m |∑_{j ≠ k} b_m(j,k) e^{-i(E_j - E_k)t}|² to stay above
τ = 4(1 - 8ε²) on the whole record. Its record average is a bilinear form in the amplitudes
with kernel (1/T)∫ e^{-i(γ - γ')t}, γ, γ' gaps E_j - E_k, of modulus at most
min(1, 2/(T|γ - γ'|)). By the Schur test the average is at most the largest row sum of this
kernel over the gaps times ∑_m ∑ |b_m|², and the latter is at most 4^{|L|} 2^{|A|-K} ≤ 1/32
for the two-site probe.

So if no gap has kernel row sum above 100 at scale 1/T, which is a bound on clusters of
gap pairs, every record of length T contains a date at which the spread exceeds R. This holds
for every Hamiltonian. No maximal projectivity and no separation of charges are needed, and
only the pair correlations of the gaps enter. For a spectrum whose D² gaps have bounded density
over a window of width W, the row sums stay bounded once T ≫ D² log(TW)/W.
-/

open Finset Filter Topology MeasureTheory Set
open scoped Matrix.Norms.L2Operator ComplexConjugate
namespace GaloisForLFunctions.HTGeometry.ShallowTargets.SpreadRecords
open SpreadTail UntouchedSites UntouchedSites.ErrorLaw SpreadPlateau SharpOccupation SpreadMaximum
noncomputable section

/-- The record kernel bound: 1 on exact coincidences, min(1, 2/(T|x|)) otherwise. -/
def gapKernel (T x : ℝ) : ℝ := if x = 0 then 1 else min 1 (2/(T*|x|))

theorem gapKernel_nonneg (T x : ℝ) (hT : 0 < T) : 0 ≤ gapKernel T x := by
  unfold gapKernel
  split_ifs with h
  · exact zero_le_one
  · exact le_min zero_le_one (div_nonneg zero_le_two (mul_nonneg hT.le (abs_nonneg _)))

theorem gapKernel_neg (T x : ℝ) : gapKernel T (-x) = gapKernel T x := by
  unfold gapKernel
  simp only [neg_eq_zero, abs_neg]

theorem norm_integral_gap_le {T : ℝ} (hT : 0 < T) (x u : ℝ) :
    ‖∫ t in u..u+T, Complex.exp (-Complex.I*(x:ℂ)*(t:ℂ))‖ ≤ T*gapKernel T x := by
  have hone : ‖∫ t in u..u+T, Complex.exp (-Complex.I*(x:ℂ)*(t:ℂ))‖ ≤ T := by
    have h := intervalIntegral.norm_integral_le_of_norm_le_const (a := u) (b := u+T) (C := 1)
      (f := fun t : ℝ => Complex.exp (-Complex.I*(x:ℂ)*(t:ℂ))) fun t _ => by
        rw [Complex.norm_exp]
        simp
    rw [show u+T-u = T by ring, abs_of_pos hT, one_mul] at h
    exact h
  unfold gapKernel
  split_ifs with hx
  · rw [mul_one]
    exact hone
  · have h2 : ‖∫ t in u..u+T, Complex.exp (-Complex.I*(x:ℂ)*(t:ℂ))‖ ≤ 2/|x| := by
      have h := TrigSum.norm_integral_exp_I_mul_le (-x) (neg_ne_zero.mpr hx) u T
      rw [abs_neg] at h
      refine le_of_eq_of_le ?_ h
      congr 1
      refine intervalIntegral.integral_congr fun t _ => ?_
      congr 1
      push_cast
      ring
    rw [mul_min_of_nonneg _ _ hT.le, mul_one]
    refine le_min hone (h2.trans_eq ?_)
    field_simp

/-- **Schur test** for a symmetric nonnegative kernel on a finite set. -/
theorem schur_bound {ι : Type*} (s : Finset ι) (b : ι → ℂ) (K : ι → ι → ℝ)
    (hK0 : ∀ i j, 0 ≤ K i j) (hKs : ∀ i j, K i j = K j i) {C : ℝ}
    (hrow : ∀ i ∈ s, ∑ j ∈ s, K i j ≤ C) :
    ∑ i ∈ s, ∑ j ∈ s, ‖b i‖*‖b j‖*K i j ≤ C*∑ i ∈ s, ‖b i‖^2 := by
  have h1 : ∑ i ∈ s, ∑ j ∈ s, ‖b i‖*‖b j‖*K i j ≤
      ∑ i ∈ s, ∑ j ∈ s, ((‖b i‖^2+‖b j‖^2)/2)*K i j :=
    sum_le_sum fun i _ => sum_le_sum fun j _ =>
      mul_le_mul_of_nonneg_right (by nlinarith [sq_nonneg (‖b i‖-‖b j‖)]) (hK0 i j)
  have h2 : ∑ i ∈ s, ∑ j ∈ s, ((‖b i‖^2+‖b j‖^2)/2)*K i j =
      ∑ i ∈ s, ‖b i‖^2*∑ j ∈ s, K i j := by
    have hsym : ∑ i ∈ s, ∑ j ∈ s, ‖b j‖^2*K i j = ∑ i ∈ s, ∑ j ∈ s, ‖b i‖^2*K i j := by
      rw [Finset.sum_comm]
      exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => by rw [hKs]
    have hsplit : ∑ i ∈ s, ∑ j ∈ s, ((‖b i‖^2+‖b j‖^2)/2)*K i j =
        (∑ i ∈ s, ∑ j ∈ s, ‖b i‖^2*K i j+∑ i ∈ s, ∑ j ∈ s, ‖b j‖^2*K i j)/2 := by
      rw [← Finset.sum_add_distrib, Finset.sum_div]
      refine sum_congr rfl fun i _ => ?_
      rw [← Finset.sum_add_distrib, Finset.sum_div]
      exact sum_congr rfl fun j _ => by ring
    rw [hsplit, hsym]
    rw [show ∀ x : ℝ, (x+x)/2 = x from fun x => by ring]
    exact sum_congr rfl fun i _ => by rw [Finset.mul_sum]
  refine h1.trans ?_
  rw [h2, Finset.mul_sum]
  exact sum_le_sum fun i hi => by
    rw [mul_comm C]
    exact mul_le_mul_of_nonneg_left (hrow i hi) (sq_nonneg _)

variable {n : ℕ}

/-- The amplitudes of the two-site light-cone weight have total square at most
4^{|L|} 2^{|A|-K}. -/
theorem sum_normSq_coneAmp_le (H : selfAdjoint (Register n)) (L A : Finset (Fin n)) :
    ∑ m, ∑ p, ‖coneAmp H L A m p‖^2 ≤ (4:ℝ)^L.card*(2^A.card/2^n) := by
  rw [Fintype.sum_prod_type]
  calc _ ≤ ∑ _Q : {s // s ∈ L} → Option (Fin 3), (2:ℝ)^A.card/2^n :=
        Finset.sum_le_sum fun Q _ => by
          have h := sum_normSq_imageAmp_le H.2.isHermitian
            (finitePauliMatrix_mem_unitary (extendWord L Q)) A
          rwa [Fintype.card_fin] at h
    _ = _ := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_option,
          Fintype.card_fin, Fintype.card_coe, nsmul_eq_mul]
        push_cast
        ring

/-- **Gap clusters force the onset.** For any Hamiltonian on K qubits, R + 11 ≤ K,
ε² ≤ 1/64 and T > 0: if every gap E_j - E_k (j ≠ k) has record-kernel row sum
∑_{j' ≠ k'} gapKernel T ((E_j - E_k) - (E_{j'} - E_{k'})) at most 100, then every record
[u, u + T] contains a date at which no unitary of spread R is within ε of the evolution. -/
theorem spread_onset_of_gap_clusters (H : selfAdjoint (Register n)) {R : ℕ} (hR : R+11 ≤ n)
    {ε : ℝ} (hε : ε^2 ≤ 1/64) {T : ℝ} (hT : 0 < T)
    (hclu : ∀ p : (Fin n → Bool) × (Fin n → Bool), p.1 ≠ p.2 →
      ∑ p' ∈ (Finset.univ.filter fun p' : (Fin n → Bool) × (Fin n → Bool) => p'.1 ≠ p'.2),
        gapKernel T ((H.2.isHermitian.eigenvalues p.1-H.2.isHermitian.eigenvalues p.2)-
          (H.2.isHermitian.eigenvalues p'.1-H.2.isHermitian.eigenvalues p'.2)) ≤ 100)
    (u : ℝ) : ∃ t ∈ Icc u (u+T), t ∉ spreadVisitSet H R ε := by
  set E := H.2.isHermitian.eigenvalues with hE
  set L := firstSites n 2 with hLdef
  set A := firstSites n (n-(n-(R+2))) with hAdef
  have hLc : L.card = 2 := card_firstSites (by omega)
  have hAc : A.card = R+2 := by rw [hAdef, card_firstSites (by omega)]; omega
  have hLA : thicken R L ⊆ A := thicken_firstSites_subset (m := 2) (d := n-(R+2)) (by omega)
  set τ : ℝ := ((4:ℝ)^L.card*(1-4*ε^2)-2*2^L.card)/2 with hτdef
  have hτ : τ = 4*(1-8*ε^2) := by rw [hτdef, hLc]; ring
  set F : ℝ → ℝ := fun t => ∑ m, ‖offSum E (coneAmp H L A m) t‖^2 with hF
  by_contra hall
  push Not at hall
  have hfitF : ∀ t ∈ Icc u (u+T), τ ≤ F t := by
    intro t ht
    have h1 := le_lightConeWeight H hLA (hall t ht)
    have h2 := lightConeWeight_le H L A t
    rw [hτdef, hF]
    linarith
  set off := Finset.univ.filter fun p : (Fin n → Bool) × (Fin n → Bool) => p.1 ≠ p.2 with hoff
  let γ : (Fin n → Bool) × (Fin n → Bool) → ℝ := fun p => E p.1-E p.2
  let b : WordPair L A → (Fin n → Bool) × (Fin n → Bool) → ℂ :=
    fun m p => if p.1 = p.2 then 0 else coneAmp H L A m p
  have hb0 (m) (p) (hp : p ∉ off) : b m p = 0 := by
    simp only [hoff, Finset.mem_filter, Finset.mem_univ, true_and, not_not] at hp
    simp [b, hp]
  have hcont (m : WordPair L A) : Continuous fun t => ‖offSum E (coneAmp H L A m) t‖^2 :=
    (continuous_finsetSum _ fun p _ => continuous_const.mul (continuous_gapExp E p)).norm.pow 2
  have hint_m (m : WordPair L A) : ∫ t in u..u+T, ‖offSum E (coneAmp H L A m) t‖^2 ≤
      T*(100*∑ p, ‖coneAmp H L A m p‖^2) := by
    have hexp (t : ℝ) : ((‖offSum E (coneAmp H L A m) t‖^2 : ℝ) : ℂ) =
        ∑ w : ((Fin n → Bool) × (Fin n → Bool)) × ((Fin n → Bool) × (Fin n → Bool)),
          b m w.1*conj (b m w.2)*Complex.exp (-Complex.I*((γ w.1-γ w.2 : ℝ):ℂ)*(t:ℂ)) :=
      normSq_expSum_eq (b m) γ t
    have hcI (w : ((Fin n → Bool) × (Fin n → Bool)) × ((Fin n → Bool) × (Fin n → Bool))) :
        Continuous fun t : ℝ => b m w.1*conj (b m w.2)*Complex.exp (-Complex.I*((γ w.1-γ w.2 : ℝ):ℂ)*(t:ℂ)) := by
      fun_prop
    have hC : ((∫ t in u..u+T, ‖offSum E (coneAmp H L A m) t‖^2 : ℝ) : ℂ) =
        ∑ w : ((Fin n → Bool) × (Fin n → Bool)) × ((Fin n → Bool) × (Fin n → Bool)),
          b m w.1*conj (b m w.2)*∫ t in u..u+T, Complex.exp (-Complex.I*((γ w.1-γ w.2 : ℝ):ℂ)*(t:ℂ)) := by
      rw [← intervalIntegral.integral_ofReal]
      rw [intervalIntegral.integral_congr fun t _ => hexp t]
      rw [intervalIntegral.integral_finsetSum fun w _ => (hcI w).intervalIntegrable _ _]
      exact sum_congr rfl fun w _ => intervalIntegral.integral_const_mul _ _
    have hnorm : |∫ t in u..u+T, ‖offSum E (coneAmp H L A m) t‖^2| ≤
        ∑ w : ((Fin n → Bool) × (Fin n → Bool)) × ((Fin n → Bool) × (Fin n → Bool)),
          ‖b m w.1‖*‖b m w.2‖*(T*gapKernel T (γ w.1-γ w.2)) := by
      rw [← Real.norm_eq_abs, ← Complex.norm_real, hC]
      refine (norm_sum_le _ _).trans (sum_le_sum fun w _ => ?_)
      rw [norm_mul, norm_mul, Complex.norm_conj]
      exact mul_le_mul_of_nonneg_left (norm_integral_gap_le hT _ u) (by positivity)
    have hsum : ∑ w : ((Fin n → Bool) × (Fin n → Bool)) × ((Fin n → Bool) × (Fin n → Bool)),
        ‖b m w.1‖*‖b m w.2‖*(T*gapKernel T (γ w.1-γ w.2)) =
        T*∑ p ∈ off, ∑ p' ∈ off, ‖b m p‖*‖b m p'‖*gapKernel T (γ p-γ p') := by
      rw [Fintype.sum_prod_type, Finset.mul_sum]
      rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun p => p ∈ off)]
      have hz : ∑ p ∈ Finset.univ.filter (fun p => p ∉ off), ∑ p', ‖b m p‖*‖b m p'‖*
          (T*gapKernel T (γ p-γ p')) = 0 :=
        Finset.sum_eq_zero fun p hp => Finset.sum_eq_zero fun p' _ => by
          rw [hb0 m p (Finset.mem_filter.mp hp).2, norm_zero, zero_mul, zero_mul]
      rw [hz, add_zero, Finset.filter_mem_eq_inter, Finset.univ_inter]
      refine sum_congr rfl fun p _ => ?_
      rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun p' => p' ∈ off)]
      have hz' : ∑ p' ∈ Finset.univ.filter (fun p' => p' ∉ off), ‖b m p‖*‖b m p'‖*
          (T*gapKernel T (γ p-γ p')) = 0 :=
        Finset.sum_eq_zero fun p' hp' => by
          rw [hb0 m p' (Finset.mem_filter.mp hp').2, norm_zero, mul_zero, zero_mul]
      rw [hz', add_zero, Finset.filter_mem_eq_inter, Finset.univ_inter, Finset.mul_sum]
      exact sum_congr rfl fun p' _ => by ring
    have hschur := schur_bound off (b m) (fun p p' => gapKernel T (γ p-γ p'))
      (fun p p' => gapKernel_nonneg T _ hT)
      (fun p p' => by rw [show γ p'-γ p = -(γ p-γ p') by ring, gapKernel_neg])
      (C := 100) fun p hp => hclu p (Finset.mem_filter.mp hp).2
    have hbb : ∑ p ∈ off, ‖b m p‖^2 ≤ ∑ p, ‖coneAmp H L A m p‖^2 := by
      refine (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
        fun _ _ _ => sq_nonneg _).trans (Finset.sum_le_sum fun p _ => ?_)
      simp only [b]
      split_ifs
      · rw [norm_zero, zero_pow two_ne_zero]
        exact sq_nonneg _
      · exact le_rfl
    calc ∫ t in u..u+T, ‖offSum E (coneAmp H L A m) t‖^2
        ≤ |∫ t in u..u+T, ‖offSum E (coneAmp H L A m) t‖^2| := le_abs_self _
      _ ≤ _ := hnorm
      _ = _ := hsum
      _ ≤ T*(100*∑ p ∈ off, ‖b m p‖^2) := mul_le_mul_of_nonneg_left hschur hT.le
      _ ≤ T*(100*∑ p, ‖coneAmp H L A m p‖^2) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hbb (by norm_num)) hT.le
  have hlow : τ*T ≤ ∫ t in u..u+T, F t := by
    have h := intervalIntegral.integral_mono_on (μ := volume) (by linarith : u ≤ u+T)
      intervalIntegrable_const ((continuous_finsetSum _ fun m _ => hcont m).intervalIntegrable _ _)
      (fun t ht => hfitF t ht)
    rw [intervalIntegral.integral_const, show u+T-u = T by ring, smul_eq_mul] at h
    linarith
  have hup : ∫ t in u..u+T, F t ≤ T*(100*((4:ℝ)^L.card*(2^A.card/2^n))) := by
    rw [hF, intervalIntegral.integral_finsetSum fun m _ => (hcont m).intervalIntegrable _ _]
    calc ∑ m, ∫ t in u..u+T, ‖offSum E (coneAmp H L A m) t‖^2 ≤
          ∑ m, T*(100*∑ p, ‖coneAmp H L A m p‖^2) := Finset.sum_le_sum fun m _ => hint_m m
      _ = T*(100*∑ m, ∑ p, ‖coneAmp H L A m p‖^2) := by rw [← Finset.mul_sum, ← Finset.mul_sum]
      _ ≤ _ := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
          (sum_normSq_coneAmp_le H L A) (by norm_num)) hT.le
  have hsmall : (4:ℝ)^L.card*(2^A.card/2^n) ≤ 1/32 := by
    rw [hLc, hAc]
    have h1 : (2:ℝ)^(R+2)*2^9 ≤ 2^n := by
      rw [← pow_add]
      exact pow_le_pow_right₀ (by norm_num) (by omega)
    have h2 : (0:ℝ) < 2^n := by positivity
    rw [mul_div_assoc', div_le_iff₀ h2]
    nlinarith
  have hτ35 : (7/2:ℝ) ≤ τ := by rw [hτ]; nlinarith
  nlinarith [hlow, hup, hsmall, hτ35, hT]

#print axioms spread_onset_of_gap_clusters

end
end GaloisForLFunctions.HTGeometry.ShallowTargets.SpreadRecords
