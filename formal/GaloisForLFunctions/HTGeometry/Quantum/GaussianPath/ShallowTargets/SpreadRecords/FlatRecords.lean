import GaloisForLFunctions.HTGeometry.Quantum.GaussianPath.ShallowTargets.SpreadRecords.SlowHarmonics
import GaloisForLFunctions.HTGeometry.Quantum.GaussianPath.ShallowTargets.SpreadTail.RisingMoment
import GaloisForLFunctions.HTGeometry.Quantum.GaussianPath.SpectralJets.PrunedSpectrum.Gaussian
import GaloisForLFunctions.HTGeometry.Quantum.GaussianPath.SpectralJets.PrunedSpectrum.Length

/-!
# The flat spread plateau on every finite record

The moment majorant of the two-site light-cone chaos, at the order q = 2^{K-8}, is a
nonnegative exponential sum with long-time mean at most 2^{-q} times its value at any fit of
spread R ≤ K - 11. Its coefficients are bounded by that mean, so on a record [u, u + T] that
pays all its frequencies, only the slow frequencies count, each at most once.

On the Gaussian chain the pruned spectrum separates every nonzero balanced integer
combination of height at most D^K that vanishes on a set S of at most D/(4K) levels by
2^{-1088 K³ D}. A slow frequency is then fixed by four multisets of q letters on S plus a
blank, (|S| + q choose q)^4 ≤ (4K)^{4D/(4K)} = 2^{o(D)} of them. This is far below
2^{q/2} = 2^{D/512}: the deleted levels cost nothing at this order.

So almost surely, on all large prefixes, every record of length at least 2^{1100 K³ 2^K},
from every origin, spends at most a fraction 2^{-2^{K-9}} of its time within ε ≤ 1/8 of
unitaries of spread R ≤ K - 11. Returns to such spreads in the record are fewer than
2^{-2^{K-9}}(T + δ)/δ when ‖H‖δ ≤ ε ≤ 1/12. Neither bound depends on the origin of the
record: it may be the identity, the first crossing, or any return date.
-/

open Finset Filter Topology MeasureTheory Set
open scoped Matrix.Norms.L2Operator
namespace GaloisForLFunctions.HTGeometry.ShallowTargets.SpreadRecords
open SpreadTail UntouchedSites UntouchedSites.ErrorLaw SpreadPlateau SharpOccupation SpreadMaximum
open private rising_arith uniform_arith from
  GaloisForLFunctions.HTGeometry.Quantum.GaussianPath.ShallowTargets.SpreadTail.RisingMoment
noncomputable section

private theorem lin_le_two_pow : ∀ j, 17 ≤ j → 4096*(j+1) ≤ 2^j := by
  intro j hj
  induction j, hj using Nat.le_induction with
  | base => norm_num
  | succ j _ ih => rw [pow_succ]; omega

/-- (s + q choose s) ≤ (4n)^s once 3(s + q) ≤ 4ns, from s^s ≤ e^s s! and e < 3. -/
private theorem choose_le_pow {s q n : ℕ} (hsq : 3*(s+q) ≤ 4*n*s) :
    (((s+q).choose s : ℕ) : ℝ) ≤ ((4*n:ℕ):ℝ)^s := by
  have h1 := Nat.choose_le_pow_div (α := ℝ) s (s+q)
  have hf : (0:ℝ) < s.factorial := by exact_mod_cast s.factorial_pos
  have h2 := Real.pow_div_factorial_le_exp (s:ℝ) (Nat.cast_nonneg _) s
  have h3 : Real.exp (s:ℝ) ≤ 3^s := by
    rw [← mul_one (s:ℝ), Real.exp_nat_mul]
    exact pow_le_pow_left₀ (Real.exp_pos 1).le (by linarith [Real.exp_one_lt_d9]) s
  have hss : (s:ℝ)^s ≤ 3^s*s.factorial := by
    have := h2.trans h3
    rwa [div_le_iff₀ hf] at this
  refine h1.trans ((div_le_iff₀ hf).mpr ?_)
  have hsq' : (3:ℝ)*((s+q:ℕ):ℝ) ≤ ((4*n:ℕ):ℝ)*s := by
    rw [← Nat.cast_ofNat, ← Nat.cast_mul, ← Nat.cast_mul]
    exact_mod_cast (by rw [Nat.mul_assoc] at hsq ⊢; exact hsq)
  have h3s : (0:ℝ) < 3^s := by positivity
  refine le_of_mul_le_mul_left ?_ h3s
  calc (3:ℝ)^s*((s+q:ℕ):ℝ)^s = ((3:ℝ)*((s+q:ℕ):ℝ))^s := (mul_pow _ _ _).symm
    _ ≤ (((4*n:ℕ):ℝ)*s)^s := pow_le_pow_left₀ (by positivity) hsq' s
    _ = ((4*n:ℕ):ℝ)^s*(s:ℝ)^s := mul_pow _ _ _
    _ ≤ ((4*n:ℕ):ℝ)^s*(3^s*s.factorial) := mul_le_mul_of_nonneg_left hss (by positivity)
    _ = _ := by ring

/-- The slow count is at most 2^{2^{K-9}} - 2 for large K. -/
private theorem slow_count_le {n S : ℕ} (hn : 2^15 ≤ n) (hS : S ≤ 2^n/(4*n)) :
    (((S+2^(n-8)).choose (2^(n-8)))^4 : ℕ)+2 ≤ 2^(2^(n-9)) := by
  set s := 2^n/(4*n) with hs
  set q := 2^(n-8) with hq
  set P := n*s with hP
  have hdm := Nat.div_add_mod (2^n) (4*n)
  have hmod := Nat.mod_lt (2^n) (show 0 < 4*n by omega)
  rw [← hs] at hdm
  have h4P : 4*n*s = 4*P := by rw [hP]; ring
  have hB := lin_le_two_pow (n-6) (by omega)
  have hA : 2^n = 64*2^(n-6) := by
    rw [show (64:ℕ) = 2^6 by norm_num, ← pow_add]
    congr 1
    omega
  have hBq : 2^(n-6) = 4*q := by
    rw [hq, show (4:ℕ) = 2^2 by norm_num, ← pow_add]
    congr 1
    omega
  have hsP : s ≤ P := by rw [hP]; exact Nat.le_mul_of_pos_left s (by omega)
  have hsq : 3*(s+q) ≤ 4*n*s := by rw [h4P]; omega
  have hC : (s+q).choose q ≤ (4*n)^s := by
    rw [← Nat.choose_symm_add]
    exact_mod_cast choose_le_pow hsq
  have hC' : (S+q).choose q ≤ (4*n)^s := (Nat.choose_le_choose q (by omega)).trans hC
  set j := n/1024 with hj
  have hj17 : 17 ≤ j := by omega
  have h4n : 4*n ≤ 2^j := by
    have := lin_le_two_pow j hj17
    have := Nat.lt_div_mul_add (a := n) (show 0 < 1024 by norm_num)
    omega
  have hjs : 4*j*s ≤ 2^(n-10) := by
    have h1 : 1024*j ≤ n := by rw [hj]; exact Nat.mul_div_le n 1024
    have h2 : 1024*(4*j*s) ≤ 4*n*s := by
      calc 1024*(4*j*s) = 4*(1024*j)*s := by ring
        _ ≤ 4*n*s := Nat.mul_le_mul_right s (Nat.mul_le_mul_left 4 h1)
    have h3 : 2^n = 1024*2^(n-10) := by
      rw [show (1024:ℕ) = 2^10 by norm_num, ← pow_add]
      congr 1
      omega
    omega
  have hN : ((S+q).choose q)^4 ≤ 2^(2^(n-10)) :=
    calc ((S+q).choose q)^4 ≤ ((4*n)^s)^4 := Nat.pow_le_pow_left hC' 4
      _ ≤ ((2^j)^s)^4 := Nat.pow_le_pow_left (Nat.pow_le_pow_left h4n s) 4
      _ = 2^(4*j*s) := by rw [← pow_mul, ← pow_mul]; ring_nf
      _ ≤ 2^(2^(n-10)) := Nat.pow_le_pow_right (by norm_num) hjs
  have hsq9 : 2^(2^(n-9)) = (2^(2^(n-10)))^2 := by
    rw [← pow_mul]
    congr 1
    rw [show n-9 = (n-10)+1 by omega, pow_succ]
  have hx : 2 ≤ 2^(2^(n-10)) := by
    calc 2 = 2^1 := by norm_num
      _ ≤ 2^(2^(n-10)) := Nat.pow_le_pow_right (by norm_num) Nat.one_le_two_pow
  rw [hsq9]
  nlinarith

/-- The index set of the majorant has at most 2^{7KD} terms. -/
private theorem card_index_le {n R : ℕ} (L A : Finset (Fin n)) (hL : L.card = 2)
    (hA : A.card = R+2) (hR : R+4 ≤ n) {q : ℕ} (hq : q ≤ 2^n) :
    Fintype.card (MajIndex (Fin n → Bool) (WordPair L A) q) ≤ 2^(7*n*2^n) := by
  simp only [MajIndex, WordPair, Fintype.card_prod, Fintype.card_fun, Fintype.card_fin,
    Fintype.card_bool, Fintype.card_option, Fintype.card_coe, hL, hA]
  have e1 : (3+1:ℕ)^2*(3+1)^(R+2) ≤ 2^(2*n) := by
    rw [← pow_add, show (3+1:ℕ) = 2^2 by norm_num, ← pow_mul]
    exact Nat.pow_le_pow_right (by norm_num) (by omega)
  have e2 : (2:ℕ)^n*2^n = 2^(2*n) := by rw [← pow_add]; ring_nf
  rw [e2]
  calc 2^(2^n)*(((3+1)^2*(3+1)^(R+2))^q*((2^(2*n))^q*(2^(2*n))^q))
      ≤ 2^(2^n)*((2^(2*n))^q*((2^(2*n))^q*(2^(2*n))^q)) :=
        Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ (Nat.pow_le_pow_left e1 q))
    _ = 2^(2^n+6*n*q) := by rw [← pow_mul, ← pow_add, ← pow_add]; ring_nf
    _ ≤ 2^(7*n*2^n) := by
        refine Nat.pow_le_pow_right (by norm_num) ?_
        have h1 : 6*n*q ≤ 6*n*2^n := Nat.mul_le_mul_left _ hq
        have h2 : 2^n ≤ n*2^n := Nat.le_mul_of_pos_left _ (by omega)
        nlinarith

/-- Records of length 2^{1100 K³ 2^K} pay 2^{7K 2^K} frequencies at half the margin. -/
private theorem pay_record {n : ℕ} (hn : 1 ≤ n) {T : ℝ}
    (hT : SpectralJets.PrunedSpectrum.window n ≤ T) {c : ℕ} (hc : c ≤ 2^(7*n*2^n)) :
    2*(c:ℝ) ≤ T*(SpectralJets.PrunedSpectrum.margin n (2^n)/2) := by
  have hm : SpectralJets.PrunedSpectrum.margin n (2^n) = ((2:ℝ)^(1088*n^3*2^n))⁻¹ := by
    unfold SpectralJets.PrunedSpectrum.margin
    rw [Nat.cast_pow, Nat.cast_ofNat, ← pow_mul]
    congr 2
    ring
  have hw : SpectralJets.PrunedSpectrum.window n = (2:ℝ)^(12*n^3*2^n)*2^(1088*n^3*2^n) := by
    unfold SpectralJets.PrunedSpectrum.window
    rw [← pow_add]
    congr 1
    ring
  have hc' : (c:ℝ) ≤ 2^(7*n*2^n) := by exact_mod_cast hc
  have he : 7*n*2^n+2 ≤ 12*n^3*2^n := by
    have h1 : n*2^n ≤ n^3*2^n := Nat.mul_le_mul_right _ (Nat.le_self_pow (by norm_num) n)
    have h2 : 1*1 ≤ n^3*2^n := Nat.mul_le_mul (Nat.one_le_pow _ _ hn) Nat.one_le_two_pow
    have e1 : 7*n*2^n = 7*(n*2^n) := by ring
    have e2 : 12*n^3*2^n = 12*(n^3*2^n) := by ring
    rw [e1, e2]
    omega
  have hp : (2:ℝ)^(7*n*2^n+2) ≤ 2^(12*n^3*2^n) := pow_le_pow_right₀ (by norm_num) he
  have hpos : (0:ℝ) < 2^(1088*n^3*2^n) := by positivity
  rw [hm]
  calc 2*(c:ℝ) ≤ 2*2^(7*n*2^n) := by linarith
    _ ≤ 2^(12*n^3*2^n)/2 := by rw [pow_add] at hp; linarith
    _ = SpectralJets.PrunedSpectrum.window n*((2:ℝ)^(1088*n^3*2^n))⁻¹/2 := by
        rw [hw, mul_inv_cancel_right₀ hpos.ne']
    _ ≤ T*(((2:ℝ)^(1088*n^3*2^n))⁻¹/2) := by
        rw [mul_div_assoc]
        exact mul_le_mul_of_nonneg_right hT (by positivity)

variable {n : ℕ}

/-- **The flat spread plateau on every record.** Let H have maximally projective energies
and a pruned separated spectrum, K ≥ 2^15, R + 11 ≤ K and ε² ≤ 1/64. Then every record
[u, u + T] of length T ≥ 2^{1100 K³ 2^K} spends at most a fraction 2^{-2^{K-9}} of its time
within ε of unitaries of spread R. -/
theorem spread_record_flat (H : selfAdjoint (Register n))
    (hmax : MaximallyProjectiveEnergy H.2.isHermitian.eigenvalues)
    (hsep : SpectralJets.PrunedSpectrum.Separated n (2^n) H.2.isHermitian.eigenvalues)
    (hn : 2^15 ≤ n) {R : ℕ} (hR : R+11 ≤ n) {ε : ℝ} (hε : ε^2 ≤ 1/64)
    (u T : ℝ) (hT : SpectralJets.PrunedSpectrum.window n ≤ T) :
    volume.real (spreadVisitSet H R ε ∩ Icc u (u+T)) ≤ (1/2:ℝ)^(2^(n-9))*T := by
  obtain ⟨d, hd⟩ : ∃ d, n = d+11 := ⟨n-11, by omega⟩
  set E := H.2.isHermitian.eigenvalues with hE
  set L := firstSites n 2 with hLdef
  set A := firstSites n (n-(n-(R+2))) with hAdef
  set q := 2^(n-8) with hq
  have hLc : L.card = 2 := card_firstSites (by omega)
  have hAc : A.card = R+2 := by rw [hAdef, card_firstSites (by omega)]; omega
  have hLA : thicken R L ⊆ A := thicken_firstSites_subset (m := 2) (d := n-(R+2)) (by omega)
  set τ : ℝ := ((4:ℝ)^L.card*(1-4*ε^2)-2*2^L.card)/2 with hτdef
  have hτ : τ = 4*(1-8*ε^2) := by rw [hτdef, hLc]; ring
  have hτ0 : 0 < τ := by rw [hτ]; nlinarith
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
    have hq' : n-8 = d+3 := by omega
    have hu := uniform_arith (R := R) (d := d) (by omega) hε
    have hu' : 128*(4*2^R+(q:ℝ)) ≤ 2^n*(1-8*ε^2) := by
      rw [hq, hq', hd]
      exact_mod_cast hu
    have hr := rising_arith (n := n) hu'
    have hτ' : τ = ((4:ℝ)^2*(1-4*ε^2)-2*2^2)/2 := by rw [hτdef, hLc]
    have hle' : l ≤ 16^q*∏ i ∈ Finset.range q, ((4:ℝ)^2*(2^(R+2)/2^n)+i*((4:ℝ)^2/2^n)) := by
      have h := hle
      rw [hΛD, hLc, hAc] at h
      exact h
    rw [hτ']
    exact (div_le_div_of_nonneg_right hle' (pow_pos (hτ' ▸ hτ0) q).le).trans hr
  obtain ⟨S, hS, hsepS⟩ := hsep
  have h4q : 4*q ≤ (2^n)^n := by
    have h1 : 4*q = 2^(n-6) := by
      rw [hq, show (4:ℕ) = 2^2 by norm_num, ← pow_add]
      congr 1
      omega
    rw [h1]
    calc 2^(n-6) ≤ 2^n := Nat.pow_le_pow_right (by norm_num) (by omega)
      _ ≤ (2^n)^n := Nat.le_self_pow (by omega) _
  have hslow := card_slow_le E S h4q hsepS
    (fun α : MajIndex (Fin n → Bool) (WordPair L A) q => α.2.2)
  rw [card_sym_option] at hslow
  have hm0 := SpectralJets.PrunedSpectrum.margin_pos n (show 1 ≤ 2^n from Nat.one_le_two_pow)
  have hT0 : 0 < T := (SpectralJets.PrunedSpectrum.window_pos n).trans_le hT
  have hqn : q ≤ 2^n := Nat.pow_le_pow_right (by norm_num) (by omega)
  have hpay := pay_record (by omega) hT (card_index_le L A hLc hAc (by omega) hqn)
  have hU : MeasurableSet {t | τ^q ≤ momentMajorant E (coneAmp H L A) q t} :=
    (isClosed_le continuous_const (continuous_momentMajorant _ _ q)).measurableSet
  have hvol := volume_le_of_expSum hU (momentMajorant_eq_expSum E (coneAmp H L A) q)
    (momentMajorant_nonneg _ _ q) (pow_pos hτ0 q) (fun t ht => ht) hl (half_pos hm0) hT0
    hpay hslow u
  have hsub : spreadVisitSet H R ε ∩ Icc u (u+T) ⊆
      {t | τ^q ≤ momentMajorant E (coneAmp H L A) q t} ∩ Icc u (u+T) :=
    inter_subset_inter_left _ hfit
  have hcount := slow_count_le hn (S := S.card) hS
  have hc' : ((((S.card+q).choose q)^4 : ℕ) : ℝ)+2 ≤ 2^(2^(n-9)) := by
    rw [← hq] at hcount
    exact_mod_cast hcount
  have hhalf : (1/2:ℝ)^q = ((1/2:ℝ)^(2^(n-9)))^2 := by
    rw [← pow_mul, hq]
    congr 1
    rw [show n-8 = (n-9)+1 by omega, pow_succ]
  have hp9 : (2:ℝ)^(2^(n-9))*(1/2:ℝ)^(2^(n-9)) = 1 := by
    rw [← mul_pow]
    norm_num
  calc volume.real (spreadVisitSet H R ε ∩ Icc u (u+T))
      ≤ volume.real ({t | τ^q ≤ momentMajorant E (coneAmp H L A) q t} ∩ Icc u (u+T)) :=
        measureReal_mono hsub (measure_ne_top_of_subset inter_subset_right
          measure_Icc_lt_top.ne)
    _ ≤ (((((S.card+q).choose q)^4 : ℕ) : ℝ)+2)*(l/τ^q)*T := hvol
    _ ≤ (2^(2^(n-9)))*(1/2:ℝ)^q*T := by
        refine mul_le_mul_of_nonneg_right ?_ hT0.le
        exact (mul_le_mul_of_nonneg_left hlκ (by positivity)).trans
          (mul_le_mul_of_nonneg_right hc' (by positivity))
    _ = (1/2:ℝ)^(2^(n-9))*T := by
        rw [hhalf, sq, ← mul_assoc, hp9, one_mul]

/-- **Returns on every record.** Under the same hypotheses, with ε² ≤ 1/144, δ > 0 and
‖H‖δ ≤ ε, every δ-separated family of ε-fit dates of spread R in a record [u, u + T] of length
T ≥ 2^{1100 K³ 2^K} has at most 2^{-2^{K-9}}(T + δ)/δ members. -/
theorem spread_record_returns (H : selfAdjoint (Register n))
    (hmax : MaximallyProjectiveEnergy H.2.isHermitian.eigenvalues)
    (hsep : SpectralJets.PrunedSpectrum.Separated n (2^n) H.2.isHermitian.eigenvalues)
    (hn : 2^15 ≤ n) {R : ℕ} (hR : R+11 ≤ n) {ε δ : ℝ} (hε : ε^2 ≤ 1/144) (hδ : 0 < δ)
    (hHδ : ‖H.val‖*δ ≤ ε) (u T : ℝ) (hT : SpectralJets.PrunedSpectrum.window n ≤ T)
    {F : Finset ℝ} (hF : ∀ t ∈ F, t ∈ spreadVisitSet H R ε ∩ Icc u (u+T))
    (hFsep : ∀ t ∈ F, ∀ s ∈ F, t ≠ s → δ ≤ |t-s|) :
    (F.card:ℝ)*δ ≤ (1/2:ℝ)^(2^(n-9))*(T+δ) := by
  have h1 := SpreadTail.card_mul_le_of_separated H hδ hF hFsep
  have hε' : (3*ε/2)^2 ≤ 1/64 := by nlinarith
  have hmono : spreadVisitSet H R (ε+‖H.val‖*(δ/2)) ⊆ spreadVisitSet H R (3*ε/2) :=
    SpreadTail.spreadVisitSet_mono H R (by nlinarith [norm_nonneg H.val])
  have hT' : SpectralJets.PrunedSpectrum.window n ≤ T+δ := by linarith
  have h2 := spread_record_flat H hmax hsep hn hR hε' (u-δ/2) (T+δ) hT'
  have hI : Icc (u-δ/2) (u+T+δ/2) = Icc (u-δ/2) (u-δ/2+(T+δ)) := by
    congr 1
    ring
  rw [hI] at h1
  exact h1.trans ((measureReal_mono (inter_subset_inter_left _ hmono)
    (measure_ne_top_of_subset inter_subset_right measure_Icc_lt_top.ne)).trans h2)

/-- **The flat spread plateau on every record of the Gaussian chain.** Almost surely, for all
large K: for every R ≤ K - 11 and ε ≤ 1/8, every record [u, u + T] with
T ≥ 2^{1100 K³ 2^K}, from any origin, spends at most a fraction 2^{-2^{K-9}} of its time
within ε of unitaries of spread R; and for ε ≤ 1/12, ‖H‖δ ≤ ε, every δ-separated family of
such fit dates in the record has fewer than 2^{-2^{K-9}}(T + δ)/δ members. -/
theorem gaussian_spread_records_flat :
    ∀ᵐ ω ∂pathPauliDisorderLaw, ∀ᶠ k : ℕ in atTop,
      let N := k+3
      let H : selfAdjoint (Register N) :=
        ⟨pathHamiltonian (pathPauliDisorderShell ω (k+1)), isSelfAdjoint_pathHamiltonian _⟩
      (∀ R : ℕ, R+11 ≤ N → ∀ ε : ℝ, ε^2 ≤ 1/64 → ∀ u T : ℝ,
        SpectralJets.PrunedSpectrum.window N ≤ T →
          volume.real (spreadVisitSet H R ε ∩ Icc u (u+T)) ≤ (1/2:ℝ)^(2^(N-9))*T) ∧
      ∀ R : ℕ, R+11 ≤ N → ∀ ε δ : ℝ, ε^2 ≤ 1/144 → 0 < δ → ‖H.val‖*δ ≤ ε → ∀ u T : ℝ,
        SpectralJets.PrunedSpectrum.window N ≤ T → ∀ F : Finset ℝ,
          (∀ t ∈ F, t ∈ spreadVisitSet H R ε ∩ Icc u (u+T)) →
          (∀ t ∈ F, ∀ s ∈ F, t ≠ s → δ ≤ |t-s|) →
            (F.card:ℝ)*δ ≤ (1/2:ℝ)^(2^(N-9))*(T+δ) := by
  filter_upwards [SpectralJets.PrunedSpectrum.gaussian_separation,
    gaussian_path_all_prefixes_maximally_projective] with ω hw hs
  filter_upwards [hw, eventually_ge_atTop (2^15)] with k hk hk15
  intro N H
  exact ⟨fun R hR ε hε u T hT => spread_record_flat H (hs k) hk (by omega) hR hε u T hT,
    fun R hR ε δ hε hδ hHδ u T hT F hF hFs =>
      spread_record_returns H (hs k) hk (by omega) hR hε hδ hHδ u T hT hF hFs⟩

#print axioms gaussian_spread_records_flat

end
end GaloisForLFunctions.HTGeometry.ShallowTargets.SpreadRecords
