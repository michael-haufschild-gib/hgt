import GaloisForLFunctions.goldbach.OddCharacters.TargetCircleGaussCharacterBridgeAndDyadicWavelet
import GaloisForLFunctions.goldbach.MajorArcs.PowerSavingMajorArcEngine
import GaloisForLFunctions.RHTower.Sieve.TotientMoebiusNormalisation

/-!
# Complete Imprimitive Gauss-Sum Phase-Coefficient Factorization, Universal Möbius-Collision Target-Circle Law, and Dyadic Haar-Conductor Telescope

On the target circle `ℤ/Mℤ` (`M ≥ 2`), partitioning frequencies `r ∈ range M` by reduced
denominator `d = M / gcd(r, M)` and expanding each primitive divisor layer into Dirichlet
characters via `sum_primitive_divisor_layer_eq_gauss_character_deficit` reveals the exact mechanism
connecting additive divisor truncation (`Route ARC`) to multiplicative conductor structure
(`Route ODD`):

1. **Complete imprimitive phase-coefficient vanishing and coprime CRT factorization
   (`phaseCoeff_one_changeLevel_eq_zero_of_not_coprime`,
   `phaseCoeff_one_changeLevel_eq_of_coprime`,
   `norm_sq_phaseCoeff_one_changeLevel_eq`):**
   For any `f, k ≥ 1` and `ψ : DirichletCharacter ℂ f` lifted to `χ = ψ.changeLevel (dvd_mul_right f k)`
   modulo `f * k`:
   - if `¬ f.Coprime k`, `phaseCoeff (1 : ZMod (f * k)) χ = 0` identically;
   - if `f.Coprime k`, `phaseCoeff (1 : ZMod (f * k)) χ = ψ⁻¹ (k : ZMod f) * phaseCoeff (1 : ZMod f) ψ * (μ(k) : ℂ)`;
   - in all cases, `‖phaseCoeff (1 : ZMod (f * k)) χ‖² = (if f.Coprime k then (μ(k) : ℝ)² * ‖phaseCoeff (1 : ZMod f) ψ‖² else 0)`.

2. **Divisor-lattice partition of the target circle, multi-divisor Gauss-character Goldbach sum,
   and universal Möbius-collision formulas (`targetCircle_eq_sum_divisors_primitive_layers`,
   `targetCircle_coprime_eq_sum_divisors_gauss_character_deficit`,
   `subgrid_targetCircle_eq_div_mul_modCollision`,
   `top_primitive_targetCircle_eq_moebius_collision`,
   `proper_divisor_targetCircle_eq_neg_offTarget_moebius_collision`):**
   Every subgrid `e ∣ r` (`e ∣ M`) integrates to `(1 / e) C_M(M / e, u)`, so Möbius inversion across
   `e ∈ M.divisors` evaluates the top primitive layer `gcd(r, M) = 1` to
   `(φ(M) / M) G_u(M) + ∑_{e ∈ M.divisors.erase 1} (μ(e) / e) C_M^{≠ M}(M / e, u)` and the
   all-proper-divisors sum `¬ r.Coprime M` to
   `(1 - φ(M) / M) G_u(M) - ∑_{e ∈ M.divisors.erase 1} (μ(e) / e) C_M^{≠ M}(M / e, u)`.

3. **Dyadic `2^m` Haar-collision layer difference and coprime prime-supported zero-Goldbach
   positivity (`dyadic_primitive_layer_eq_haar_collision_diff`,
   `exists_coprime_prime_weight_zero_goldbach_pos_even_subgrid`):**
   At every dyadic divisor `2^m ∣ M` (`m ≥ 1`), the primitive `2^m`-layer equals
   `C_M(2^m, u) - (1 / 2) C_M(2^{m - 1}, u)`, and for every pair of distinct odd primes `p₁ < p₂`
   (`k = (p₁ + p₂) / 2`), the prime-supported weight `u = (log p₁) 1_{p₁} + (log p₂) 1_{p₂}` is
   coprime to `4 k`, has `G_u(4 k) = 0`, yet has strictly positive proper-divisor even-subgrid
   integral `(log p₁) (log p₂) > 0`.
-/

namespace GaloisForLFunctions.Goldbach.OddCharacters

open Finset Complex ArithmeticFunction
open GaloisForLFunctions.LogarithmicChowla
open GaloisForLFunctions.PrimeExponentialSums
open scoped BigOperators Classical ArithmeticFunction.Moebius

noncomputable section
set_option autoImplicit false

/-! ## §1. Complete Imprimitive Phase-Coefficient Vanishing and Coprime CRT Factorization -/

private lemma conj_dirichlet_apply_any {d : ℕ} [NeZero d] (χ : DirichletCharacter ℂ d)
    (x : ZMod d) : (starRingEnd ℂ) (χ x) = χ⁻¹ x := by
  by_cases hx : IsUnit x
  · let z := χ x
    let w := χ⁻¹ x
    have hzw : z * w = 1 := by
      change (χ * χ⁻¹) x = 1
      rw [mul_inv_cancel, MulChar.one_apply hx]
    have hzn : ‖z‖ ≤ 1 := DirichletCharacter.norm_le_one χ x
    have hwn : ‖w‖ ≤ 1 := DirichletCharacter.norm_le_one χ⁻¹ x
    have hprod : ‖z‖ * ‖w‖ = 1 := by rw [← norm_mul, hzw, norm_one]
    have hnorm1 : ‖z‖ = 1 := by nlinarith [norm_nonneg z, norm_nonneg w]
    have hzz : z * (starRingEnd ℂ) z = 1 := by
      rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, hnorm1]
      norm_num
    calc
      (starRingEnd ℂ) z = (w * z) * (starRingEnd ℂ) z := by rw [mul_comm w z, hzw, one_mul]
      _ = w * (z * (starRingEnd ℂ) z) := by ring
      _ = w := by rw [hzz, mul_one]
  · rw [MulChar.map_nonunit χ hx, MulChar.map_nonunit χ⁻¹ hx, map_zero]

private lemma changeLevel_inv_natCast {f N : ℕ} [NeZero f] [NeZero N] (h : f ∣ N)
    (ψ : DirichletCharacter ℂ f) (a : ℕ) :
    (ψ.changeLevel h)⁻¹ (a : ZMod N) =
      if a.Coprime N then ψ⁻¹ (a : ZMod f) else 0 := by
  by_cases hcop : a.Coprime N
  · rw [if_pos hcop]
    have hu : IsUnit (a : ZMod N) := (ZMod.isUnit_iff_coprime a N).mpr hcop
    obtain ⟨u, hu_eq⟩ := hu
    have hval : ψ.changeLevel h (a : ZMod N) = ψ (a : ZMod f) := by
      have hc := DirichletCharacter.changeLevel_eq_cast_of_dvd ψ h u
      rwa [hu_eq, ZMod.cast_natCast h] at hc
    rw [← conj_dirichlet_apply_any (ψ.changeLevel h) (a : ZMod N), hval,
      conj_dirichlet_apply_any ψ (a : ZMod f)]
  · rw [if_neg hcop]
    have hnu : ¬ IsUnit (a : ZMod N) := fun hu => hcop ((ZMod.isUnit_iff_coprime a N).mp hu)
    exact MulChar.map_nonunit (ψ.changeLevel h)⁻¹ hnu

private lemma phaseCoeff_one_eq_sum_range {d : ℕ} [NeZero d] (χ : DirichletCharacter ℂ d) :
    phaseCoeff (1 : ZMod d) χ =
      ∑ a ∈ range d, χ⁻¹ (a : ZMod d) * ex ((a : ℝ) / (d : ℝ)) := by
  unfold phaseCoeff RHTower.dirichletCharacterFourierCoeff
  refine sum_bij'
    (fun x _ => x.val)
    (fun a _ => (a : ZMod d))
    (fun x _ => mem_range.mpr (ZMod.val_lt x))
    (fun _ _ => mem_univ _)
    (fun x _ => ZMod.natCast_zmod_val x)
    (fun a ha => ZMod.val_natCast_of_lt (mem_range.mp ha))
    (fun x _ => ?_)
  rw [ZMod.natCast_zmod_val x]
  congr 1
  have h1 : (1 : ZMod d) = ((1 : ℕ) : ZMod d) := Nat.cast_one.symm
  conv_lhs => rw [h1, ← ZMod.natCast_zmod_val x]
  rw [addPhase_natCast 1 x.val]
  congr 1
  push_cast
  ring

private lemma coprime_add_mul_self_iff (r s t : ℕ) :
    (r + s * t).Coprime s ↔ r.Coprime s := by
  simp only [Nat.Coprime]
  refine ⟨fun h => ?_, fun h => ?_⟩
  · apply Nat.eq_one_of_dvd_one
    rw [← h]
    refine Nat.dvd_gcd ?_ (Nat.gcd_dvd_right r s)
    exact dvd_add (Nat.gcd_dvd_left r s) (dvd_mul_of_dvd_left (Nat.gcd_dvd_right r s) t)
  · apply Nat.eq_one_of_dvd_one
    rw [← h]
    have hd1 := Nat.gcd_dvd_left (r + s * t) s
    have hd2 := Nat.gcd_dvd_right (r + s * t) s
    refine Nat.dvd_gcd ?_ hd2
    have hsub := Nat.dvd_sub hd1 (dvd_mul_of_dvd_left hd2 t)
    rwa [Nat.add_sub_cancel] at hsub

/-- **Non-coprime imprimitive phase-coefficient annihilation:**
if `¬ f.Coprime k`, lifting `ψ : DirichletCharacter ℂ f` to modulus `f * k` has zero `phaseCoeff 1`. -/
theorem phaseCoeff_one_changeLevel_eq_zero_of_not_coprime {f k : ℕ} [NeZero f] [NeZero k]
    [NeZero (f * k)] (ψ : DirichletCharacter ℂ f) (hnot : ¬ f.Coprime k) :
    phaseCoeff (1 : ZMod (f * k)) (ψ.changeLevel (dvd_mul_right f k)) = 0 := by
  have hf0 : 0 < f := Nat.pos_of_ne_zero (NeZero.ne f)
  have hk0 : 0 < k := Nat.pos_of_ne_zero (NeZero.ne k)
  let g := Nat.gcd f k
  have hg_ne1 : g ≠ 1 := fun h1 => hnot h1
  let p := g.minFac
  have hp : p.Prime := Nat.minFac_prime hg_ne1
  have hpf : p ∣ f := dvd_trans (Nat.minFac_dvd g) (Nat.gcd_dvd_left f k)
  have hpk : p ∣ k := dvd_trans (Nat.minFac_dvd g) (Nat.gcd_dvd_right f k)
  let k' := k / p
  let s := f * k'
  have hk'_mul : k' * p = k := Nat.div_mul_cancel hpk
  have hsp : s * p = f * k := by dsimp only [s]; rw [mul_assoc, hk'_mul]
  have hs0 : 0 < s := by
    have hfk0 : 0 < f * k := mul_pos hf0 hk0
    rw [← hsp] at hfk0
    exact Nat.pos_of_mul_pos_right hfk0
  have hps : p ∣ s := dvd_mul_of_dvd_left hpf k'
  have hfk_dvd_s2 : f * k ∣ s * s := by
    rw [← hsp]
    exact mul_dvd_mul_left s hps
  have hs_dvd_fk : s ∣ f * k := ⟨p, hsp.symm⟩
  have hcop_fk_iff_s : ∀ c : ℕ, c.Coprime (f * k) ↔ c.Coprime s := fun c =>
    ⟨fun hc => hc.coprime_dvd_right hs_dvd_fk,
     fun hc => (hc.mul_right hc).coprime_dvd_right hfk_dvd_s2⟩
  rw [phaseCoeff_one_eq_sum_range]
  have hpart :
      ∑ a ∈ range (f * k),
          (ψ.changeLevel (dvd_mul_right f k))⁻¹ (a : ZMod (f * k)) *
            ex ((a : ℝ) / ((f * k : ℕ) : ℝ)) =
        ∑ r ∈ range s, ∑ t ∈ range p,
          (ψ.changeLevel (dvd_mul_right f k))⁻¹ ((r + s * t : ℕ) : ZMod (f * k)) *
            ex (((r + s * t : ℕ) : ℝ) / ((f * k : ℕ) : ℝ)) := by
    rw [← sum_product']
    refine sum_bij'
      (fun a _ => (a % s, a / s))
      (fun q _ => q.1 + s * q.2)
      (fun a ha => by
        have ha_lt : a < s * p := by rw [hsp]; exact mem_range.mp ha
        rw [mem_product, mem_range, mem_range]
        refine ⟨Nat.mod_lt a hs0, ?_⟩
        exact (Nat.div_lt_iff_lt_mul hs0).mpr (by rw [mul_comm]; exact ha_lt))
      (fun q hq => by
        obtain ⟨hr, ht⟩ := mem_product.mp hq
        have hr_lt := mem_range.mp hr
        have ht_lt := mem_range.mp ht
        rw [mem_range, ← hsp]
        have hle : q.2 + 1 ≤ p := ht_lt
        nlinarith)
      (fun a _ => Nat.mod_add_div a s)
      (fun q hq => by
        obtain ⟨hr, _⟩ := mem_product.mp hq
        have hr_lt := mem_range.mp hr
        ext
        · dsimp only
          rw [mul_comm s q.2, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hr_lt]
        · dsimp only
          rw [mul_comm s q.2, Nat.add_mul_div_right _ _ hs0, Nat.div_eq_of_lt hr_lt, zero_add])
      (fun a _ => by rw [Nat.mod_add_div a s])
  rw [hpart]
  refine sum_eq_zero fun r _ => ?_
  have hchar_const : ∀ t ∈ range p,
      (ψ.changeLevel (dvd_mul_right f k))⁻¹ ((r + s * t : ℕ) : ZMod (f * k)) =
        (ψ.changeLevel (dvd_mul_right f k))⁻¹ (r : ZMod (f * k)) := by
    intro t _
    rw [changeLevel_inv_natCast, changeLevel_inv_natCast]
    have hcop_eq : (r + s * t).Coprime (f * k) ↔ r.Coprime (f * k) := by
      rw [hcop_fk_iff_s, hcop_fk_iff_s]
      exact coprime_add_mul_self_iff r s t
    have hcast_f : ((r + s * t : ℕ) : ZMod f) = (r : ZMod f) := by
      dsimp only [s]
      push_cast
      rw [ZMod.natCast_self f, zero_mul, zero_mul, add_zero]
    by_cases hrc : r.Coprime (f * k)
    · rw [if_pos (hcop_eq.mpr hrc), if_pos hrc, hcast_f]
    · rw [if_neg (fun h => hrc (hcop_eq.mp h)), if_neg hrc]
  have hphase_split : ∀ t ∈ range p,
      ex (((r + s * t : ℕ) : ℝ) / ((f * k : ℕ) : ℝ)) =
        ex ((r : ℝ) / ((f * k : ℕ) : ℝ)) * ex (((1 : ℤ) : ℝ) * (t : ℝ) / (p : ℝ)) := by
    intro t _
    have hsr : (s : ℝ) ≠ 0 := by exact_mod_cast hs0.ne'
    rw [← ex_add]
    congr 1
    rw [← hsp]
    push_cast
    have h1 : ((r : ℝ) + (s : ℝ) * (t : ℝ)) / ((s : ℝ) * (p : ℝ)) =
        (r : ℝ) / ((s : ℝ) * (p : ℝ)) + ((s : ℝ) * (t : ℝ)) / ((s : ℝ) * (p : ℝ)) :=
      add_div _ _ _
    have h2 : ((s : ℝ) * (t : ℝ)) / ((s : ℝ) * (p : ℝ)) = 1 * (t : ℝ) / (p : ℝ) := by
      rw [mul_div_mul_left _ _ hsr, one_mul]
    rw [h1, h2]
  have hterm : ∀ t ∈ range p,
      (ψ.changeLevel (dvd_mul_right f k))⁻¹ ((r + s * t : ℕ) : ZMod (f * k)) *
          ex (((r + s * t : ℕ) : ℝ) / ((f * k : ℕ) : ℝ)) =
        ((ψ.changeLevel (dvd_mul_right f k))⁻¹ (r : ZMod (f * k)) *
          ex ((r : ℝ) / ((f * k : ℕ) : ℝ))) *
          ex (((1 : ℤ) : ℝ) * (t : ℝ) / (p : ℝ)) := by
    intro t ht
    rw [hchar_const t ht, hphase_split t ht, mul_assoc]
  rw [sum_congr rfl hterm, ← mul_sum]
  have hd : |(1 : ℤ)| < (p : ℤ) := by
    rw [abs_lt]
    exact ⟨by omega, by exact_mod_cast hp.one_lt⟩
  rw [sum_ex_mul_div hp.pos hd, if_neg one_ne_zero, mul_zero]

/-- **Exact coprime CRT imprimitive phase-coefficient factorization:**
whenever `f.Coprime k`, lifting `ψ : DirichletCharacter ℂ f` to modulus `f * k` satisfies
`phaseCoeff 1 (ψ.changeLevel (dvd_mul_right f k)) = ψ⁻¹ (k : ZMod f) * phaseCoeff 1 ψ * μ(k)`. -/
theorem phaseCoeff_one_changeLevel_eq_of_coprime {f k : ℕ} [NeZero f] [NeZero k]
    [NeZero (f * k)] (ψ : DirichletCharacter ℂ f) (hcop : f.Coprime k) :
    phaseCoeff (1 : ZMod (f * k)) (ψ.changeLevel (dvd_mul_right f k)) =
      ψ⁻¹ (k : ZMod f) * phaseCoeff (1 : ZMod f) ψ * ((moebius k : ℤ) : ℂ) := by
  have hf0 : 0 < f := Nat.pos_of_ne_zero (NeZero.ne f)
  have hk0 : 0 < k := Nat.pos_of_ne_zero (NeZero.ne k)
  have hfk0 : 0 < f * k := mul_pos hf0 hk0
  have hfr : (f : ℝ) ≠ 0 := by exact_mod_cast hf0.ne'
  have hkr : (k : ℝ) ≠ 0 := by exact_mod_cast hk0.ne'
  let S := range f ×ˢ range k
  let crtMap : ℕ × ℕ → ℕ := fun p => (k * p.1 + f * p.2) % (f * k)
  have hinj : Set.InjOn crtMap (S : Set (ℕ × ℕ)) := by
    intro p₁ hp₁ p₂ hp₂ heq
    simp only [mem_coe, S, mem_product, mem_range] at hp₁ hp₂
    dsimp only [crtMap] at heq
    have hmod_f :
        (((k * p₁.1 + f * p₁.2 : ℕ) : ZMod f)) = (((k * p₂.1 + f * p₂.2 : ℕ) : ZMod f)) := by
      have h1 : ((((k * p₁.1 + f * p₁.2) % (f * k) : ℕ) : ZMod f)) =
          (((k * p₁.1 + f * p₁.2 : ℕ) : ZMod f)) := by
        rw [← ZMod.cast_natCast (dvd_mul_right f k), ZMod.natCast_mod,
          ZMod.cast_natCast (dvd_mul_right f k)]
      have h2 : ((((k * p₂.1 + f * p₂.2) % (f * k) : ℕ) : ZMod f)) =
          (((k * p₂.1 + f * p₂.2 : ℕ) : ZMod f)) := by
        rw [← ZMod.cast_natCast (dvd_mul_right f k), ZMod.natCast_mod,
          ZMod.cast_natCast (dvd_mul_right f k)]
      rw [← h1, heq, h2]
    have hy_eq : p₁.1 = p₂.1 := by
      have hkf : ((k * p₁.1 + f * p₁.2 : ℕ) : ZMod f) = (k : ZMod f) * (p₁.1 : ZMod f) := by
        push_cast; rw [ZMod.natCast_self f, zero_mul, add_zero]
      have hkf2 : ((k * p₂.1 + f * p₂.2 : ℕ) : ZMod f) = (k : ZMod f) * (p₂.1 : ZMod f) := by
        push_cast; rw [ZMod.natCast_self f, zero_mul, add_zero]
      rw [hkf, hkf2] at hmod_f
      let uk : (ZMod f)ˣ := ZMod.unitOfCoprime k hcop.symm
      have huk : (uk : ZMod f) = (k : ZMod f) := ZMod.coe_unitOfCoprime k hcop.symm
      rw [← huk] at hmod_f
      have hp_cast : (p₁.1 : ZMod f) = (p₂.1 : ZMod f) := by
        have hmul := congrArg (fun x : ZMod f => ((uk⁻¹ : (ZMod f)ˣ) : ZMod f) * x) hmod_f
        have hinv : (((uk⁻¹ : (ZMod f)ˣ) : ZMod f) * (uk : ZMod f)) = 1 := by
          exact_mod_cast Units.inv_mul uk
        rwa [← mul_assoc, ← mul_assoc, hinv, one_mul, one_mul] at hmul
      have hv := congrArg ZMod.val hp_cast
      rwa [ZMod.val_natCast_of_lt hp₁.1, ZMod.val_natCast_of_lt hp₂.1] at hv
    have hmod_k :
        (((k * p₁.1 + f * p₁.2 : ℕ) : ZMod k)) = (((k * p₂.1 + f * p₂.2 : ℕ) : ZMod k)) := by
      have h1 : ((((k * p₁.1 + f * p₁.2) % (f * k) : ℕ) : ZMod k)) =
          (((k * p₁.1 + f * p₁.2 : ℕ) : ZMod k)) := by
        rw [← ZMod.cast_natCast (dvd_mul_left k f), ZMod.natCast_mod,
          ZMod.cast_natCast (dvd_mul_left k f)]
      have h2 : ((((k * p₂.1 + f * p₂.2) % (f * k) : ℕ) : ZMod k)) =
          (((k * p₂.1 + f * p₂.2 : ℕ) : ZMod k)) := by
        rw [← ZMod.cast_natCast (dvd_mul_left k f), ZMod.natCast_mod,
          ZMod.cast_natCast (dvd_mul_left k f)]
      rw [← h1, heq, h2]
    have hz_eq : p₁.2 = p₂.2 := by
      have hfk1 : ((k * p₁.1 + f * p₁.2 : ℕ) : ZMod k) = (f : ZMod k) * (p₁.2 : ZMod k) := by
        push_cast; rw [ZMod.natCast_self k, zero_mul, zero_add]
      have hfk2 : ((k * p₂.1 + f * p₂.2 : ℕ) : ZMod k) = (f : ZMod k) * (p₂.2 : ZMod k) := by
        push_cast; rw [ZMod.natCast_self k, zero_mul, zero_add]
      rw [hfk1, hfk2] at hmod_k
      let uf : (ZMod k)ˣ := ZMod.unitOfCoprime f hcop
      have huf : (uf : ZMod k) = (f : ZMod k) := ZMod.coe_unitOfCoprime f hcop
      rw [← huf] at hmod_k
      have hp_cast : (p₁.2 : ZMod k) = (p₂.2 : ZMod k) := by
        have hmul := congrArg (fun x : ZMod k => ((uf⁻¹ : (ZMod k)ˣ) : ZMod k) * x) hmod_k
        have hinv : (((uf⁻¹ : (ZMod k)ˣ) : ZMod k) * (uf : ZMod k)) = 1 := by
          exact_mod_cast Units.inv_mul uf
        rwa [← mul_assoc, ← mul_assoc, hinv, one_mul, one_mul] at hmul
      have hv := congrArg ZMod.val hp_cast
      rwa [ZMod.val_natCast_of_lt hp₁.2, ZMod.val_natCast_of_lt hp₂.2] at hv
    exact Prod.ext hy_eq hz_eq
  have himg_eq : S.image crtMap = range (f * k) := by
    apply eq_of_subset_of_card_le
    · intro a ha
      obtain ⟨p, _, rfl⟩ := mem_image.mp ha
      exact mem_range.mpr (Nat.mod_lt _ hfk0)
    · rw [card_image_of_injOn hinj, card_range]
      dsimp only [S]
      rw [card_product, card_range, card_range]
  rw [phaseCoeff_one_eq_sum_range, ← himg_eq, sum_image hinj]
  dsimp only [S]
  rw [sum_product]
  have hfactor : ∀ y ∈ range f, ∀ z ∈ range k,
      (ψ.changeLevel (dvd_mul_right f k))⁻¹ ((crtMap (y, z) : ℕ) : ZMod (f * k)) *
          ex (((crtMap (y, z) : ℕ) : ℝ) / ((f * k : ℕ) : ℝ)) =
        ψ⁻¹ (k : ZMod f) *
          (ψ⁻¹ (y : ZMod f) * ex ((y : ℝ) / (f : ℝ))) *
          ((1 : DirichletCharacter ℂ k)⁻¹ (z : ZMod k) * ex ((z : ℝ) / (k : ℝ))) := by
    intro y _ z _
    let m := k * y + f * z
    have hex_m :
        ex (((crtMap (y, z) : ℕ) : ℝ) / ((f * k : ℕ) : ℝ)) =
          ex ((y : ℝ) / (f : ℝ)) * ex ((z : ℝ) / (k : ℝ)) := by
      dsimp only [crtMap]
      let q := m / (f * k)
      have hdiv : (f * k) * q + m % (f * k) = m := Nat.div_add_mod m (f * k)
      have harg1 :
          (((m % (f * k) : ℕ) : ℝ) / ((f * k : ℕ) : ℝ)) =
            (m : ℝ) / ((f * k : ℕ) : ℝ) + ((-(q : ℤ) : ℤ) : ℝ) := by
        have hc : ((f * k : ℕ) : ℝ) * (q : ℝ) + ((m % (f * k) : ℕ) : ℝ) = (m : ℝ) := by
          exact_mod_cast hdiv
        have hfkr : ((f * k : ℕ) : ℝ) ≠ 0 := by exact_mod_cast hfk0.ne'
        push_cast at hc ⊢
        have hfkr' : (f : ℝ) * (k : ℝ) ≠ 0 := by exact_mod_cast hfkr
        apply mul_right_cancel₀ hfkr'
        rw [div_mul_cancel₀ _ hfkr', add_mul, div_mul_cancel₀ _ hfkr']
        linarith
      change ex (((m % (f * k) : ℕ) : ℝ) / ((f * k : ℕ) : ℝ)) = _
      rw [harg1, ex_add_int, ← ex_add]
      congr 1
      dsimp only [m]
      push_cast
      rw [add_div, mul_div_mul_right _ _ hkr, mul_div_mul_left _ _ hfr]
    have hcast_fk : ((crtMap (y, z) : ℕ) : ZMod (f * k)) = (m : ZMod (f * k)) := by
      dsimp only [crtMap]
      exact ZMod.natCast_mod m (f * k)
    rw [hex_m, hcast_fk, changeLevel_inv_natCast]
    have hm_f : (m : ZMod f) = (k : ZMod f) * (y : ZMod f) := by
      dsimp only [m]; push_cast; rw [ZMod.natCast_self f, zero_mul, add_zero]
    have hm_k : (m : ZMod k) = (f : ZMod k) * (z : ZMod k) := by
      dsimp only [m]; push_cast; rw [ZMod.natCast_self k, zero_mul, zero_add]
    have huk_unit : IsUnit (k : ZMod f) := (ZMod.isUnit_iff_coprime k f).mpr hcop.symm
    have huf_unit : IsUnit (f : ZMod k) := (ZMod.isUnit_iff_coprime f k).mpr hcop
    have hcop_iff : m.Coprime (f * k) ↔ IsUnit (y : ZMod f) ∧ IsUnit (z : ZMod k) := by
      rw [Nat.coprime_mul_iff_right, ← ZMod.isUnit_iff_coprime m f,
        ← ZMod.isUnit_iff_coprime m k, hm_f, hm_k,
        huk_unit.mul_right_iff, huf_unit.mul_right_iff]
    by_cases hyz : IsUnit (y : ZMod f) ∧ IsUnit (z : ZMod k)
    · rw [if_pos (hcop_iff.mpr hyz), hm_f, map_mul, inv_one, MulChar.one_apply hyz.2]
      ring
    · rw [if_neg (fun h => hyz (hcop_iff.mp h)), zero_mul]
      by_cases hy : IsUnit (y : ZMod f)
      · have hz_nu : ¬ IsUnit (z : ZMod k) := fun hz => hyz ⟨hy, hz⟩
        rw [MulChar.map_nonunit (1 : DirichletCharacter ℂ k)⁻¹ hz_nu]
        ring
      · rw [MulChar.map_nonunit ψ⁻¹ hy]
        ring
  have hsum_eq :
      ∑ y ∈ range f, ∑ z ∈ range k,
          (ψ.changeLevel (dvd_mul_right f k))⁻¹ ((crtMap (y, z) : ℕ) : ZMod (f * k)) *
            ex (((crtMap (y, z) : ℕ) : ℝ) / ((f * k : ℕ) : ℝ)) =
        ψ⁻¹ (k : ZMod f) *
          (∑ y ∈ range f, ψ⁻¹ (y : ZMod f) * ex ((y : ℝ) / (f : ℝ))) *
          (∑ z ∈ range k,
            (1 : DirichletCharacter ℂ k)⁻¹ (z : ZMod k) * ex ((z : ℝ) / (k : ℝ))) := by
    rw [mul_assoc, mul_sum]
    refine sum_congr rfl fun y hy => ?_
    rw [sum_mul, ← mul_assoc, mul_sum]
    refine sum_congr rfl fun z hz => ?_
    rw [hfactor y hy z hz]
  rw [hsum_eq, ← phaseCoeff_one_eq_sum_range ψ,
    ← phaseCoeff_one_eq_sum_range (1 : DirichletCharacter ℂ k)]
  have hmoeb : phaseCoeff (1 : ZMod k) (1 : DirichletCharacter ℂ k) = ((moebius k : ℤ) : ℂ) := by
    have h1 := GaloisForLFunctions.Goldbach.MajorArcs.phaseCoeff_one_eq_moebius (1 : (ZMod k)ˣ)
    rwa [Units.val_one] at h1
  rw [hmoeb]

/-- **Exact squared-norm redistribution for imprimitive `phaseCoeff 1`:**
for every `f, k ≥ 1` and `ψ : DirichletCharacter ℂ f`,
`‖phaseCoeff (1 : ZMod (f * k)) (ψ.changeLevel (dvd_mul_right f k))‖²` equals
`((μ(k) : ℤ) : ℝ)² * ‖phaseCoeff (1 : ZMod f) ψ‖²` if `f.Coprime k`, and `0` otherwise. -/
theorem norm_sq_phaseCoeff_one_changeLevel_eq {f k : ℕ} [NeZero f] [NeZero k]
    [NeZero (f * k)] (ψ : DirichletCharacter ℂ f) :
    ‖phaseCoeff (1 : ZMod (f * k)) (ψ.changeLevel (dvd_mul_right f k))‖ ^ 2 =
      if f.Coprime k then
        (((moebius k : ℤ) : ℝ) ^ 2) * ‖phaseCoeff (1 : ZMod f) ψ‖ ^ 2
      else 0 := by
  by_cases hcop : f.Coprime k
  · rw [if_pos hcop, phaseCoeff_one_changeLevel_eq_of_coprime ψ hcop]
    have huk : IsUnit (k : ZMod f) := (ZMod.isUnit_iff_coprime k f).mpr hcop.symm
    have hnorm1 : ‖ψ⁻¹ (k : ZMod f)‖ = 1 := by
      let z := ψ⁻¹ (k : ZMod f)
      let w := ψ (k : ZMod f)
      have hzw : z * w = 1 := by
        change (ψ⁻¹ * ψ) (k : ZMod f) = 1
        rw [inv_mul_cancel, MulChar.one_apply huk]
      have h1 : ‖z‖ ≤ 1 := DirichletCharacter.norm_le_one ψ⁻¹ _
      have h2 : ‖w‖ ≤ 1 := DirichletCharacter.norm_le_one ψ _
      have hp : ‖z‖ * ‖w‖ = 1 := by rw [← norm_mul, hzw, norm_one]
      nlinarith [norm_nonneg z, norm_nonneg w]
    have hnorm_mu : ‖((moebius k : ℤ) : ℂ)‖ ^ 2 = (((moebius k : ℤ) : ℝ) ^ 2) := by
      have hc : (((moebius k : ℤ) : ℂ)) = ((((moebius k : ℤ) : ℝ)) : ℂ) := by push_cast; rfl
      rw [hc, Complex.norm_real, Real.norm_eq_abs, sq_abs]
    rw [norm_mul, norm_mul, hnorm1, one_mul, mul_pow, hnorm_mu]
    ring
  · rw [if_neg hcop, phaseCoeff_one_changeLevel_eq_zero_of_not_coprime ψ hcop]
    norm_num

/-! ## §2. Divisor-Lattice Target-Circle Partition and Universal Möbius-Collision Law -/

/-- Modulo-`q` additive collision weight on `Ico 1 M`:
`C_M(q, u) = ∑_{1 ≤ n₁, n₂ < M, (n₁ + n₂) % q = 0} u(n₁) u(n₂)`. -/
def targetModCollision (M q : ℕ) (u : ℕ → ℝ) : ℝ :=
  ∑ n₁ ∈ Ico 1 M, ∑ n₂ ∈ (Ico 1 M).filter (fun n₂ => (n₁ + n₂) % q = 0), u n₁ * u n₂

/-- Off-target modulo-`q` collision weight (`n₁ + n₂ ≠ M`) on `Ico 1 M`. -/
def targetOffModCollision (M q : ℕ) (u : ℕ → ℝ) : ℝ :=
  ∑ n₁ ∈ Ico 1 M,
    ∑ n₂ ∈ (Ico 1 M).filter (fun n₂ => (n₁ + n₂) % q = 0 ∧ n₁ + n₂ ≠ M), u n₁ * u n₂

/-- **Exact divisor-lattice partition of the target circle (`M ≥ 2`):**
partitioning `r ∈ range M` by reduced denominator `d = M / gcd(r, M) ∈ M.divisors` decomposes
`targetGoldbachConv M u` into its primitive divisor layers. -/
theorem targetCircle_eq_sum_divisors_primitive_layers {M : ℕ} (hM : 2 ≤ M) (u : ℕ → ℝ) :
    ((targetGoldbachConv M u : ℝ) : ℂ) =
      (1 / (M : ℂ)) *
        ∑ d ∈ M.divisors,
          ∑ a ∈ (range d).filter (·.Coprime d),
            (∑ n ∈ Ico 1 M, (u n : ℂ) * ex ((n : ℝ) * (a : ℝ) / (d : ℝ))) ^ 2 := by
  have hM0 : 0 < M := by omega
  rw [targetCircle_goldbach_eq_unphased_mean_sq hM u]
  congr 1
  rw [← sum_sigma']
  refine sum_bij'
    (fun r _ => ⟨M / Nat.gcd r M, r / Nat.gcd r M⟩)
    (fun p _ => p.2 * (M / p.1))
    (fun r hr => by
      have hr_lt := mem_range.mp hr
      let g := Nat.gcd r M
      have hg0 : 0 < g := Nat.gcd_pos_of_pos_right r hM0
      have hgM : g ∣ M := Nat.gcd_dvd_right r M
      have hgr : g ∣ r := Nat.gcd_dvd_left r M
      rw [mem_sigma, Nat.mem_divisors, mem_filter, mem_range]
      refine ⟨⟨Nat.div_dvd_of_dvd hgM, hM0.ne'⟩, ?_, Nat.coprime_div_gcd_div_gcd hg0⟩
      have hmul_lt : (r / g) * g < (M / g) * g := by
        rwa [Nat.div_mul_cancel hgr, Nat.div_mul_cancel hgM]
      exact (Nat.mul_lt_mul_right hg0).mp hmul_lt)
    (fun p hp => by
      obtain ⟨hd_div, ha_filt⟩ := mem_sigma.mp hp
      have hd_dvd : p.1 ∣ M := Nat.dvd_of_mem_divisors hd_div
      have hd0 : 0 < p.1 := Nat.pos_of_mem_divisors hd_div
      have hq0 : 0 < M / p.1 := Nat.div_pos (Nat.le_of_dvd hM0 hd_dvd) hd0
      have ha_lt : p.2 < p.1 := mem_range.mp (mem_filter.mp ha_filt).1
      rw [mem_range]
      calc
        p.2 * (M / p.1) < p.1 * (M / p.1) := (Nat.mul_lt_mul_right hq0).mpr ha_lt
        _ = M := Nat.mul_div_cancel' hd_dvd)
    (fun r _ => by
      dsimp only
      let g := Nat.gcd r M
      have hg0 : 0 < g := Nat.gcd_pos_of_pos_right r hM0
      have hgM : g ∣ M := Nat.gcd_dvd_right r M
      have hgr : g ∣ r := Nat.gcd_dvd_left r M
      have hd0 : 0 < M / g := Nat.div_pos (Nat.le_of_dvd hM0 hgM) hg0
      have hMg : M / (M / g) = g := by
        conv_lhs => rw [← Nat.div_mul_cancel hgM]
        exact Nat.mul_div_cancel_left g hd0
      rw [hMg, Nat.div_mul_cancel hgr])
    (fun p hp => by
      obtain ⟨hd_div, ha_filt⟩ := mem_sigma.mp hp
      have hd_dvd : p.1 ∣ M := Nat.dvd_of_mem_divisors hd_div
      have hd0 : 0 < p.1 := Nat.pos_of_mem_divisors hd_div
      let q := M / p.1
      have hq0 : 0 < q := Nat.div_pos (Nat.le_of_dvd hM0 hd_dvd) hd0
      have hdq : p.1 * q = M := Nat.mul_div_cancel' hd_dvd
      have ha_cop : p.2.Coprime p.1 := (mem_filter.mp ha_filt).2
      have hgcd_eq : Nat.gcd (p.2 * q) M = q := by
        rw [← hdq, Nat.gcd_mul_right, ha_cop.gcd_eq_one, one_mul]
      refine Sigma.ext ?_ (heq_of_eq ?_)
      · dsimp only
        change M / Nat.gcd (p.2 * q) M = p.1
        rw [hgcd_eq, ← hdq, Nat.mul_div_cancel p.1 hq0]
      · dsimp only
        change (p.2 * q) / Nat.gcd (p.2 * q) M = p.2
        rw [hgcd_eq, Nat.mul_div_cancel p.2 hq0])
    (fun r _ => ?_)
  dsimp only
  let g := Nat.gcd r M
  have hg0 : 0 < g := Nat.gcd_pos_of_pos_right r hM0
  have hgr_ne : (g : ℝ) ≠ 0 := by exact_mod_cast hg0.ne'
  have hgM : g ∣ M := Nat.gcd_dvd_right r M
  have hgr : g ∣ r := Nat.gcd_dvd_left r M
  unfold targetCircleFourier
  congr 1
  refine sum_congr rfl fun n _ => ?_
  congr 2
  have hrc : (r : ℝ) = ((r / g : ℕ) : ℝ) * (g : ℝ) := by
    exact_mod_cast (Nat.div_mul_cancel hgr).symm
  have hMc : (M : ℝ) = ((M / g : ℕ) : ℝ) * (g : ℝ) := by
    exact_mod_cast (Nat.div_mul_cancel hgM).symm
  rw [hrc, hMc, ← mul_assoc, mul_div_mul_right _ _ hgr_ne]

/-- **Multi-divisor Gauss-sum character deficit representation of `targetGoldbachConv M u`:**
when `u` is supported on integers in `Ico 1 M` coprime to `M`, substituting the Gauss-sum character
deficit layer-by-layer across `d ∈ M.divisors` expresses `G_u(M)` purely in terms of Dirichlet
characters across all divisors `d ∣ M`. -/
theorem targetCircle_coprime_eq_sum_divisors_gauss_character_deficit {M : ℕ} (hM : 2 ≤ M)
    (u : ℕ → ℝ) (hcop : ∀ n ∈ Ico 1 M, u n ≠ 0 → n.Coprime M) :
    ((targetGoldbachConv M u : ℝ) : ℂ) =
      (1 / (M : ℂ)) *
        ∑ d ∈ M.divisors,
          if hd : 0 < d then
            letI : NeZero d := ⟨hd.ne'⟩
            (1 / (d.totient : ℂ)) *
              ∑ χ : DirichletCharacter ℂ d,
                χ (-1) * ((‖phaseCoeff 1 χ‖ ^ 2 : ℝ) : ℂ) *
                  ((‖∑ n ∈ (Ico 1 M).filter (fun n => n.Coprime M),
                      (u n : ℂ) * χ (n : ZMod d)‖ ^ 2 : ℝ) : ℂ)
          else 0 := by
  rw [targetCircle_eq_sum_divisors_primitive_layers hM u]
  congr 1
  refine sum_congr rfl fun d hd_mem => ?_
  have hd0 : 0 < d := Nat.pos_of_mem_divisors hd_mem
  have hd_dvd : d ∣ M := Nat.dvd_of_mem_divisors hd_mem
  rw [dif_pos hd0]
  letI : NeZero d := ⟨hd0.ne'⟩
  let S := (Ico 1 M).filter (fun n => n.Coprime M)
  have hS_unit : ∀ n ∈ S, IsUnit (n : ZMod d) := by
    intro n hn
    have hnM : n.Coprime M := (mem_filter.mp hn).2
    exact (ZMod.isUnit_iff_coprime n d).mpr (hnM.coprime_dvd_right hd_dvd)
  have htrim : ∀ a ∈ (range d).filter (·.Coprime d),
      (∑ n ∈ Ico 1 M, (u n : ℂ) * ex ((n : ℝ) * (a : ℝ) / (d : ℝ))) ^ 2 =
        (∑ n ∈ S, (u n : ℂ) * ex ((n : ℝ) * (a : ℝ) / (d : ℝ))) ^ 2 := by
    intro a _
    congr 1
    dsimp only [S]
    rw [sum_filter]
    refine sum_congr rfl fun n hn => ?_
    by_cases hnc : n.Coprime M
    · rw [if_pos hnc]
    · rw [if_neg hnc]
      have hu0 : u n = 0 := by
        by_contra hne
        exact hnc (hcop n hn hne)
      simp [hu0]
  rw [sum_congr rfl htrim]
  exact sum_primitive_divisor_layer_eq_gauss_character_deficit hS_unit u

private lemma sum_ex_mul_div_mod_nat {q : ℕ} (hq : 0 < q) (s : ℕ) :
    ∑ b ∈ range q, ex ((s : ℝ) * (b : ℝ) / (q : ℝ)) =
      if s % q = 0 then (q : ℂ) else 0 := by
  have hqr : (q : ℝ) ≠ 0 := by exact_mod_cast hq.ne'
  let r := s % q
  let k := s / q
  have hdiv : q * k + r = s := Nat.div_add_mod s q
  have hr_lt : r < q := Nat.mod_lt s hq
  have hterm : ∀ b : ℕ,
      ex ((s : ℝ) * (b : ℝ) / (q : ℝ)) =
        ex (((r : ℤ) : ℝ) * (b : ℝ) / (q : ℝ)) := fun b => by
    have harg : (s : ℝ) * (b : ℝ) / (q : ℝ) =
        (((r : ℤ) : ℝ) * (b : ℝ) / (q : ℝ)) + (((k * b : ℕ) : ℤ) : ℝ) := by
      have hc : (q : ℝ) * (k : ℝ) + (r : ℝ) = (s : ℝ) := by exact_mod_cast hdiv
      rw [← hc]
      push_cast
      field_simp [hqr]
    rw [harg, ex_add_int]
  simp_rw [hterm]
  have hd : |(r : ℤ)| < (q : ℤ) := by
    rw [abs_lt]
    exact ⟨by omega, by exact_mod_cast hr_lt⟩
  rw [sum_ex_mul_div hq hd]
  by_cases hr0 : r = 0
  · have hz0 : (r : ℤ) = 0 := by exact_mod_cast hr0
    rw [if_pos hz0, if_pos hr0]
  · have hzne : (r : ℤ) ≠ 0 := by exact_mod_cast hr0
    rw [if_neg hzne, if_neg hr0]

/-- **Exact `e`-subgrid target-circle collision identity (`e ∈ M.divisors`, `M ≥ 2`):**
`(1 / M) ∑_{r < M, e ∣ r} û_M(r)² = (1 / e) C_M(M / e, u)`. -/
theorem subgrid_targetCircle_eq_div_mul_modCollision {M e : ℕ} (hM : 2 ≤ M)
    (he : e ∈ M.divisors) (u : ℕ → ℝ) :
    (1 / (M : ℂ)) * ∑ r ∈ (range M).filter (fun r => e ∣ r), targetCircleFourier M u r ^ 2 =
      (((1 / (e : ℝ)) * targetModCollision M (M / e) u : ℝ) : ℂ) := by
  have hM0 : 0 < M := by omega
  have he_dvd : e ∣ M := Nat.dvd_of_mem_divisors he
  have he0 : 0 < e := Nat.pos_of_mem_divisors he
  let q := M / e
  have heq_M : e * q = M := Nat.mul_div_cancel' he_dvd
  have hq0 : 0 < q := Nat.div_pos (Nat.le_of_dvd hM0 he_dvd) he0
  have her : (e : ℝ) ≠ 0 := by exact_mod_cast he0.ne'
  have hec : (e : ℂ) ≠ 0 := by exact_mod_cast he0.ne'
  have hqc : (q : ℂ) ≠ 0 := by exact_mod_cast hq0.ne'
  have himg : (range M).filter (fun r => e ∣ r) = (range q).image (fun b => e * b) := by
    ext r
    simp only [mem_filter, mem_range, mem_image]
    constructor
    · rintro ⟨hr_lt, b, rfl⟩
      refine ⟨b, ?_, rfl⟩
      rw [← heq_M] at hr_lt
      exact (Nat.mul_lt_mul_left he0).mp hr_lt
    · rintro ⟨b, hb_lt, rfl⟩
      exact ⟨by rw [← heq_M]; exact (Nat.mul_lt_mul_left he0).mpr hb_lt, ⟨b, rfl⟩⟩
  rw [himg, sum_image (fun b₁ _ b₂ _ h => Nat.eq_of_mul_eq_mul_left he0 h)]
  have hexp : ∀ b ∈ range q,
      targetCircleFourier M u (e * b) ^ 2 =
        ∑ n₁ ∈ Ico 1 M, ∑ n₂ ∈ Ico 1 M,
          ((u n₁ * u n₂ : ℝ) : ℂ) * ex (((n₁ + n₂ : ℕ) : ℝ) * (b : ℝ) / (q : ℝ)) := by
    intro b _
    unfold targetCircleFourier
    rw [sq, sum_mul]
    refine sum_congr rfl fun n₁ _ => ?_
    rw [mul_sum]
    refine sum_congr rfl fun n₂ _ => ?_
    have hph :
        ex ((n₁ : ℝ) * ((e * b : ℕ) : ℝ) / (M : ℝ)) *
            ex ((n₂ : ℝ) * ((e * b : ℕ) : ℝ) / (M : ℝ)) =
          ex (((n₁ + n₂ : ℕ) : ℝ) * (b : ℝ) / (q : ℝ)) := by
      rw [← ex_add]
      congr 1
      rw [← heq_M]
      push_cast
      have h1 : (n₁ : ℝ) * ((e : ℝ) * (b : ℝ)) / ((e : ℝ) * (q : ℝ)) =
          (n₁ : ℝ) * (b : ℝ) / (q : ℝ) := by
        rw [← mul_assoc, mul_comm (n₁ : ℝ) (e : ℝ), mul_assoc, mul_div_mul_left _ _ her]
      have h2 : (n₂ : ℝ) * ((e : ℝ) * (b : ℝ)) / ((e : ℝ) * (q : ℝ)) =
          (n₂ : ℝ) * (b : ℝ) / (q : ℝ) := by
        rw [← mul_assoc, mul_comm (n₂ : ℝ) (e : ℝ), mul_assoc, mul_div_mul_left _ _ her]
      rw [h1, h2]
      ring
    rw [Complex.ofReal_mul]
    calc
      (u n₁ : ℂ) * ex ((n₁ : ℝ) * ((e * b : ℕ) : ℝ) / (M : ℝ)) *
          ((u n₂ : ℂ) * ex ((n₂ : ℝ) * ((e * b : ℕ) : ℝ) / (M : ℝ)))
        = ((u n₁ : ℂ) * (u n₂ : ℂ)) *
            (ex ((n₁ : ℝ) * ((e * b : ℕ) : ℝ) / (M : ℝ)) *
              ex ((n₂ : ℝ) * ((e * b : ℕ) : ℝ) / (M : ℝ))) := by ring
      _ = ((u n₁ : ℂ) * (u n₂ : ℂ)) *
            ex (((n₁ + n₂ : ℕ) : ℝ) * (b : ℝ) / (q : ℝ)) := by rw [hph]
  rw [sum_congr rfl hexp, sum_comm]
  have hinner : ∀ n₁ ∈ Ico 1 M,
      ∑ b ∈ range q, ∑ n₂ ∈ Ico 1 M,
          ((u n₁ * u n₂ : ℝ) : ℂ) * ex (((n₁ + n₂ : ℕ) : ℝ) * (b : ℝ) / (q : ℝ)) =
        (q : ℂ) * ∑ n₂ ∈ (Ico 1 M).filter (fun n₂ => (n₁ + n₂) % q = 0),
          ((u n₁ * u n₂ : ℝ) : ℂ) := by
    intro n₁ _
    rw [sum_comm]
    have hrow : ∀ n₂ ∈ Ico 1 M,
        ∑ b ∈ range q,
            ((u n₁ * u n₂ : ℝ) : ℂ) * ex (((n₁ + n₂ : ℕ) : ℝ) * (b : ℝ) / (q : ℝ)) =
          (q : ℂ) * (if (n₁ + n₂) % q = 0 then ((u n₁ * u n₂ : ℝ) : ℂ) else 0) := by
      intro n₂ _
      rw [← mul_sum, sum_ex_mul_div_mod_nat hq0 (n₁ + n₂)]
      by_cases h0 : (n₁ + n₂) % q = 0
      · rw [if_pos h0, if_pos h0, mul_comm]
      · rw [if_neg h0, if_neg h0, mul_zero, mul_zero]
    rw [sum_congr rfl hrow, ← mul_sum, ← sum_filter]
  rw [sum_congr rfl hinner, ← mul_sum]
  unfold targetModCollision
  change (1 / (M : ℂ)) *
      ((q : ℂ) * ∑ n₁ ∈ Ico 1 M,
        ∑ n₂ ∈ (Ico 1 M).filter (fun n₂ => (n₁ + n₂) % q = 0), ((u n₁ * u n₂ : ℝ) : ℂ)) =
    (((1 / (e : ℝ)) *
      ∑ n₁ ∈ Ico 1 M,
        ∑ n₂ ∈ (Ico 1 M).filter (fun n₂ => (n₁ + n₂) % q = 0), u n₁ * u n₂ : ℝ) : ℂ)
  rw [← heq_M]
  have hcancel : (1 / ((e * q : ℕ) : ℂ)) * (q : ℂ) = 1 / (e : ℂ) := by
    push_cast; field_simp [hec, hqc]
  rw [← mul_assoc, hcancel]
  push_cast
  rfl

private lemma targetModCollision_eq_goldbach_add_off {M q : ℕ} (_hM : 2 ≤ M)
    (hq_dvd : q ∣ M) (u : ℕ → ℝ) :
    targetModCollision M q u = targetGoldbachConv M u + targetOffModCollision M q u := by
  unfold targetModCollision targetGoldbachConv targetOffModCollision
  rw [← sum_add_distrib]
  refine sum_congr rfl fun n₁ hn₁ => ?_
  obtain ⟨h1_lo, h1_hi⟩ := mem_Ico.mp hn₁
  have hsp := (sum_filter_add_sum_filter_not
    ((Ico 1 M).filter (fun n₂ => (n₁ + n₂) % q = 0))
    (fun n₂ => n₁ + n₂ = M)
    (fun n₂ => u n₁ * u n₂)).symm
  rw [hsp]
  congr 1
  · have hsing :
        ((Ico 1 M).filter (fun n₂ => (n₁ + n₂) % q = 0)).filter (fun n₂ => n₁ + n₂ = M) =
          {M - n₁} := by
      ext n₂
      simp only [mem_filter, mem_Ico, mem_singleton]
      constructor
      · rintro ⟨⟨_, _⟩, hsum⟩
        omega
      · rintro rfl
        refine ⟨⟨⟨by omega, by omega⟩, ?_⟩, by omega⟩
        rw [show n₁ + (M - n₁) = M by omega]
        exact Nat.mod_eq_zero_of_dvd hq_dvd
    rw [hsing, sum_singleton]
  · rw [filter_filter]

private lemma targetOffModCollision_self_eq_zero {M : ℕ} (u : ℕ → ℝ) :
    targetOffModCollision M M u = 0 := by
  unfold targetOffModCollision
  refine sum_eq_zero fun n₁ hn₁ => ?_
  obtain ⟨h1_lo, h1_hi⟩ := mem_Ico.mp hn₁
  refine sum_eq_zero fun n₂ hn₂ => ?_
  obtain ⟨hn2_ico, hmod, hne⟩ := mem_filter.mp hn₂
  obtain ⟨h2_lo, h2_hi⟩ := mem_Ico.mp hn2_ico
  exfalso
  obtain ⟨k, hk⟩ := Nat.dvd_of_mod_eq_zero hmod
  have hk_ne0 : k ≠ 0 := by intro h0; subst h0; omega
  have hk_lt2 : k < 2 := by
    by_contra h2
    have hge : 2 * M ≤ M * k := by nlinarith
    omega
  have hk1 : k = 1 := by omega
  subst hk1
  omega

/-- **Universal Möbius-collision law for the top primitive layer (`M ≥ 2`):**
`(1 / M) ∑_{a < M, a.Coprime M} û_M(a)² = ∑_{e ∈ M.divisors} (μ(e) / e) C_M(M / e, u)`. -/
theorem top_primitive_targetCircle_eq_moebius_collision {M : ℕ} (hM : 2 ≤ M) (u : ℕ → ℝ) :
    (1 / (M : ℂ)) *
        ∑ a ∈ (range M).filter (·.Coprime M), targetCircleFourier M u a ^ 2 =
      ((∑ e ∈ M.divisors,
          (((moebius e : ℤ) : ℝ) / (e : ℝ)) * targetModCollision M (M / e) u : ℝ) : ℂ) := by
  have hM0 : 0 < M := by omega
  rw [sum_filter]
  have hdet : ∀ r ∈ range M,
      (if r.Coprime M then targetCircleFourier M u r ^ 2 else 0) =
        ∑ e ∈ (Nat.gcd r M).divisors,
          (((moebius e : ℤ) : ℂ) * targetCircleFourier M u r ^ 2) := by
    intro r _
    rw [← sum_mul]
    have hm := congrArg (fun x : ℝ => (x : ℂ))
      (GaloisForLFunctions.HTGeometry.sum_divisors_moebius_real (Nat.gcd r M))
    push_cast at hm
    rw [hm]
    by_cases hc : r.Coprime M
    · have hg1 : Nat.gcd r M = 1 := hc
      rw [if_pos hc, if_pos hg1, one_mul]
    · have hgne : Nat.gcd r M ≠ 1 := hc
      rw [if_neg hc, if_neg hgne, zero_mul]
  rw [sum_congr rfl hdet]
  have hmem : ∀ (r e : ℕ),
      r ∈ range M ∧ e ∈ (Nat.gcd r M).divisors ↔
        r ∈ (range M).filter (fun r => e ∣ r) ∧ e ∈ M.divisors := by
    intro r e
    constructor
    · rintro ⟨hr, he⟩
      have heg : e ∣ Nat.gcd r M := Nat.dvd_of_mem_divisors he
      exact ⟨mem_filter.mpr ⟨hr, dvd_trans heg (Nat.gcd_dvd_left r M)⟩,
        Nat.mem_divisors.mpr ⟨dvd_trans heg (Nat.gcd_dvd_right r M), hM0.ne'⟩⟩
    · rintro ⟨hrf, heM⟩
      obtain ⟨hr, her⟩ := mem_filter.mp hrf
      have he_dvd_M : e ∣ M := Nat.dvd_of_mem_divisors heM
      exact ⟨hr, Nat.mem_divisors.mpr
        ⟨Nat.dvd_gcd her he_dvd_M, (Nat.gcd_pos_of_pos_right r hM0).ne'⟩⟩
  rw [Finset.sum_comm' hmem, mul_sum]
  have hstep : ∀ e ∈ M.divisors,
      (1 / (M : ℂ)) *
          ∑ r ∈ (range M).filter (fun r => e ∣ r),
            (((moebius e : ℤ) : ℂ) * targetCircleFourier M u r ^ 2) =
        ((((((moebius e : ℤ) : ℝ) / (e : ℝ)) * targetModCollision M (M / e) u : ℝ)) : ℂ) := by
    intro e he
    rw [← mul_sum, ← mul_assoc, mul_comm (1 / (M : ℂ)) ((moebius e : ℤ) : ℂ), mul_assoc,
      subgrid_targetCircle_eq_div_mul_modCollision hM he u]
    push_cast
    ring
  rw [sum_congr rfl hstep]
  push_cast
  rfl

/-- **Exact proper-divisor target-circle truncation obstruction (`M ≥ 2`):**
summing `(1 / M) û_M(r)²` over all non-coprime frequencies `¬ r.Coprime M` (all proper divisor
layers `d ∣ M`, `d < M`) leaves `(1 - φ(M) / M) G_u(M) - ∑_{e ∈ M.divisors.erase 1} (μ(e) / e) C_M^{≠ M}(M / e, u)`,
which does not vanish when `G_u(M) = 0`. -/
theorem proper_divisor_targetCircle_eq_neg_offTarget_moebius_collision {M : ℕ} (hM : 2 ≤ M)
    (u : ℕ → ℝ) :
    (1 / (M : ℂ)) *
        ∑ r ∈ (range M).filter (fun r => ¬ r.Coprime M), targetCircleFourier M u r ^ 2 =
      ((((1 - (M.totient : ℝ) / (M : ℝ)) * targetGoldbachConv M u -
          ∑ e ∈ M.divisors.erase 1,
            (((moebius e : ℤ) : ℝ) / (e : ℝ)) * targetOffModCollision M (M / e) u : ℝ)) : ℂ) := by
  have hM0 : 0 < M := by omega
  have htot := targetCircle_goldbach_eq_unphased_mean_sq hM u
  have hsplit := sum_filter_add_sum_filter_not (range M) (fun r => r.Coprime M)
    (fun r => targetCircleFourier M u r ^ 2)
  rw [← hsplit, mul_add, top_primitive_targetCircle_eq_moebius_collision hM u] at htot
  have hmoeb_split :
      ∑ e ∈ M.divisors, (((moebius e : ℤ) : ℝ) / (e : ℝ)) * targetModCollision M (M / e) u =
        ((M.totient : ℝ) / (M : ℝ)) * targetGoldbachConv M u +
          ∑ e ∈ M.divisors.erase 1,
            (((moebius e : ℤ) : ℝ) / (e : ℝ)) * targetOffModCollision M (M / e) u := by
    have hterm : ∀ e ∈ M.divisors,
        (((moebius e : ℤ) : ℝ) / (e : ℝ)) * targetModCollision M (M / e) u =
          (((moebius e : ℤ) : ℝ) / (e : ℝ)) * targetGoldbachConv M u +
            (((moebius e : ℤ) : ℝ) / (e : ℝ)) * targetOffModCollision M (M / e) u := by
      intro e he
      have hq_dvd : (M / e) ∣ M := Nat.div_dvd_of_dvd (Nat.dvd_of_mem_divisors he)
      rw [targetModCollision_eq_goldbach_add_off hM hq_dvd u, mul_add]
    rw [sum_congr rfl hterm, sum_add_distrib, ← sum_mul,
      _root_.RHTower.Sieve.sum_moebius_div_divisors_eq_totient_div hM0]
    congr 1
    have h1_mem : (1 : ℕ) ∈ M.divisors := Nat.one_mem_divisors.mpr hM0.ne'
    rw [← add_sum_erase _ _ h1_mem, Nat.div_one, targetOffModCollision_self_eq_zero,
      mul_zero, zero_add]
  rw [hmoeb_split] at htot
  have hid : (((targetGoldbachConv M u : ℝ) : ℂ)) =
      (((((M.totient : ℝ) / (M : ℝ)) * targetGoldbachConv M u +
          ∑ e ∈ M.divisors.erase 1,
            (((moebius e : ℤ) : ℝ) / (e : ℝ)) * targetOffModCollision M (M / e) u : ℝ)) : ℂ) +
      ((((1 - (M.totient : ℝ) / (M : ℝ)) * targetGoldbachConv M u -
          ∑ e ∈ M.divisors.erase 1,
            (((moebius e : ℤ) : ℝ) / (e : ℝ)) * targetOffModCollision M (M / e) u : ℝ)) : ℂ) := by
    push_cast; ring
  linear_combination -htot + hid

/-! ## §3. Dyadic Haar-Collision Layer Difference and Prime-Supported Zero-Goldbach Positivity -/

/-- **Dyadic `2^m` primitive-layer Haar-collision difference (`2^m ∣ M`, `m ≥ 1`):**
at every dyadic divisor `2^m ∣ M`, the primitive `2^m`-layer equals
`C_M(2^m, u) - (1 / 2) C_M(2^{m - 1}, u)`. -/
theorem dyadic_primitive_layer_eq_haar_collision_diff {M m : ℕ} (hM : 2 ≤ M) (hm : 1 ≤ m)
    (hdvd : 2 ^ m ∣ M) (u : ℕ → ℝ) :
    (1 / (((2 ^ m : ℕ) : ℂ))) *
        ∑ a ∈ (range (2 ^ m)).filter (·.Coprime (2 ^ m)),
          (∑ n ∈ Ico 1 M, (u n : ℂ) * ex ((n : ℝ) * (a : ℝ) / (((2 ^ m : ℕ) : ℝ)))) ^ 2 =
      (((targetModCollision M (2 ^ m) u -
          (1 / 2 : ℝ) * targetModCollision M (2 ^ (m - 1)) u : ℝ)) : ℂ) := by
  have hM0 : 0 < M := by omega
  let e := M / 2 ^ m
  have h2m_pos : 0 < 2 ^ m := pow_pos (by omega) m
  have he_mul : e * 2 ^ m = M := Nat.div_mul_cancel hdvd
  have he0 : 0 < e := Nat.div_pos (Nat.le_of_dvd hM0 hdvd) h2m_pos
  have he_c : (e : ℂ) ≠ 0 := by exact_mod_cast he0.ne'
  have he_r : (e : ℝ) ≠ 0 := by exact_mod_cast he0.ne'
  have he_mem : e ∈ M.divisors := Nat.mem_divisors.mpr ⟨⟨2 ^ m, by rw [mul_comm]; exact he_mul.symm⟩, hM0.ne'⟩
  have h2e_dvd : (2 * e) ∣ M := by
    refine ⟨2 ^ (m - 1), ?_⟩
    calc
      M = e * 2 ^ m := he_mul.symm
      _ = e * (2 * 2 ^ (m - 1)) := by
          congr 1
          conv_lhs => rw [← Nat.sub_add_cancel hm, pow_succ']
      _ = (2 * e) * 2 ^ (m - 1) := by ring
  have h2e_mem : (2 * e) ∈ M.divisors := Nat.mem_divisors.mpr ⟨h2e_dvd, hM0.ne'⟩
  have hMq1 : M / e = 2 ^ m := by
    rw [← he_mul, Nat.mul_div_cancel_left _ he0]
  have hMq2 : M / (2 * e) = 2 ^ (m - 1) := by
    have hM2e : (2 * e) * 2 ^ (m - 1) = M := by
      calc
        (2 * e) * 2 ^ (m - 1) = e * (2 * 2 ^ (m - 1)) := by ring
        _ = e * 2 ^ m := by congr 1; rw [← pow_succ', Nat.sub_add_cancel hm]
        _ = M := he_mul
    rw [← hM2e, Nat.mul_div_cancel_left _ (by omega)]
  have hsub1 := subgrid_targetCircle_eq_div_mul_modCollision hM he_mem u
  have hsub2 := subgrid_targetCircle_eq_div_mul_modCollision hM h2e_mem u
  rw [hMq1] at hsub1
  rw [hMq2] at hsub2
  have hfull_2m :
      (1 / (((2 ^ m : ℕ) : ℂ))) *
          ∑ b ∈ range (2 ^ m),
            (∑ n ∈ Ico 1 M, (u n : ℂ) * ex ((n : ℝ) * (b : ℝ) / (((2 ^ m : ℕ) : ℝ)))) ^ 2 =
        ((targetModCollision M (2 ^ m) u : ℝ) : ℂ) := by
    have himg : (range M).filter (fun r => e ∣ r) = (range (2 ^ m)).image (fun b => e * b) := by
      ext r
      simp only [mem_filter, mem_range, mem_image]
      constructor
      · rintro ⟨hr_lt, b, rfl⟩
        refine ⟨b, ?_, rfl⟩
        rw [← he_mul] at hr_lt
        exact (Nat.mul_lt_mul_left he0).mp hr_lt
      · rintro ⟨b, hb_lt, rfl⟩
        exact ⟨by rw [← he_mul]; exact (Nat.mul_lt_mul_left he0).mpr hb_lt, ⟨b, rfl⟩⟩
    rw [himg, sum_image (fun b₁ _ b₂ _ h => Nat.eq_of_mul_eq_mul_left he0 h)] at hsub1
    have hfour : ∀ b ∈ range (2 ^ m),
        targetCircleFourier M u (e * b) =
          ∑ n ∈ Ico 1 M, (u n : ℂ) * ex ((n : ℝ) * (b : ℝ) / (((2 ^ m : ℕ) : ℝ))) := by
      intro b _
      unfold targetCircleFourier
      refine sum_congr rfl fun n _ => ?_
      congr 2
      rw [← he_mul]
      push_cast
      rw [← mul_assoc, mul_comm (n : ℝ) (e : ℝ), mul_assoc, mul_div_mul_left _ _ he_r]
    have hfour_sq : ∀ b ∈ range (2 ^ m),
        targetCircleFourier M u (e * b) ^ 2 =
          (∑ n ∈ Ico 1 M, (u n : ℂ) * ex ((n : ℝ) * (b : ℝ) / (((2 ^ m : ℕ) : ℝ)))) ^ 2 :=
      fun b hb => by rw [hfour b hb]
    rw [sum_congr rfl hfour_sq] at hsub1
    have hmul := congrArg (fun z : ℂ => (e : ℂ) * z) hsub1
    have h1 : (e : ℂ) * (1 / (M : ℂ)) = 1 / (((2 ^ m : ℕ) : ℂ)) := by
      rw [← he_mul]; push_cast; field_simp [he_c]
    have h2 : (e : ℂ) * (((1 / (e : ℝ)) * targetModCollision M (2 ^ m) u : ℝ) : ℂ) =
        ((targetModCollision M (2 ^ m) u : ℝ) : ℂ) := by
      push_cast; field_simp [he_c]
    rwa [← mul_assoc, h1, h2] at hmul
  have heven_2m :
      (1 / (((2 ^ m : ℕ) : ℂ))) *
          ∑ b ∈ (range (2 ^ m)).filter (fun b => ¬ b.Coprime (2 ^ m)),
            (∑ n ∈ Ico 1 M, (u n : ℂ) * ex ((n : ℝ) * (b : ℝ) / (((2 ^ m : ℕ) : ℝ)))) ^ 2 =
        ((((1 / 2 : ℝ) * targetModCollision M (2 ^ (m - 1)) u : ℝ)) : ℂ) := by
    have hnot_cop_iff : ∀ b : ℕ, ¬ b.Coprime (2 ^ m) ↔ 2 ∣ b := by
      intro b
      constructor
      · intro hnc
        by_contra hndvd
        have hcop2 : b.Coprime 2 := (Nat.Prime.coprime_iff_not_dvd Nat.prime_two).mpr hndvd |>.symm
        exact hnc (hcop2.pow_right m)
      · rintro ⟨c, rfl⟩ hcop
        have hdvd2 : 2 ∣ 2 ^ m := ⟨2 ^ (m - 1), by conv_lhs => rw [← Nat.sub_add_cancel hm, pow_succ']⟩
        have h21 : 2 ∣ Nat.gcd (2 * c) (2 ^ m) := Nat.dvd_gcd (dvd_mul_right 2 c) hdvd2
        rw [hcop.gcd_eq_one] at h21
        omega
    have h2pow_eq : 2 * 2 ^ (m - 1) = 2 ^ m := by
      rw [← pow_succ', Nat.sub_add_cancel hm]
    have himg2 :
        (range (2 ^ m)).filter (fun b => ¬ b.Coprime (2 ^ m)) =
          (range (2 ^ (m - 1))).image (fun c => 2 * c) := by
      ext b
      simp only [mem_filter, mem_range, mem_image, hnot_cop_iff b]
      constructor
      · rintro ⟨hb_lt, c, rfl⟩
        refine ⟨c, ?_, rfl⟩
        rw [← h2pow_eq] at hb_lt
        omega
      · rintro ⟨c, hc_lt, rfl⟩
        exact ⟨by rw [← h2pow_eq]; omega, ⟨c, rfl⟩⟩
    rw [himg2, sum_image (fun c₁ _ c₂ _ h => by omega)]
    have himg_M :
        (range M).filter (fun r => (2 * e) ∣ r) =
          (range (2 ^ (m - 1))).image (fun c => (2 * e) * c) := by
      ext r
      simp only [mem_filter, mem_range, mem_image]
      have hM2e : (2 * e) * 2 ^ (m - 1) = M := by
        calc
          (2 * e) * 2 ^ (m - 1) = e * (2 * 2 ^ (m - 1)) := by ring
          _ = e * 2 ^ m := by rw [h2pow_eq]
          _ = M := he_mul
      constructor
      · rintro ⟨hr_lt, c, rfl⟩
        refine ⟨c, ?_, rfl⟩
        rw [← hM2e] at hr_lt
        exact (Nat.mul_lt_mul_left (by omega : 0 < 2 * e)).mp hr_lt
      · rintro ⟨c, hc_lt, rfl⟩
        exact ⟨by rw [← hM2e]; exact (Nat.mul_lt_mul_left (by omega : 0 < 2 * e)).mpr hc_lt, ⟨c, rfl⟩⟩
    rw [himg_M, sum_image (fun c₁ _ c₂ _ h => Nat.eq_of_mul_eq_mul_left (by omega : 0 < 2 * e) h)]
      at hsub2
    have hfour2 : ∀ c ∈ range (2 ^ (m - 1)),
        targetCircleFourier M u ((2 * e) * c) ^ 2 =
          (∑ n ∈ Ico 1 M, (u n : ℂ) * ex ((n : ℝ) * ((2 * c : ℕ) : ℝ) / (((2 ^ m : ℕ) : ℝ)))) ^ 2 := by
      intro c _
      unfold targetCircleFourier
      congr 1
      refine sum_congr rfl fun n _ => ?_
      congr 2
      rw [← he_mul]
      push_cast
      have hrewrite :
          (n : ℝ) * (2 * (e : ℝ) * (c : ℝ)) / ((e : ℝ) * (2 : ℝ) ^ m) =
            (n : ℝ) * (2 * (c : ℝ)) / ((2 : ℝ) ^ m) := by
        rw [show (n : ℝ) * (2 * (e : ℝ) * (c : ℝ)) = (e : ℝ) * ((n : ℝ) * (2 * (c : ℝ))) by ring,
          mul_div_mul_left _ _ he_r]
      exact hrewrite
    rw [sum_congr rfl hfour2] at hsub2
    have hmul := congrArg (fun z : ℂ => (e : ℂ) * z) hsub2
    have h1 : (e : ℂ) * (1 / (M : ℂ)) = 1 / (((2 ^ m : ℕ) : ℂ)) := by
      rw [← he_mul]; push_cast; field_simp [he_c]
    have h2 : (e : ℂ) * (((1 / ((2 * e : ℕ) : ℝ)) * targetModCollision M (2 ^ (m - 1)) u : ℝ) : ℂ) =
        ((((1 / 2 : ℝ) * targetModCollision M (2 ^ (m - 1)) u : ℝ)) : ℂ) := by
      push_cast; field_simp [he_c]
    rwa [← mul_assoc, h1, h2] at hmul
  have hsplit := sum_filter_add_sum_filter_not (range (2 ^ m)) (fun a => a.Coprime (2 ^ m))
    (fun a => (∑ n ∈ Ico 1 M, (u n : ℂ) * ex ((n : ℝ) * (a : ℝ) / (((2 ^ m : ℕ) : ℝ)))) ^ 2)
  rw [← hsplit, mul_add, heven_2m] at hfull_2m
  have hid2 :
      ((targetModCollision M (2 ^ m) u : ℝ) : ℂ) =
        (((targetModCollision M (2 ^ m) u -
            (1 / 2 : ℝ) * targetModCollision M (2 ^ (m - 1)) u : ℝ)) : ℂ) +
          ((((1 / 2 : ℝ) * targetModCollision M (2 ^ (m - 1)) u : ℝ)) : ℂ) := by
    push_cast; ring
  linear_combination hfull_2m + hid2

/-- **Coprime prime-supported zero-Goldbach proper-divisor positivity obstruction:**
for every pair of distinct odd primes `p₁ < p₂` (`k = (p₁ + p₂) / 2`), the prime-supported weight
`u = (log p₁) 1_{p₁} + (log p₂) 1_{p₂}` is supported exclusively on odd primes coprime to `4 k`,
satisfies `targetGoldbachConv (4 k) u = 0`, yet has strictly positive `50%` even-subgrid
proper-divisor integral `(log p₁) (log p₂) > 0`. -/
theorem exists_coprime_prime_weight_zero_goldbach_pos_even_subgrid {p₁ p₂ : ℕ}
    (hp₁ : p₁.Prime) (hp₂ : p₂.Prime) (ho₁ : p₁ % 2 = 1) (ho₂ : p₂ % 2 = 1) (hlt : p₁ < p₂) :
    let k : ℕ := (p₁ + p₂) / 2
    let u : ℕ → ℝ := fun n => if n = p₁ ∨ n = p₂ then Real.log (n : ℝ) else 0
    (∀ n : ℕ, u n ≠ 0 → n.Prime ∧ n.Coprime (4 * k) ∧ n % 2 = 1) ∧
      targetGoldbachConv (4 * k) u = 0 ∧
      (1 / ((4 * k : ℕ) : ℂ)) *
          ∑ b ∈ range (2 * k), targetCircleFourier (4 * k) u (2 * b) ^ 2 =
        (((Real.log (p₁ : ℝ) * Real.log (p₂ : ℝ) : ℝ)) : ℂ) ∧
      0 < Real.log (p₁ : ℝ) * Real.log (p₂ : ℝ) := by
  intro k u
  have h2k : 2 * k = p₁ + p₂ := by dsimp only [k]; omega
  have h4k : 4 * k = 2 * (p₁ + p₂) := by omega
  have hk1 : 1 ≤ k := by
    have hp1_ge : 2 ≤ p₁ := hp₁.two_le
    omega
  have hp1_gt1 : 1 < p₁ := hp₁.one_lt
  have hp2_gt1 : 1 < p₂ := hp₂.one_lt
  have hu_even : ∀ j : ℕ, u (2 * j) = 0 := by
    intro j
    dsimp only [u]
    rw [if_neg]
    rintro (h1 | h2) <;> omega
  have hcop1 : p₁.Coprime (4 * k) := by
    rw [h4k]
    apply Nat.Coprime.mul_right
    · exact (Nat.Prime.coprime_iff_not_dvd hp₁).mpr (by omega)
    · rw [Nat.coprime_self_add_right]
      exact (Nat.coprime_primes hp₁ hp₂).mpr hlt.ne
  have hcop2 : p₂.Coprime (4 * k) := by
    rw [h4k]
    apply Nat.Coprime.mul_right
    · exact (Nat.Prime.coprime_iff_not_dvd hp₂).mpr (by omega)
    · rw [add_comm, Nat.coprime_self_add_right]
      exact (Nat.coprime_primes hp₂ hp₁).mpr hlt.ne'
  have hsupp : ∀ n : ℕ, u n ≠ 0 → n.Prime ∧ n.Coprime (4 * k) ∧ n % 2 = 1 := by
    intro n hun
    dsimp only [u] at hun
    by_cases h : n = p₁ ∨ n = p₂
    · rcases h with rfl | rfl
      · exact ⟨hp₁, hcop1, ho₁⟩
      · exact ⟨hp₂, hcop2, ho₂⟩
    · exfalso; exact hun (if_neg h)
  have hG4k : targetGoldbachConv (4 * k) u = 0 := by
    unfold targetGoldbachConv
    refine sum_eq_zero fun a _ => ?_
    dsimp only [u]
    by_cases ha_p : a = p₁ ∨ a = p₂
    · have hpartner_not : ¬ (4 * k - a = p₁ ∨ 4 * k - a = p₂) := by
        rcases ha_p with rfl | rfl <;> omega
      rw [if_neg hpartner_not, mul_zero]
    · rw [if_neg ha_p, zero_mul]
  have hupper : ∑ a ∈ Ioo (2 * k) (4 * k), u a * u (6 * k - a) = 0 := by
    refine sum_eq_zero fun a ha => ?_
    obtain ⟨ha_gt, _⟩ := mem_Ioo.mp ha
    dsimp only [u]
    have hnot : ¬ (a = p₁ ∨ a = p₂) := by omega
    rw [if_neg hnot, zero_mul]
  have hG2k : targetGoldbachConv (2 * k) u = 2 * (Real.log (p₁ : ℝ) * Real.log (p₂ : ℝ)) := by
    unfold targetGoldbachConv
    have hterm : ∀ a ∈ Ico 1 (2 * k),
        u a * u (2 * k - a) =
          if a = p₁ ∨ a = p₂ then Real.log (p₁ : ℝ) * Real.log (p₂ : ℝ) else 0 := by
      intro a _
      by_cases ha1 : a = p₁
      · subst ha1
        rw [if_pos (Or.inl rfl)]
        have hsub : 2 * k - p₁ = p₂ := by omega
        rw [hsub]
        dsimp only [u]
        rw [if_pos (Or.inl rfl), if_pos (Or.inr rfl)]
      · by_cases ha2 : a = p₂
        · subst ha2
          rw [if_pos (Or.inr rfl)]
          have hsub : 2 * k - p₂ = p₁ := by omega
          rw [hsub]
          dsimp only [u]
          rw [if_pos (Or.inr rfl), if_pos (Or.inl rfl), mul_comm]
        · rw [if_neg (by tauto)]
          dsimp only [u]
          rw [if_neg (by tauto), zero_mul]
    rw [sum_congr rfl hterm, ← sum_filter]
    have hpair_set :
        (Ico 1 (2 * k)).filter (fun a => a = p₁ ∨ a = p₂) = {p₁, p₂} := by
      ext a
      simp only [mem_filter, mem_Ico, mem_insert, mem_singleton]
      constructor
      · exact fun ⟨_, h⟩ => h
      · rintro (rfl | rfl)
        · exact ⟨⟨by omega, by omega⟩, Or.inl rfl⟩
        · exact ⟨⟨by omega, by omega⟩, Or.inr rfl⟩
    rw [hpair_set, sum_pair hlt.ne]
    ring
  have heven_split := (targetCircle_even_odd_subgrid_mod_four_split hk1 hu_even).1
  rw [hG2k, hG4k, hupper] at heven_split
  have heven_eq :
      (1 / ((4 * k : ℕ) : ℂ)) * ∑ b ∈ range (2 * k), targetCircleFourier (4 * k) u (2 * b) ^ 2 =
        (((Real.log (p₁ : ℝ) * Real.log (p₂ : ℝ) : ℝ)) : ℂ) := by
    rw [heven_split]
    push_cast
    ring
  have hlog_pos : 0 < Real.log (p₁ : ℝ) * Real.log (p₂ : ℝ) :=
    mul_pos (Real.log_pos (by exact_mod_cast hp1_gt1))
      (Real.log_pos (by exact_mod_cast hp2_gt1))
  exact ⟨hsupp, hG4k, heven_eq, hlog_pos⟩

#print axioms phaseCoeff_one_changeLevel_eq_zero_of_not_coprime
#print axioms phaseCoeff_one_changeLevel_eq_of_coprime
#print axioms norm_sq_phaseCoeff_one_changeLevel_eq
#print axioms targetCircle_eq_sum_divisors_primitive_layers
#print axioms targetCircle_coprime_eq_sum_divisors_gauss_character_deficit
#print axioms subgrid_targetCircle_eq_div_mul_modCollision
#print axioms top_primitive_targetCircle_eq_moebius_collision
#print axioms proper_divisor_targetCircle_eq_neg_offTarget_moebius_collision
#print axioms dyadic_primitive_layer_eq_haar_collision_diff
#print axioms exists_coprime_prime_weight_zero_goldbach_pos_even_subgrid

end
end GaloisForLFunctions.Goldbach.OddCharacters
