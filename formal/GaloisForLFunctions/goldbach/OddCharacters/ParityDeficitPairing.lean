import GaloisForLFunctions.goldbach.PrimePairCharacterMoment

/-!
# Principal-isolated parity balance and odd-multiplier zero-diagonal pairing

Combining character Parseval on `(ZMod (N + 2))ˣ` with the odd-character reflection identity
eliminates the `O(N φ(N) log N)` diagonal from the main term of `coprimePrimePairWeight (N + 2)` in
favor of the strictly nonnegative principal square `(∑_u w(u))²` plus the nonprincipal even–odd
second-moment balance:

`φ(N + 2) G_cop(N + 2) = (∑_u w(u))² + ∑_{χ even, χ ≠ 1} ‖S(χ)‖² - ∑_{χ odd} ‖S(χ)‖²`.

For any odd character `ψ₀ mod (N + 2)` (which exists whenever `N + 2 ≥ 3`), multiplication
`χ ↦ ψ₀ * χ` bijects even characters onto odd characters sending `1 ↦ ψ₀`, decomposing the
nonprincipal balance into paired differences `‖S(χ)‖² - ‖S(ψ₀ * χ)‖²` whose diagonal (`u = v`)
vanishes identically term-by-term.
-/

namespace GaloisForLFunctions.Goldbach.OddCharacters

open Finset
open GaloisForLFunctions.Goldbach
open scoped BigOperators Classical

noncomputable section
set_option autoImplicit false

/-- Nonprincipal even Dirichlet character predicate: `χ(-1) = 1` and `χ ≠ 1`. -/
def IsNonprincipalEven {M : ℕ} (χ : DirichletCharacter ℂ M) : Prop :=
  χ.Even ∧ χ ≠ 1

local instance (M : ℕ) : DecidablePred (fun χ : DirichletCharacter ℂ M => χ.Odd) :=
  fun _ => Classical.propDecidable _

local instance (M : ℕ) : DecidablePred (fun χ : DirichletCharacter ℂ M => χ.Even) :=
  fun _ => Classical.propDecidable _

local instance (M : ℕ) : DecidablePred (fun χ : DirichletCharacter ℂ M => ¬ χ.Even) :=
  fun _ => Classical.propDecidable _

local instance (M : ℕ) : DecidablePred (@IsNonprincipalEven M) :=
  fun _ => Classical.propDecidable _

/-- The principal Dirichlet character modulo `N + 1` is even. -/
theorem principal_even (N : ℕ) : (1 : DirichletCharacter ℂ (N + 1)).Even := by
  change (1 : DirichletCharacter ℂ (N + 1)) (-1) = 1
  exact MulChar.one_apply isUnit_one.neg

/-- At the principal character, `unitCharacterSum` is the unweighted sum over reduced residues. -/
theorem unitCharacterSum_one (N : ℕ) (w : (ZMod (N + 1))ˣ → ℂ) :
    unitCharacterSum N w 1 = ∑ u : (ZMod (N + 1))ˣ, w u := by
  unfold unitCharacterSum
  refine sum_congr rfl fun u _ => ?_
  rw [MulChar.one_apply u.isUnit, mul_one]

/-- Squared norm of `unitCharacterSum` at the principal character for a real profile. -/
theorem norm_sq_unitCharacterSum_one_real (N : ℕ) (w : (ZMod (N + 1))ˣ → ℝ) :
    ‖unitCharacterSum N (fun u => (w u : ℂ)) 1‖ ^ 2 = (∑ u : (ZMod (N + 1))ˣ, w u) ^ 2 := by
  rw [unitCharacterSum_one, ← Complex.ofReal_sum, Complex.norm_real, Real.norm_eq_abs, sq_abs]

/-- Partition of the full Dirichlet character Parseval sum into even and odd characters. -/
theorem sum_norm_sq_even_add_odd_unitCharacterSum (N : ℕ) (w : (ZMod (N + 1))ˣ → ℂ) :
    (∑ χ : DirichletCharacter ℂ (N + 1) with χ.Even, ‖unitCharacterSum N w χ‖ ^ 2) +
      (∑ χ : DirichletCharacter ℂ (N + 1) with χ.Odd, ‖unitCharacterSum N w χ‖ ^ 2) =
    ((N + 1).totient : ℝ) * ∑ u : (ZMod (N + 1))ˣ, ‖w u‖ ^ 2 := by
  rw [← sum_norm_sq_unitCharacterSum N w]
  have hnot_eq :
      (univ.filter fun χ : DirichletCharacter ℂ (N + 1) => ¬ χ.Even) =
        univ.filter fun χ : DirichletCharacter ℂ (N + 1) => χ.Odd := by
    ext χ
    simp only [mem_filter, mem_univ, true_and]
    rcases χ.even_or_odd with h | h
    · exact ⟨fun hn => False.elim (hn h), fun ho => absurd ho h.not_odd⟩
    · exact ⟨fun _ => h, fun _ he => absurd h he.not_odd⟩
  have hpart := sum_filter_add_sum_filter_not
    (univ : Finset (DirichletCharacter ℂ (N + 1)))
    (fun χ : DirichletCharacter ℂ (N + 1) => χ.Even)
    (fun χ => ‖unitCharacterSum N w χ‖ ^ 2)
  rwa [hnot_eq] at hpart

/-- Exact parity-difference identity: the even minus odd character second moment equals `φ(N + 1)`
times the reflected unit correlation. -/
theorem sum_norm_sq_even_sub_odd_unitCharacterSum (N : ℕ) (w : (ZMod (N + 1))ˣ → ℝ) :
    (∑ χ : DirichletCharacter ℂ (N + 1) with χ.Even,
        ‖unitCharacterSum N (fun u => (w u : ℂ)) χ‖ ^ 2) -
      (∑ χ : DirichletCharacter ℂ (N + 1) with χ.Odd,
        ‖unitCharacterSum N (fun u => (w u : ℂ)) χ‖ ^ 2) =
    ((N + 1).totient : ℝ) * ∑ u : (ZMod (N + 1))ˣ, w (-u) * w u := by
  have hadd := sum_norm_sq_even_add_odd_unitCharacterSum N (fun u => (w u : ℂ))
  simp only [Complex.norm_real, Real.norm_eq_abs, sq_abs] at hadd
  have hodd := twice_sum_odd_norm_sq_unitCharacterSum N w
  linear_combination hadd - hodd

/-- Splitting the even-character second moment into the principal character `χ = 1` and
nonprincipal even characters. -/
theorem sum_norm_sq_even_eq_principal_add_nonprincipal (N : ℕ) (w : (ZMod (N + 1))ˣ → ℝ) :
    (∑ χ : DirichletCharacter ℂ (N + 1) with χ.Even,
        ‖unitCharacterSum N (fun u => (w u : ℂ)) χ‖ ^ 2) =
      (∑ u : (ZMod (N + 1))ˣ, w u) ^ 2 +
        ∑ χ : DirichletCharacter ℂ (N + 1) with IsNonprincipalEven χ,
          ‖unitCharacterSum N (fun u => (w u : ℂ)) χ‖ ^ 2 := by
  letI : DecidableEq (DirichletCharacter ℂ (N + 1)) := Classical.decEq _
  have hmem1 : (1 : DirichletCharacter ℂ (N + 1)) ∈
      univ.filter (fun χ : DirichletCharacter ℂ (N + 1) => χ.Even) :=
    mem_filter.mpr ⟨mem_univ _, principal_even N⟩
  rw [← add_sum_erase _ _ hmem1, norm_sq_unitCharacterSum_one_real]
  congr 1
  refine sum_congr ?_ fun _ _ => rfl
  ext χ
  simp only [mem_erase, mem_filter, mem_univ, true_and, IsNonprincipalEven]
  exact and_comm

/-- **Principal-isolated parity-balance identity for `coprimePrimePairWeight (N + 2)`.** -/
theorem coprimePrimePairWeight_principal_parity_identity (N : ℕ) :
    ((N + 2).totient : ℝ) * coprimePrimePairWeight (N + 2) =
      (∑ u : (ZMod (N + 2))ˣ, primeLogWeight (u : ZMod (N + 2)).val) ^ 2 +
        (∑ χ : DirichletCharacter ℂ (N + 2) with IsNonprincipalEven χ,
          ‖unitCharacterSum (N + 1)
            (fun u => (primeLogWeight (u : ZMod (N + 2)).val : ℂ)) χ‖ ^ 2) -
        (∑ χ : DirichletCharacter ℂ (N + 2) with χ.Odd,
          ‖unitCharacterSum (N + 1)
            (fun u => (primeLogWeight (u : ZMod (N + 2)).val : ℂ)) χ‖ ^ 2) := by
  have hdiff := sum_norm_sq_even_sub_odd_unitCharacterSum (N + 1)
    (fun u => primeLogWeight (u : ZMod (N + 2)).val)
  rw [sum_norm_sq_even_eq_principal_add_nonprincipal,
    ← coprimePrimePairWeight_eq_unit_correlation N] at hdiff
  exact hdiff.symm

/-- Distinct prime pairs summing to `N + 2` exist if and only if the odd-minus-nonprincipal-even
character second-moment excess is strictly smaller than `(∑_u primeLogWeight u)²`. -/
theorem distinct_prime_pair_iff_nonprincipal_parity_deficit (N : ℕ) :
    (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ q ∧ p + q = N + 2) ↔
      (∑ χ : DirichletCharacter ℂ (N + 2) with χ.Odd,
          ‖unitCharacterSum (N + 1)
            (fun u => (primeLogWeight (u : ZMod (N + 2)).val : ℂ)) χ‖ ^ 2) -
        (∑ χ : DirichletCharacter ℂ (N + 2) with IsNonprincipalEven χ,
          ‖unitCharacterSum (N + 1)
            (fun u => (primeLogWeight (u : ZMod (N + 2)).val : ℂ)) χ‖ ^ 2) <
        (∑ u : (ZMod (N + 2))ˣ, primeLogWeight (u : ZMod (N + 2)).val) ^ 2 := by
  rw [← coprimePrimePairWeight_pos_iff]
  have ht : 0 < ((N + 2).totient : ℝ) := by
    exact_mod_cast Nat.totient_pos.mpr (by omega : 0 < N + 2)
  have hid := coprimePrimePairWeight_principal_parity_identity N
  constructor
  · intro hpos
    have hm := mul_pos ht hpos
    linarith only [hid, hm]
  · intro hlt
    apply (mul_pos_iff_of_pos_left ht).mp
    linarith only [hid, hlt]

/-- Every modulus `N + 3 ≥ 3` admits at least one odd Dirichlet character. -/
theorem exists_odd_dirichletCharacter (N : ℕ) :
    ∃ ψ₀ : DirichletCharacter ℂ (N + 3), ψ₀.Odd := by
  letI : Fact (1 < N + 3) := ⟨by omega⟩
  have hne : -(1 : (ZMod (N + 3))ˣ) ≠ 1 := by
    intro he
    have hs := unit_val_add_neg_val (N + 1) (1 : (ZMod (N + 3))ˣ)
    rw [he] at hs
    simp only [Units.val_one, ZMod.val_one] at hs
    omega
  have h := twice_sum_odd_unitCharacter_mul_star (N + 2) 1 1
  rw [if_pos rfl, if_neg hne, sub_zero] at h
  have htot_ne : ((N + 3).totient : ℂ) ≠ 0 := by
    exact_mod_cast (Nat.totient_pos.mpr (by omega : 0 < N + 3)).ne'
  have hnonempty : (univ.filter fun χ : DirichletCharacter ℂ (N + 3) => χ.Odd).Nonempty := by
    by_contra hempty
    rw [not_nonempty_iff_eq_empty.mp hempty, sum_empty, mul_zero] at h
    exact htot_ne h.symm
  obtain ⟨ψ₀, hψ₀⟩ := hnonempty
  exact ⟨ψ₀, (mem_filter.mp hψ₀).2⟩

private lemma mul_inv_self_char {M : ℕ} (ψ : DirichletCharacter ℂ M) :
    ψ * ψ⁻¹ = 1 := by
  rw [mul_comm, MulChar.inv_mul]

private lemma inv_odd_of_odd {M : ℕ} {ψ : DirichletCharacter ℂ (M + 1)} (hψ : ψ.Odd) :
    ψ⁻¹.Odd := by
  change ψ⁻¹ (-1) = -1
  have h1 : (ψ * ψ⁻¹) (-1) = 1 := by
    rw [mul_inv_self_char]
    exact principal_even M
  rw [MulChar.mul_apply, hψ] at h1
  linear_combination -h1

/-- Right-multiplying by a fixed odd character `ψ₀` bijects even characters onto odd characters
and isolates `1 ↦ ψ₀` together with the nonprincipal paired differences. -/
theorem sum_odd_eq_odd_twist_of_even {N : ℕ} {ψ₀ : DirichletCharacter ℂ (N + 1)}
    (hψ₀ : ψ₀.Odd) (F : DirichletCharacter ℂ (N + 1) → ℝ) :
    (∑ χ : DirichletCharacter ℂ (N + 1) with χ.Odd, F χ) =
      F ψ₀ +
        ∑ χ : DirichletCharacter ℂ (N + 1) with IsNonprincipalEven χ,
          F (ψ₀ * χ) := by
  letI : DecidableEq (DirichletCharacter ℂ (N + 1)) := Classical.decEq _
  have hbij :
      (∑ χ : DirichletCharacter ℂ (N + 1) with χ.Odd, F χ) =
        ∑ χ : DirichletCharacter ℂ (N + 1) with χ.Even, F (ψ₀ * χ) := by
    symm
    refine sum_bij (fun χ _ => ψ₀ * χ) ?_ ?_ ?_ ?_
    · intro χ hχ
      rw [mem_filter] at hχ ⊢
      refine ⟨mem_univ _, ?_⟩
      change (ψ₀ * χ) (-1) = -1
      rw [MulChar.mul_apply, hψ₀, hχ.2, mul_one]
    · intro χ₁ _ χ₂ _ heq
      calc
        χ₁ = 1 * χ₁ := (MulChar.one_mul χ₁).symm
        _ = (ψ₀⁻¹ * ψ₀) * χ₁ := by rw [MulChar.inv_mul]
        _ = ψ₀⁻¹ * (ψ₀ * χ₁) := mul_assoc _ _ _
        _ = ψ₀⁻¹ * (ψ₀ * χ₂) := by rw [heq]
        _ = (ψ₀⁻¹ * ψ₀) * χ₂ := (mul_assoc _ _ _).symm
        _ = 1 * χ₂ := by rw [MulChar.inv_mul]
        _ = χ₂ := MulChar.one_mul χ₂
    · intro η hη
      have hη_odd : η.Odd := (mem_filter.mp hη).2
      refine ⟨ψ₀⁻¹ * η, ?_, ?_⟩
      · refine mem_filter.mpr ⟨mem_univ _, ?_⟩
        change (ψ₀⁻¹ * η) (-1) = 1
        have hinv_odd : ψ₀⁻¹ (-1) = -1 := inv_odd_of_odd hψ₀
        rw [MulChar.mul_apply, hinv_odd, hη_odd]
        ring
      · rw [← mul_assoc, mul_inv_self_char, MulChar.one_mul]
    · intro _ _; rfl
  rw [hbij]
  have hmem1 : (1 : DirichletCharacter ℂ (N + 1)) ∈
      univ.filter (fun χ : DirichletCharacter ℂ (N + 1) => χ.Even) :=
    mem_filter.mpr ⟨mem_univ _, principal_even N⟩
  rw [← add_sum_erase _ _ hmem1, MulChar.mul_one]
  congr 1
  refine sum_congr ?_ fun _ _ => rfl
  ext χ
  simp only [mem_erase, mem_filter, mem_univ, true_and, IsNonprincipalEven]
  exact and_comm

/-- **Odd-multiplier pairing identity for `coprimePrimePairWeight (N + 2)`.** -/
theorem coprimePrimePairWeight_odd_multiplier_pairing (N : ℕ)
    {ψ₀ : DirichletCharacter ℂ (N + 2)} (hψ₀ : ψ₀.Odd) :
    ((N + 2).totient : ℝ) * coprimePrimePairWeight (N + 2) =
      ((∑ u : (ZMod (N + 2))ˣ, primeLogWeight (u : ZMod (N + 2)).val) ^ 2 -
          ‖unitCharacterSum (N + 1)
            (fun u => (primeLogWeight (u : ZMod (N + 2)).val : ℂ)) ψ₀‖ ^ 2) +
        ∑ χ : DirichletCharacter ℂ (N + 2) with IsNonprincipalEven χ,
          (‖unitCharacterSum (N + 1)
              (fun u => (primeLogWeight (u : ZMod (N + 2)).val : ℂ)) χ‖ ^ 2 -
            ‖unitCharacterSum (N + 1)
              (fun u => (primeLogWeight (u : ZMod (N + 2)).val : ℂ)) (ψ₀ * χ)‖ ^ 2) := by
  rw [coprimePrimePairWeight_principal_parity_identity N,
    sum_odd_eq_odd_twist_of_even (N := N + 1) hψ₀
      (fun χ => ‖unitCharacterSum (N + 1)
        (fun u => (primeLogWeight (u : ZMod (N + 2)).val : ℂ)) χ‖ ^ 2),
    sum_sub_distrib]
  ring

/-- **Termwise diagonal cancellation under character twist.** For any character `ψ₀` and any
complex reduced-residue profile `w`, `‖S(χ)‖² - ‖S(ψ₀ * χ)‖²` receives zero contribution from
the diagonal `v = u`. -/
theorem unitCharacterSum_norm_sq_sub_twist_eq_offDiag (N : ℕ)
    (w : (ZMod (N + 1))ˣ → ℂ) (ψ₀ χ : DirichletCharacter ℂ (N + 1)) :
    ((‖unitCharacterSum N w χ‖ ^ 2 - ‖unitCharacterSum N w (ψ₀ * χ)‖ ^ 2 : ℝ) : ℂ) =
      ∑ u : (ZMod (N + 1))ˣ, ∑ v ∈ (univ : Finset (ZMod (N + 1))ˣ).erase u,
        w u * star (w v) * (1 - ψ₀ u * star (ψ₀ v)) * (χ u * star (χ v)) := by
  have hnorm_sq : ∀ z : ℂ, ((‖z‖ ^ 2 : ℝ) : ℂ) = z * star z := fun z => by
    change _ = z * (starRingEnd ℂ) z
    rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]
  rw [Complex.ofReal_sub, hnorm_sq, hnorm_sq]
  unfold unitCharacterSum
  rw [star_sum, star_sum, sum_mul_sum, sum_mul_sum, ← sum_sub_distrib]
  refine sum_congr rfl fun u _ => ?_
  rw [← sum_sub_distrib, ← add_sum_erase (univ : Finset (ZMod (N + 1))ˣ) _ (mem_univ u)]
  have hpsi_unit : ψ₀ u * star (ψ₀ u) = 1 := by
    rw [MulChar.star_apply', MulChar.inv_apply, Ring.inverse_unit,
      ← map_mul ψ₀ (u : ZMod (N + 1)) (↑u⁻¹ : ZMod (N + 1))]
    rw [Units.mul_inv u, ψ₀.map_one]
  have hdiag :
      w u * χ u * star (w u * χ u) -
        w u * (ψ₀ * χ) u * star (w u * (ψ₀ * χ) u) = 0 := by
    rw [MulChar.mul_apply, star_mul, star_mul, star_mul]
    calc
      _ = w u * star (w u) * (1 - ψ₀ u * star (ψ₀ u)) * (χ u * star (χ u)) := by ring
      _ = 0 := by rw [hpsi_unit, sub_self, mul_zero, zero_mul]
  rw [hdiag, zero_add]
  refine sum_congr rfl fun v _ => ?_
  rw [MulChar.mul_apply, MulChar.mul_apply, star_mul, star_mul, star_mul]
  ring

end

end GaloisForLFunctions.Goldbach.OddCharacters

#print axioms GaloisForLFunctions.Goldbach.OddCharacters.coprimePrimePairWeight_principal_parity_identity
#print axioms GaloisForLFunctions.Goldbach.OddCharacters.distinct_prime_pair_iff_nonprincipal_parity_deficit
#print axioms GaloisForLFunctions.Goldbach.OddCharacters.exists_odd_dirichletCharacter
#print axioms GaloisForLFunctions.Goldbach.OddCharacters.coprimePrimePairWeight_odd_multiplier_pairing
#print axioms GaloisForLFunctions.Goldbach.OddCharacters.unitCharacterSum_norm_sq_sub_twist_eq_offDiag
