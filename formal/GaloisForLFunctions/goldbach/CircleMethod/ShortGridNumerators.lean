import GaloisForLFunctions.goldbach.CircleMethod.ShortGridCharacters
import GaloisForLFunctions.goldbach.OddCharacterProjection

/-!
# Averaging rational prime-sum errors over numerators

Subtract uniform mass on the units before taking either transform.
Multiplicative Parseval bounds the energy of this residue profile by
one squared character error. Additive Parseval then costs only `q`
for the whole family of numerators of denominator `q`.
-/

namespace GaloisForLFunctions.Goldbach.CircleMethod.ShortGrid

open Filter Finset ArithmeticFunction
open GaloisForLFunctions.LogarithmicChowla GaloisForLFunctions.PrimeExponentialSums
open Intervals
open scoped Classical

noncomputable section
set_option autoImplicit false

/-- Reduced numerators, including zero for the denominator one. -/
def nums (q : ℕ) : Finset ℕ := (range q).filter (·.Coprime q)

theorem card_nums (q : ℕ) : (nums q).card = q.totient := by
  rw [nums, Nat.totient_eq_card_coprime]
  congr 1
  ext a
  simp only [mem_filter]
  rw [Nat.coprime_comm]

theorem sum_centers {α : Type*} [AddCommMonoid α] (Q : ℕ) (F : ℕ × ℕ → α) :
    ∑ c ∈ fareyCenters Q, F c = ∑ q ∈ Icc 1 Q, ∑ a ∈ nums q, F (q, a) := by
  rw [fareyCenters, sum_filter, sum_product]
  refine sum_congr rfl fun q hq => ?_
  have hs : (range (Q + 1)).filter (fun a => a < q ∧ a.Coprime q) = nums q := by
    have := (mem_Icc.mp hq).2
    ext a
    simp only [nums, mem_filter, mem_range]
    exact ⟨fun h => h.2, fun h => ⟨by omega, h⟩⟩
  rw [← hs, sum_filter]

section Residues

variable {q : ℕ} [NeZero q]

private def profile (A B : ℕ) (x : ZMod q) : ℂ :=
  (∑ p ∈ (Ioc A B).filter Nat.Prime, if (p : ZMod q) = x then (Real.log p : ℂ) else 0) -
    ((B - A : ℕ) : ℂ) / (q.totient : ℂ) * (1 : DirichletCharacter ℂ q) x

private theorem profile_sum (A B : ℕ) (f : ZMod q → ℂ) :
    ∑ x, profile A B x * f x =
      (∑ p ∈ (Ioc A B).filter Nat.Prime, (Real.log p : ℂ) * f p) -
        ((B - A : ℕ) : ℂ) / (q.totient : ℂ) *
          ∑ x, (1 : DirichletCharacter ℂ q) x * f x := by
  simp only [profile, sub_mul, sum_sub_distrib, sum_mul, mul_assoc, ← mul_sum]
  congr 1
  rw [sum_comm]
  simp only [ite_mul, zero_mul, sum_ite_eq, mem_univ, if_true]

private theorem profile_vanish {A B : ℕ} (ha : q ≤ A) {x : ZMod q} (hx : ¬IsUnit x) :
    profile A B x = 0 := by
  rw [profile, MulChar.map_nonunit _ hx, mul_zero, sub_zero]
  refine sum_eq_zero fun p hp => if_neg fun e => hx ?_
  exact e ▸ prime_unit (Nat.pos_of_ne_zero (NeZero.ne q)) ha hp

private theorem restrict_units {α : Type*} [AddCommMonoid α] (f : ZMod q → α)
    (hf : ∀ x, ¬IsUnit x → f x = 0) :
    ∑ u : (ZMod q)ˣ, f u = ∑ x, f x := by
  have hmap : (univ : Finset (ZMod q)).filter IsUnit =
      univ.map ⟨((↑) : (ZMod q)ˣ → ZMod q), Units.val_injective⟩ := by
    ext x
    simp [IsUnit]
  rw [← sum_subset (filter_subset IsUnit (univ : Finset (ZMod q))) (f := f), hmap, sum_map]
  · rfl
  · exact fun x hx hn => hf x (fun hu => hn (mem_filter.mpr ⟨hx, hu⟩))

private theorem profile_character (A B : ℕ) (χ : DirichletCharacter ℂ q) :
    ∑ x : ZMod q, profile A B x * χ x =
      (∑ p ∈ (Ioc A B).filter Nat.Prime, (Real.log p : ℂ) * χ p) -
        (if χ = 1 then ((B - A : ℕ) : ℂ) else 0) := by
  rw [profile_sum]
  have he (x : ZMod q) : (1 : DirichletCharacter ℂ q) x * χ x = χ x := by
    change ((1 : DirichletCharacter ℂ q) * χ) x = _
    rw [one_mul]
  simp only [he]
  by_cases hχ : χ = 1
  · have hφ : (q.totient : ℂ) ≠ 0 := by
      exact_mod_cast (Nat.totient_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne q))).ne'
    rw [if_pos hχ, hχ, MulChar.sum_one_eq_card_units, ZMod.card_units_eq_totient,
      div_mul_cancel₀ _ hφ]
  · rw [if_neg hχ, MulChar.sum_eq_zero_of_ne_one hχ, mul_zero]

private theorem card_characters (q : ℕ) [NeZero q] :
    Fintype.card (DirichletCharacter ℂ q) = q.totient := by
  have h := DirichletCharacter.sum_characters_eq ℂ (1 : ZMod q)
  simp only [map_one, sum_const, card_univ, nsmul_eq_mul, mul_one, if_true] at h
  exact_mod_cast h

private theorem eventually_profile :
    ∀ᶠ X : ℕ in atTop, ∀ {n A B : ℕ}, n + 1 ≤ A → 4294967296 ≤ A → A ≤ B → B < X →
      ∑ x : ZMod (n + 1), ‖profile A B x‖ ^ 2 ≤ err X ^ 2 := by
  filter_upwards [eventually_character_error] with X hX
  intro n A B hn ha hab hb
  let w := fun u : (ZMod (n + 1))ˣ => profile A B u.val
  have hw (χ : DirichletCharacter ℂ (n + 1)) :
      ‖unitCharacterSum n w χ‖ ≤ err X := by
    have hzero (x : ZMod (n + 1)) (hx : ¬IsUnit x) : profile A B x * χ x = 0 := by
      rw [profile_vanish hn hx, zero_mul]
    unfold unitCharacterSum w
    rw [restrict_units (fun x => profile A B x * χ x) hzero, profile_character]
    exact hX hn ha hab hb χ
  have he : ∑ u, ‖w u‖ ^ 2 = ∑ x : ZMod (n + 1), ‖profile A B x‖ ^ 2 :=
    restrict_units (fun x => ‖profile A B x‖ ^ 2) (fun x hx => by simp [profile_vanish hn hx])
  have hφ : (0 : ℝ) < (n + 1).totient :=
    Nat.cast_pos.mpr (Nat.totient_pos.mpr (Nat.succ_pos _))
  apply le_of_mul_le_mul_left _ hφ
  rw [← he, ← sum_norm_sq_unitCharacterSum]
  calc
    _ ≤ ∑ _χ : DirichletCharacter ℂ (n + 1), err X ^ 2 :=
      sum_le_sum fun χ _ => pow_le_pow_left₀ (norm_nonneg _) (hw χ) _
    _ = _ := by rw [sum_const, card_univ, card_characters, nsmul_eq_mul]

private theorem sum_zmod {α : Type*} [AddCommMonoid α] (f : ZMod q → α) :
    ∑ x, f x = ∑ n ∈ range q, f n := by
  refine sum_bij (fun x _ => x.val) (fun x _ => mem_range.mpr (ZMod.val_lt x)) ?_ ?_ ?_
  · intro x _ y _ he
    rw [← ZMod.natCast_zmod_val x, he, ZMod.natCast_zmod_val]
  · exact fun n hn => ⟨n, mem_univ _, ZMod.val_natCast_of_lt (mem_range.mp hn)⟩
  · intro x _
    rw [ZMod.natCast_zmod_val]

private theorem additive_energy (w : ZMod q → ℂ) :
    ∑ a ∈ range q, ‖∑ x, w x * addPhase (a : ZMod q) x‖ ^ 2 =
      (q : ℝ) * ∑ x, ‖w x‖ ^ 2 := by
  have he (a : ℕ) : ∑ x, w x * addPhase (a : ZMod q) x =
      ∑ x ∈ range q, w x * ex ((x : ℝ) * a / q) := by
    rw [sum_zmod]
    exact sum_congr rfl fun x _ => by rw [addPhase_natCast, mul_comm (a : ℝ)]
  simp only [he, ← Complex.normSq_eq_norm_sq]
  rw [sum_normSq_eq (Nat.pos_of_ne_zero (NeZero.ne q)) le_rfl (fun n => w n), sum_zmod]

end Residues

/-- Rational additive twist of the prime weight. -/
def rational (q a p : ℕ) : ℂ := prime p * ex ((a : ℝ) * p / q)

/-- Prefix residual after translating the prime interval by `d`. -/
def residual (d q a n : ℕ) : ℂ := rational q a (d + n) - amplitude q

theorem shift_Ioc {α : Type*} [AddCommMonoid α] (d A B : ℕ) (f : ℕ → α) :
    ∑ n ∈ Ioc A B, f (d + n) = ∑ p ∈ Ioc (d + A) (d + B), f p := by
  refine sum_bij (fun n _ => d + n) ?_ ?_ ?_ (fun n _ => rfl)
  · intro n hn
    rw [mem_Ioc] at hn ⊢
    omega
  · intro i _ j _ e
    omega
  · intro p hp
    rw [mem_Ioc] at hp
    exact ⟨p - d, mem_Ioc.mpr (by omega), by omega⟩

private theorem profile_additive {q : ℕ} [NeZero q] {a : ℕ} (ha : a.Coprime q) (A B : ℕ) :
    ∑ x : ZMod q, profile A B x * addPhase (a : ZMod q) x =
      ∑ p ∈ Ioc A B, (rational q a p - amplitude q) := by
  have he : (∑ x : ZMod q, (1 : DirichletCharacter ℂ q) x * addPhase (a : ZMod q) x) =
      ((moebius q : ℤ) : ℂ) := by
    have h := MajorArcs.phaseCoeff_one_eq_moebius (ZMod.unitOfCoprime a ha)
    simpa only [ZMod.coe_unitOfCoprime, phaseCoeff, RHTower.dirichletCharacterFourierCoeff,
      inv_one] using h
  rw [profile_sum, he, sum_sub_distrib, sum_const, Nat.card_Ioc, nsmul_eq_mul, sum_filter]
  congr 1
  · refine sum_congr rfl fun p _ => ?_
    rw [addPhase_natCast, rational, prime, ite_mul, zero_mul]
  · rw [amplitude]
    ring

/-- One factor `q` for the entire numerator sum of squares. -/
theorem eventually_numerators :
    ∀ᶠ X : ℕ in atTop, ∀ {d H t q : ℕ}, 0 < q → q ≤ d + H →
      4294967296 ≤ d + H → H ≤ t → d + t < X →
      ∑ a ∈ nums q, ‖∑ n ∈ Ioc H t, residual d q a n‖ ^ 2 ≤
        (q : ℝ) * err X ^ 2 := by
  filter_upwards [eventually_profile] with X hx
  intro d H t q hq ha hA ht htx
  cases q with
  | zero => omega
  | succ k =>
    let w : ZMod (k + 1) → ℂ := profile (d + H) (d + t)
    have he (a : ℕ) (h : a ∈ nums (k + 1)) :
        ∑ n ∈ Ioc H t, residual d (k + 1) a n = ∑ x, w x * addPhase (a : ZMod (k + 1)) x := by
      rw [show w = profile (q := k + 1) (d + H) (d + t) by rfl,
        profile_additive (mem_filter.mp h).2]
      exact shift_Ioc d H t (fun p => rational (k + 1) a p - amplitude (k + 1))
    rw [sum_congr rfl (fun a h => congrArg (fun z : ℂ => ‖z‖ ^ 2) (he a h))]
    have hs : nums (k + 1) ⊆ range (k + 1) := filter_subset _ _
    refine (sum_le_sum_of_subset_of_nonneg hs (fun _ _ _ => sq_nonneg _)).trans ?_
    rw [additive_energy]
    exact mul_le_mul_of_nonneg_left (hx ha hA (Nat.add_le_add_left ht d) htx) (by positivity)

end

end GaloisForLFunctions.Goldbach.CircleMethod.ShortGrid
