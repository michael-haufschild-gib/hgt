import GaloisForLFunctions.HTGeometry.UniformObservations.Representatives
import GaloisForLFunctions.ArithmeticPositiveDuality.PrimeGas.InverseSpectrum.ShellMixing.Canonical

/-!
# The positive divisor splitter from unlabelled observations

A single homogeneous quotient determines which source sizes can have
a specified cell size and number of classes. The multiplicities are
determined by simultaneous representatives of all anonymous observations.
Taking positive square roots of the resulting point frequencies gives the
actual cyclic-order isometry, including its vacuum multiplier.
-/

noncomputable section

namespace GaloisForLFunctions.ArithmeticPositiveDuality.PrimeGas.ObservationComposition

open GaloisForLFunctions.HTGeometry.UniformObservations
open InverseSpectrum.ShellMixing
open scoped Classical

/-- A single anonymous test exhibits the two sizes. No composition on sizes is used. -/
def Exhibits (n a b : ℕ+) : Prop :=
  ∃ R : Setoid (Fin n.val), Anonymous R ∧
    (∃ x, (cell R x).card = a.val) ∧ Fintype.card (Quotient R) = b.val

theorem exhibits_iff (n a b : ℕ+) : Exhibits n a b ↔ n = a * b := by
  constructor
  · rintro ⟨R, hr, ⟨x, hx⟩, hq⟩
    obtain ⟨i, hi⟩ := (anonymous_iff _).mp hr
    have hc := hi.card_quotient
    rw [Fintype.card_fin, ← hi x, hx, hq] at hc
    exact PNat.coe_injective hc
  · rintro rfl
    have hd : a.val ∣ Fintype.card (Fin (a*b).val) := by
      rw [Fintype.card_fin, PNat.mul_coe]
      exact dvd_mul_right _ _
    obtain ⟨R, hr⟩ := exists_uniform hd
    refine ⟨R, hr.anonymous, ⟨⟨0, (a*b).pos⟩, hr _⟩, ?_⟩
    have eq := hr.card_quotient
    rw [Fintype.card_fin] at eq
    exact Nat.eq_of_mul_eq_mul_left a.pos (eq.symm.trans (PNat.mul_coe a b))

theorem unique_source (a b : ℕ+) : ∃! n, Exhibits n a b :=
  ⟨a*b, (exhibits_iff _ a b).mpr rfl, fun n hn => (exhibits_iff n a b).mp hn⟩

/-- Composition defined solely by the existence of the experiment. -/
def compose (a b : ℕ+) : ℕ+ := Classical.choose (unique_source a b).exists

theorem compose_eq (a b : ℕ+) : compose a b = a * b :=
  (exhibits_iff _ a b).mp (Classical.choose_spec (unique_source a b).exists)

/-- The unique histogram shared by all choices of representatives and basepoints. -/
def histogram (n : ℕ+) : ℕ → ℕ → ℕ := Classical.choose (unique_law (Fin n.val)).exists

theorem histogram_on (n : ℕ+) {C : Set (Setoid (Fin n.val))} (c : Complete C)
    (x : Fin n.val) : multiplicity C x = histogram n :=
  Classical.choose_spec (unique_law (Fin n.val)).exists C c x

theorem histogram_eq (n a b : ℕ+) :
    histogram n a.val b.val = if n = a*b then a.val.totient else 0 := by
  obtain ⟨C, c⟩ := complete_exists (Fin n.val)
  rw [← histogram_on n c ⟨0, n.pos⟩, c.multiplicity, Fintype.card_fin]
  have iff : a.val*b.val = n.val ↔ n = a*b :=
    ⟨fun h => PNat.coe_injective h.symm, fun h => (congrArg PNat.val h).symm⟩
  simp only [iff]

theorem histogram_pos_iff (n a b : ℕ+) :
    0 < histogram n a.val b.val ↔ Exhibits n a b := by
  rw [histogram_eq, exhibits_iff]
  split
  · next h => exact iff_of_true (Nat.totient_pos.mpr a.pos) h
  · next h => exact iff_of_false (lt_irrefl _) h

/-- Only ratios of counts appear in the definition. -/
def frequency (n a b : ℕ+) : ℝ := (histogram n a.val b.val : ℝ) / (n.val : ℝ)

def amplitude (n a b : ℕ+) : ℝ := Real.sqrt (frequency n a b)

theorem frequency_nonneg (n a b : ℕ+) : 0 ≤ frequency n a b :=
  div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)

theorem amplitude_sq (n a b : ℕ+) : amplitude n a b ^ 2 = frequency n a b :=
  Real.sq_sqrt (frequency_nonneg n a b)

theorem unique_positive_lift :
    ∃! A : ℕ+ → ℕ+ → ℕ+ → ℝ, ∀ n a b, 0 ≤ A n a b ∧ A n a b ^ 2 = frequency n a b := by
  refine ⟨amplitude, fun n a b => ⟨Real.sqrt_nonneg _, amplitude_sq n a b⟩, ?_⟩
  intro A h
  funext n a b
  rw [amplitude, ← (h n a b).2, Real.sqrt_sq (h n a b).1]

theorem amplitude_on (a b : ℕ+) :
    (amplitude (a*b) a b : ℂ) = channel (1/2) (a*b) a.val := by
  rw [amplitude, frequency, histogram_eq, if_pos rfl, Real.sqrt_div (Nat.cast_nonneg _),
    div_eq_mul_inv, Complex.ofReal_mul, channel, ← critical_heat]
  rfl

theorem amplitude_off {n a b : ℕ+} (h : n ≠ a*b) : amplitude n a b = 0 := by
  rw [amplitude, frequency, histogram_eq, if_neg h, Nat.cast_zero, zero_div, Real.sqrt_zero]

/-- Linear superposition over all possible input sizes with no product in the kernel. -/
def wave (f : ℕ+ → ℂ) (p : ℕ+ × ℕ+) : ℂ :=
  ∑' n : ℕ+, (amplitude n p.1 p.2 : ℂ) * f n

theorem wave_eq (f : ℕ+ → ℂ) (p : ℕ+ × ℕ+) : wave f p = split (1/2) f p := by
  rw [wave, tsum_eq_single (p.1*p.2)]
  · rw [amplitude_on, split]
  · intro n hn
    rw [amplitude_off hn, Complex.ofReal_zero, zero_mul]

/-- The entire isometry is determined by the nonnegative square roots of the counts. -/
theorem unique_isometry :
    ∃! V : Gas →ₗᵢ[ℂ] PairGas, ∀ f p, V f p = wave f p := by
  obtain ⟨V, h⟩ := (split_isometric_iff (1/2)).mpr (by norm_num)
  refine ⟨V, fun f p => (h f p).trans (wave_eq f p).symm, ?_⟩
  intro W hw
  apply LinearIsometry.ext
  intro f
  apply lp.ext
  exact funext fun p => (hw f p).trans ((wave_eq f p).trans (h f p).symm)

/-- The left and right endpoint counts of a single composite. -/
theorem endpoint_frequencies (n : ℕ+) :
    frequency n 1 n = (n.val : ℝ)⁻¹ ∧
      frequency n n 1 = (n.val.totient : ℝ) / (n.val : ℝ) := by
  unfold frequency
  rw [histogram_eq n 1 n, histogram_eq n n 1, one_mul, mul_one, if_pos rfl, if_pos rfl,
    PNat.one_coe, Nat.totient_one, Nat.cast_one, one_div]
  exact ⟨rfl, rfl⟩

/-- The additive energy is obtained from the left endpoint alone. -/
def measuredEnergy (n : ℕ+) : ℝ := -Real.log (frequency n 1 n)

theorem measuredEnergy_eq (n : ℕ+) : measuredEnergy n = energy n := by
  rw [measuredEnergy, (endpoint_frequencies n).1, Real.log_inv, neg_neg, energy]

theorem measuredEnergy_compose (a b : ℕ+) :
    measuredEnergy (compose a b) = measuredEnergy a + measuredEnergy b := by
  rw [compose_eq, measuredEnergy_eq, measuredEnergy_eq, measuredEnergy_eq, energy_mul]

#print axioms unique_source
#print axioms compose_eq
#print axioms histogram_pos_iff
#print axioms unique_positive_lift
#print axioms wave_eq
#print axioms unique_isometry
#print axioms endpoint_frequencies
#print axioms measuredEnergy_compose

end GaloisForLFunctions.ArithmeticPositiveDuality.PrimeGas.ObservationComposition
