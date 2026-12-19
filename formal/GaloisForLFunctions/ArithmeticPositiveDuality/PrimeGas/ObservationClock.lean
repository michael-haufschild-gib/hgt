import GaloisForLFunctions.ArithmeticPositiveDuality.PrimeGas.ObservationComposition
import GaloisForLFunctions.HTGeometry.UniformObservations.Clock
import GaloisForLFunctions.HTGeometry.MonotoneMultiplicativeProfilesArePowers

/-!
# Choosing a time scale by consistency of the readings

A real cost cannot decrease when alternatives are embedded in a larger set.
It must add across every observed cut. These conditions use the raw counts,
without a multiplication law on the source sizes. They select exactly the
nonnegative multiples of the energy measured at the vacuum endpoint.
-/

noncomputable section

namespace GaloisForLFunctions.ArithmeticPositiveDuality.PrimeGas.ObservationComposition

open GaloisForLFunctions.HTGeometry UniformObservations

def Consistent (p : ℕ+ → ℝ) : Prop :=
  (∀ a b : ℕ+, Nonempty (Fin a.val ↪ Fin b.val) → p a ≤ p b) ∧
  (∀ n a b : ℕ+, 0 < histogram n a.val b.val → p n = p a + p b)

theorem measuredEnergy_mono : Monotone measuredEnergy := by
  intro a b hab
  rw [measuredEnergy_eq, measuredEnergy_eq, energy, energy]
  exact Real.log_le_log (Nat.cast_pos.mpr a.pos) (Nat.cast_le.mpr hab)

theorem measuredEnergy_two : measuredEnergy 2 = Real.log 2 := by
  rw [measuredEnergy_eq, energy]
  change Real.log ((2 : ℕ) : ℝ) = _
  rw [Nat.cast_ofNat]

theorem measuredEnergy_consistent : Consistent measuredEnergy := by
  constructor
  · intro a b hab
    rw [Function.Embedding.nonempty_iff_card_le, Fintype.card_fin, Fintype.card_fin] at hab
    exact measuredEnergy_mono hab
  · intro n a b hab
    rw [histogram_pos_iff, exhibits_iff] at hab
    rw [hab, ← compose_eq, measuredEnergy_compose]

theorem consistent_iff (p : ℕ+ → ℝ) :
    Consistent p ↔ ∃! c : ℝ, 0 ≤ c ∧ ∀ n, p n = c * measuredEnergy n := by
  have pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  constructor
  · rintro ⟨incl, cut⟩
    have mono : Monotone p := fun a b h => incl a b ⟨Fin.castLEEmb h⟩
    have add (a b : ℕ+) : p (a*b) = p a + p b :=
      cut _ a b ((histogram_pos_iff _ a b).mpr ((exhibits_iff _ _ _).mpr rfl))
    have one : p 1 = 0 := by
      have eq := add 1 1
      rw [one_mul] at eq
      exact add_left_cancel (eq.symm.trans (add_zero _).symm)
    have p2 : 0 ≤ p 2 := one ▸ mono (by decide : (1 : ℕ+) ≤ 2)
    refine ⟨p 2 / Real.log 2, ⟨div_nonneg p2 pos.le, fun n => ?_⟩, ?_⟩
    · rw [measuredEnergy_eq, energy]
      exact monotone_log_additive_eq_log_mul p mono one add n
    · rintro c ⟨_, hc⟩
      apply mul_right_cancel₀ pos.ne'
      rw [div_mul_cancel₀ _ pos.ne', ← measuredEnergy_two, ← hc 2]
  · rintro ⟨c, ⟨hc, eq⟩, _⟩
    constructor
    · intro a b hab
      rw [eq, eq]
      exact mul_le_mul_of_nonneg_left (measuredEnergy_consistent.1 a b hab) hc
    · intro n a b hab
      rw [eq, eq, eq, measuredEnergy_consistent.2 n a b hab, mul_add]

theorem normalized_cost :
    ∃! p, Consistent p ∧ p 2 = Real.log 2 := by
  refine ⟨measuredEnergy, ⟨measuredEnergy_consistent, measuredEnergy_two⟩, ?_⟩
  rintro p ⟨hp, h2⟩
  obtain ⟨c, ⟨_, eq⟩, _⟩ := (consistent_iff p).mp hp
  have pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have e := eq 2
  rw [h2, measuredEnergy_two] at e
  have one : c = 1 := mul_right_cancel₀ pos.ne' (e.symm.trans (one_mul _).symm)
  funext n
  rw [eq, one, one_mul]

variable {X : Type*} [Fintype X] [Nonempty X] {T : Table X}

/-- Price a pair using the actual number of alternatives remaining. -/
def price (h : Optimal T) (p : ℕ+ → ℝ) (x y : X) : ℝ :=
  p ⟨loss T x y, (h.loss_spec x y).1.pos⟩

/-- One time rescaling works on every finite source, simultaneously. -/
theorem clock_selection (p : ℕ+ → ℝ) (hp : Consistent p) :
    ∃ c : ℝ, 0 ≤ c ∧ ∀ (Y : Type*) [Fintype Y] [Nonempty Y] (S : Table Y)
      (h : Optimal S) (t : ℝ) (x y : Y),
      transform S (flow S (t*c)) x y = oscillation t (price h p x y) := by
  obtain ⟨c, ⟨hc, eq⟩, _⟩ := (consistent_iff p).mp hp
  refine ⟨c, hc, ?_⟩
  intro Y _ _ S h t x y
  rw [h.transform_flow, price, eq, measuredEnergy_eq, energy]
  exact congrArg (fun z : ℝ => Complex.exp (↑z * Complex.I))
    (mul_assoc t c (Real.log (loss S x y)))

/-- A probability determined by the unlabelled splitter is the clock reading. -/
theorem return_from_endpoint (h : Optimal T) (t : ℝ) (x : X) :
    (Fintype.card X : ℂ) * flow T t x x =
      ∑ y, oscillation t (price h measuredEnergy x y) := by
  rw [h.return_amplitude]
  refine Finset.sum_congr rfl fun y _ => ?_
  rw [price, measuredEnergy_eq, energy]
  rfl

#print axioms consistent_iff
#print axioms normalized_cost
#print axioms clock_selection
#print axioms return_from_endpoint

end GaloisForLFunctions.ArithmeticPositiveDuality.PrimeGas.ObservationComposition
