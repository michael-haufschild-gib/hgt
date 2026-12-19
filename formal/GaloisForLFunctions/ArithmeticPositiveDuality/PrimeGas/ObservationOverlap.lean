import GaloisForLFunctions.ArithmeticPositiveDuality.PrimeGas.ObservationReassociation
import GaloisForLFunctions.ArithmeticPositiveDuality.PrimeGas.ObservationSpectrum
import GaloisForLFunctions.HTGeometry.UniformObservations.RateOverlap

/-!
# The common clock measured at one branch

The frequency with one visible outcome is the weight of the largest
sector. The ratio of the separate weights to the joint one gives that
frequency at the gcd. This single scalar is a complete invariant of the
intersection of the two rational clock spaces, including at size one.
-/

open Finset
open scoped Classical
noncomputable section

namespace GaloisForLFunctions.ArithmeticPositiveDuality.PrimeGas.ObservationComposition

open GaloisForLFunctions.HTGeometry.UniformObservations

/-- Probability of the branch with a single visible outcome. -/
def terminal (a : ℕ+) := frequency a a 1

def overlap (a b : ℕ+) := terminal a * terminal b / terminal (compose a b)

def commonSize (a b : ℕ+) : ℕ+ := ⟨a.val.gcd b.val, Nat.gcd_pos_of_pos_left _ a.pos⟩

theorem terminal_eq (a : ℕ+) : terminal a = (a.val.totient : ℝ) / a.val :=
  (endpoint_frequencies a).2

theorem terminal_pos (a : ℕ+) : 0 < terminal a := by
  rw [terminal_eq]
  exact div_pos (Nat.cast_pos.mpr (Nat.totient_pos.mpr a.pos)) (Nat.cast_pos.mpr a.pos)

theorem terminal_one : terminal 1 = 1 := by
  rw [terminal_eq,PNat.one_coe,Nat.totient_one,Nat.cast_one,div_one]

theorem ratio_terminal (a b : ℕ+) : ratio a b 1 = terminal (a*b) / terminal b := by
  have endpt (n : ℕ+) : coefficient n 1 ^ 2 = terminal n := by
    rw [coefficient,compose_eq,mul_one,amplitude_sq,terminal]
  rw [ratio,leftPath,rightPath,compose_eq,compose_eq,mul_one,mul_comm (coefficient b 1),
    mul_div_mul_left _ _ (coefficient_pos a b).ne',div_pow,endpt,endpt]

theorem terminal_ratio (a : ℕ+) : terminal a = ratio a 1 1 := by
  rw [ratio_terminal,mul_one,terminal_one,div_one]

theorem terminal_eq_iff (a b : ℕ+) :
    terminal a = terminal b ↔ a.val.primeFactors = b.val.primeFactors := by
  rw [terminal_ratio,terminal_ratio,ratio_eq_iff,supportChange,supportChange,PNat.one_coe,
    Nat.primeFactors_one,sdiff_empty,sdiff_empty]

theorem overlap_eq (a b : ℕ+) : overlap a b = terminal (commonSize a b) := by
  let g := commonSize a b
  have e : ratio a b 1 = ratio a g 1 := by
    rw [ratio_eq_iff,supportChange,supportChange]
    change _ = a.val.primeFactors \ (a.val.gcd b.val).primeFactors
    rw [Nat.primeFactors_gcd a.ne_zero b.ne_zero]
    ext p
    simp only [mem_sdiff,mem_inter]
    exact ⟨fun h => ⟨h.1,fun k => h.2 k.2⟩,fun h => ⟨h.1,fun k => h.2 ⟨h.1,k⟩⟩⟩
  have same : terminal (a*g) = terminal a := by
    rw [terminal_eq_iff,PNat.mul_coe,Nat.primeFactors_mul a.ne_zero g.ne_zero]
    exact union_eq_left.mpr (Nat.primeFactors_mono (Nat.gcd_dvd_left _ _) a.ne_zero)
  rw [ratio_terminal,ratio_terminal,same,
    div_eq_div_iff (terminal_pos b).ne' (terminal_pos g).ne'] at e
  rw [overlap,compose_eq,div_eq_iff (terminal_pos _).ne']
  exact e.symm.trans (mul_comm _ _)

theorem overlap_eq_iff (a b c d : ℕ+) :
    overlap a b = overlap c d ↔
      (a.val.gcd b.val).primeFactors = (c.val.gcd d.val).primeFactors := by
  rw [overlap_eq,overlap_eq,terminal_eq_iff]
  rfl

theorem overlap_one (a b : ℕ+) : overlap a b = 1 ↔ a.val.Coprime b.val := by
  rw [overlap_eq, ← terminal_one,terminal_eq_iff,PNat.one_coe,Nat.primeFactors_one,
    Nat.primeFactors_eq_empty,or_iff_right (commonSize a b).ne_zero]
  rfl

variable (X Y : Type*) [Fintype X] [Nonempty X] [Fintype Y] [Nonempty Y]

theorem same_clock :
    rates X = rates Y ↔ (Fintype.card X).primeFactors = (Fintype.card Y).primeFactors := by
  constructor
  · intro e
    have eq := rank_overlap X Y
    rw [Nat.primeFactors_gcd Fintype.card_ne_zero Fintype.card_ne_zero] at eq
    have l := eq
    rw [← e,inf_idem,rates_rank,atom_count] at l
    rw [e,inf_idem,rates_rank,atom_count] at eq
    exact (eq_of_subset_of_card_le inter_subset_left l.le).symm.trans
      (eq_of_subset_of_card_le inter_subset_right eq.le)
  · intro h
    rw [rates,rates,rate_image,rate_image,h]

/-- Equality of two scalar readings is equivalent to equality of the
actual subspaces of the real line over the rationals. -/
theorem common_clock_iff (U V : Type*) [Fintype U] [Nonempty U] [Fintype V] [Nonempty V] :
    overlap (total X) (total Y) = overlap (total U) (total V) ↔
      rates X ⊓ rates Y = rates U ⊓ rates V := by
  let a := commonSize (total X) (total Y)
  let b := commonSize (total U) (total V)
  letI : NeZero a.val := ⟨a.ne_zero⟩
  letI : NeZero b.val := ⟨b.ne_zero⟩
  rw [rates_common X Y (Fin a.val) (Fintype.card_fin _),
    rates_common U V (Fin b.val) (Fintype.card_fin _),same_clock,Fintype.card_fin,
    Fintype.card_fin,overlap_eq_iff]
  rfl

theorem joint_iff_overlap :
    JointCoordinates X Y ↔ overlap (total X) (total Y) = 1 := by
  rw [jointCoordinates_iff,overlap_one]
  rfl

#print axioms ratio_terminal
#print axioms overlap_eq
#print axioms overlap_one
#print axioms common_clock_iff
#print axioms joint_iff_overlap

end GaloisForLFunctions.ArithmeticPositiveDuality.PrimeGas.ObservationComposition
