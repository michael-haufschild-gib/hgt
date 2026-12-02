import GaloisForLFunctions.ArithmeticPositiveDuality.PrimeGas.OccupationRefinement.PacketReadout.Identification

/-! # Testing only prime packet sizes of a single particle species -/

noncomputable section

namespace GaloisForLFunctions.ArithmeticPositiveDuality.PrimeGas.OccupationRefinement.PacketReadout

open ModeCapacities

private theorem at_least_two (A : Response) {u v : ℕ → ℝ} (hu : positive u) (hv : positive v)
    (p : Nat.Primes) {k : ℕ} (failure : ¬passes A u v p k) : 1<k := by
  by_contra! small
  rcases Nat.le_one_iff_eq_zero_or_eq_one.mp small with rfl|rfl
  · apply failure
    rw [passes,packet_reading A hu hv p 0,row_zero,pow_zero,div_one]
  · exact failure (pow_one _).symm

/-- The first failed packet has a prime number of particles, regardless of their species. -/
theorem first_failure (A : Response) {u v : ℕ → ℝ} (hu : positive u) (hv : positive v) (p : Nat.Primes)
    {k : ℕ} (failure : ¬passes A u v p k) (earlier : ∀ j<k, passes A u v p j) :
    k.Prime ∧ W A (k:ℝ)≠(k:ℝ) ∧ ∀ j, 0<j → j<k → W A (j:ℝ)=(j:ℝ) := by
  have high := at_least_two A hu hv p failure
  have known (j : ℕ) (hj : 0<j) (lt : j<k) : W A (j:ℝ)=(j:ℝ) :=
    (finite_packet_test A hu hv p ⟨j,hj⟩).mp (fun i hi => earlier i (hi.trans_lt lt)) j hj le_rfl
  have wrong : W A (k:ℝ)≠(k:ℝ) := by
    intro current
    apply failure
    apply (finite_packet_test A hu hv p ⟨k,lt_trans Nat.zero_lt_one high⟩).mpr ?_ k le_rfl
    intro j hj le
    rcases lt_or_eq_of_le le with lt|rfl
    · exact known j hj lt
    · exact current
  refine ⟨?_,wrong,known⟩
  by_contra composite
  obtain ⟨d,⟨b,prod⟩,hd,lt⟩ := (Nat.not_prime_iff_exists_dvd_lt high).mp composite
  have hb : 0<b := Nat.pos_of_ne_zero fun z => by rw [z,mul_zero] at prod; omega
  have blt : b<k := by
    rw [prod]
    simpa only [one_mul] using Nat.mul_lt_mul_of_pos_right hd hb
  apply wrong
  rw [prod,Nat.cast_mul,W_mul A (Nat.cast_pos.mpr (show 0<d by omega)) (Nat.cast_pos.mpr hb),
    known d (by omega) lt,known b hb blt]

theorem primes_iff_all_sizes (A : Response) {u v : ℕ → ℝ} (hu : positive u) (hv : positive v) (p : Nat.Primes) :
    (∀ q : Nat.Primes, passes A u v p q.val) ↔ ∀ k, passes A u v p k := by
  classical
  refine ⟨?_,fun h q => h q.val⟩
  intro test k
  by_contra failed
  have bad : ∃ j, ¬passes A u v p j := ⟨k,failed⟩
  have no := Nat.find_spec bad
  have prior (j) (hj : j<Nat.find bad) : passes A u v p j := not_not.mp (Nat.find_min bad hj)
  exact no (test ⟨Nat.find bad,(first_failure A hu hv p no prior).1⟩)

#print axioms first_failure
#print axioms primes_iff_all_sizes

end GaloisForLFunctions.ArithmeticPositiveDuality.PrimeGas.OccupationRefinement.PacketReadout
