import GaloisForLFunctions.ArithmeticPositiveDuality.PrimeGas.OccupationRefinement.PacketReadout.Identification
import GaloisForLFunctions.ArithmeticPositiveDuality.PrimeGas.OccupationRefinement.NoiseThreshold.Identification

/-! # Two-particle grouping distinguishes the Born response under bounded time-composition error -/

noncomputable section

namespace GaloisForLFunctions.ArithmeticPositiveDuality.PrimeGas.OccupationRefinement.PacketReadout

open UniversalResponse ModeCapacities SquareTest NoiseThreshold

private theorem passes_zero (A : Response) {u v : ℕ → ℝ} (hu : positive u) (hv : positive v) (p : Nat.Primes) :
    passes A u v p 0 := by rw [passes,packet_reading A hu hv p 0,row_zero,pow_zero,div_one]

/-- Two-particle grouping reads the integer weight of two, at every positive split. -/
theorem two_iff (A : Response) {u v : ℕ → ℝ} (hu : positive u) (hv : positive v) (p : Nat.Primes) :
    passes A u v p 2 ↔ W A 2=2 := by
  have finite := finite_packet_test A hu hv p (2:ℕ+)
  constructor
  · intro two
    apply (finite.mp ?_) 2 (Nat.succ_pos _) le_rfl
    intro k bound
    change k≤2 at bound
    have cases : k=0 ∨ k=1 ∨ k=2 := by omega
    rcases cases with rfl|rfl|rfl
    · exact passes_zero A hu hv p
    · exact (pow_one _).symm
    · exact two
  · intro two
    apply (finite.mpr ?_) 2 le_rfl
    intro j hj bound
    change j≤2 at bound
    have cases : j=1 ∨ j=2 := by omega
    rcases cases with rfl|rfl
    · simpa only [Nat.cast_one] using W_one A
    · exact two

/-- A uniform time-composition error strictly below one half plus one grouping reading
at any split forces the Born probability on every real share. -/
theorem born_iff_two_and_time (A : Response) {u v : ℕ → ℝ} (hu : positive u) (hv : positive v) (p q : Nat.Primes) :
    passes A u v p 2 ∧ timeBand A.val q ↔ born A.val := by
  rw [two_iff A hu hv p]
  have hh : (1/2:ℝ)∈Shares := ⟨by norm_num,by norm_num⟩
  constructor
  · rintro ⟨two,band⟩
    obtain ⟨a,⟨_,power⟩,_⟩ := (timeBand_iff_exponent A.property.1 A.property.2 q).mp band
    have same := (power (1/2) hh).symm.trans (W_share A hh).symm
    rw [W_div A zero_lt_one (by norm_num : (0:ℝ)<2),W_one,two] at same
    have unit : a=1 := (Real.strictAnti_rpow_of_base_lt_one hh.1 (by norm_num : (1/2:ℝ)<1)).injective
      (same.trans (Real.rpow_one _).symm)
    exact fun x hx => (power x hx).trans (by rw [unit,Real.rpow_one])
  · intro law
    have atHalf := (W_share A hh).trans (law _ hh)
    rw [W_div A zero_lt_one (by norm_num : (0:ℝ)<2),W_one,one_div,one_div,inv_inj] at atHalf
    exact ⟨atHalf,(timeBand_iff A.property.2 q).mpr (uniform_of_contractive A.property.1 A.property.2
      (fun x hx => (law x hx).le.trans hx.2))⟩

/-- Within the whole class that passes particle composition, the time-error band
is equivalent to the Born law on all shares. -/
theorem rational_and_time_iff (A : Response) (q : Nat.Primes) :
    rationalLaw A ∧ timeBand A.val q ↔ born A.val := by
  have one : positive (fun _ : ℕ => (1:ℝ)) := fun _ => zero_lt_one
  have test := born_iff_two_and_time A one one q q
  constructor
  · rintro ⟨rational,time⟩
    exact test.mp ⟨(packets_iff_rational A one one q).mpr rational 2,time⟩
  · intro law
    refine ⟨?_,(test.mpr law).2⟩
    intro m n h
    exact law _ ⟨div_pos (Nat.cast_pos.mpr m.pos) (Nat.cast_pos.mpr n.pos),
      (div_le_one (Nat.cast_pos.mpr n.pos)).mpr (Nat.cast_le.mpr h)⟩

#print axioms two_iff
#print axioms born_iff_two_and_time
#print axioms rational_and_time_iff

end GaloisForLFunctions.ArithmeticPositiveDuality.PrimeGas.OccupationRefinement.PacketReadout
