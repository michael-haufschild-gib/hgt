import GaloisForLFunctions.ArithmeticPositiveDuality.PrimeGas.OccupationRefinement.PacketReadout.Freedom
import GaloisForLFunctions.ArithmeticPositiveDuality.PrimeGas.OccupationRefinement.PacketReadout.PrimePackets
import GaloisForLFunctions.ArithmeticPositiveDuality.PrimeGas.OccupationRefinement.PacketReadout.TimeCalibration
import GaloisForLFunctions.ArithmeticPositiveDuality.PrimeGas.OccupationRefinement.PacketReadout.Normalization
import GaloisForLFunctions.ArithmeticPositiveDuality.PrimeGas.OccupationRefinement.PacketReadout.Partition

/-! # Which real shares are determined by measurements on a single prime species? -/

noncomputable section

namespace GaloisForLFunctions.ArithmeticPositiveDuality.PrimeGas.OccupationRefinement.PacketReadout

open ModeCapacities UniversalResponse

/-- Passing only the prime-size packets of one species forces the Born weight on and only
on the shares with a positive rational power. At every other share the reading is arbitrary. -/
theorem single_species_weights {u v : ℕ → ℝ} (hu : positive u) (hv : positive v) (p : Nat.Primes)
    {x : ℝ} (hx : x∈Shares) (y : ℝ) :
    (∃ A : Response, (∀ q : Nat.Primes, passes A u v p q.val) ∧ ReferenceDuration.weight A.val x=y) ↔
      0<y ∧ (rationalPower x → y=x) := by
  have tests (A : Response) : (∀ q : Nat.Primes, passes A u v p q.val) ↔ ∀ U V, positive U → positive V → composes A U V :=
    (primes_iff_all_sizes A hu hv p).trans (single_species_iff_all A hu hv p)
  simp only [tests,←W_share _ hx]
  exact possible_weights hx.1 y

/-- Actual one-particle survival at any specified split. When no power of its ordinary
odds is rational, every probability strictly between zero and one can occur. -/
theorem possible_single_survival {u v : ℕ → ℝ} (hu : positive u) (hv : positive v) (p : Nat.Primes) (r : ℝ) :
    let x := u p.val/v p.val
    (∃ A : Response, (∀ U V, positive U → positive V → composes A U V) ∧
      stay A u v (SquareTest.rayState p 1)=r) ↔
      0<r ∧ r<1 ∧ (rationalPower x → r=1/(1+x)) := by
  let x := u p.val/v p.val
  have hx : 0<x := div_pos (hu p) (hv p)
  have read (A : Response) : stay A u v (SquareTest.rayState p 1)=1/(1+W A x) := by
    rw [packet_reading A hu hv,row_one]
  constructor
  · rintro ⟨A,grouping,hit⟩
    have y := W_pos A hx
    have den := add_pos zero_lt_one y
    have eqn := hit.symm.trans (read A)
    have bound := (possible_weights hx (W A x)).mp ⟨A,grouping,rfl⟩
    exact ⟨eqn.symm ▸ one_div_pos.mpr den,eqn.symm ▸ (div_lt_one den).mpr (lt_add_of_pos_right _ y),
      fun h => eqn.trans (congrArg (fun z : ℝ => 1/(1+z)) (bound.2 h))⟩
  · rintro ⟨hr,small,forced⟩
    let y := 1/r-1
    have positive : 0<y := sub_pos.mpr ((lt_div_iff₀ hr).mpr (by simpa only [one_mul] using small))
    have restore : 1+y=1/r := by dsimp only [y]; ring
    have exactRead : 1/(1+y)=r := by rw [restore,one_div,one_div,inv_inv]
    have target : rationalPower x → y=x := by
      intro h
      have equal := exactRead.trans (forced h)
      exact add_left_cancel (inv_injective (by simpa only [one_div] using equal))
    obtain ⟨A,grouping,hit⟩ := (possible_weights hx y).mpr ⟨positive,target⟩
    exact ⟨A,grouping,(read A).trans ((congrArg (fun z : ℝ => 1/(1+z)) hit).trans exactRead)⟩

/-- The whole routed gas has partition function zeta for every value of the one-particle
survival probability at ordinary odds exp(-1), even with universal particle composition. -/
theorem zeta_and_arbitrary_survival (p : Nat.Primes) (r : Set.Ioo (0:ℝ) 1) :
    ∃ A : Response, (∀ U V, positive U → positive V → composes A U V) ∧
      (∀ U V (hU : positive U) (hV : positive V) (z : TracePoint),
        (routedGibbs A hU hV z).IsTraceClass ∧ (routedGibbs A hU hV z).opTrace=riemannZeta z.val) ∧
      stay A (fun _ => Real.exp (-1)) (fun _ => 1) (SquareTest.rayState p 1)=r.val := by
  let u := fun _ : ℕ => Real.exp (-1)
  let v := fun _ : ℕ => (1:ℝ)
  have hu : positive u := fun _ => Real.exp_pos _
  have hv : positive v := fun _ => zero_lt_one
  have outside : ¬rationalPower (u p.val/v p.val) := by simpa only [u,v,div_one] using exp_neg_one_outside
  obtain ⟨A,groups,reading⟩ := (possible_single_survival hu hv p r.val).mpr
    ⟨r.property.1,r.property.2,fun h => False.elim (outside h)⟩
  exact ⟨A,groups,fun _ _ hU hV z => routed_partition A hU hV z,reading⟩

/-- An apparatus can pass every particle-composition test while violating every uniform
time-error bound below one half, even when time is tested on just one prime. -/
theorem particle_time_separation :
    ∃ A : Response, (∀ u v, positive u → positive v → composes A u v) ∧
      ReferenceDuration.weight A.val (Real.exp (-1))=1 ∧ ∀ p, ¬NoiseThreshold.timeBand A.val p := by
  obtain ⟨A,allPairs,exception⟩ := (arbitrary_at_exp_neg_one 1).mpr zero_lt_one
  have one : positive (fun _ : ℕ => (1:ℝ)) := fun _ => zero_lt_one
  have rational := (composition_iff A one one).mp (allPairs _ _ one one)
  refine ⟨A,allPairs,exception,?_⟩
  intro q time
  have bornA := (rational_and_time_iff A q).mp ⟨rational,time⟩
  have lt : Real.exp (-1)<1 := Real.exp_lt_one_iff.mpr (by norm_num)
  have share : Real.exp (-1)∈Shares := ⟨Real.exp_pos _,lt.le⟩
  exact lt.ne ((bornA _ share).symm.trans exception)

#print axioms single_species_weights
#print axioms possible_single_survival
#print axioms zeta_and_arbitrary_survival
#print axioms particle_time_separation

end GaloisForLFunctions.ArithmeticPositiveDuality.PrimeGas.OccupationRefinement.PacketReadout
