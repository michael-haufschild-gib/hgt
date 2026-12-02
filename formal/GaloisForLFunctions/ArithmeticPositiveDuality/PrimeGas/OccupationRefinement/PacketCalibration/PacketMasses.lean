import GaloisForLFunctions.ArithmeticPositiveDuality.PrimeGas.OccupationRefinement.PacketCalibration.Clock
import GaloisForLFunctions.ArithmeticPositiveDuality.PrimeGas.OccupationRefinement.PacketCalibration.EnergyRanges

/-! # Finite survival traces on one prime species for a nonscalar energy response -/

noncomputable section

namespace GaloisForLFunctions.ArithmeticPositiveDuality.PrimeGas.OccupationRefinement.PacketCalibration

open ModeCapacities PacketReadout Finset

/-- A scalar energy response means the squared amplitudes have a real power law. -/
def scalar (A : Response) := ∀ e, logAction A e=logAction A 1*e

/-- Sum of the actual survival probabilities on the first N occupations of one prime. -/
def packetTrace (A : Response) (p : Nat.Primes) (t : Duration) (N : ℕ) :=
  ∑ k∈range N, stay A (emit t.val) (survive t.val) (SquareTest.rayState p k)

private def total (A : Response) (N : ℕ) (y : ℝ) := ∑ k∈range N, 1/row A y k

private theorem total_at_zero (A : Response) (N : ℕ) :
    total A N 0=(N:ℝ) ∧ ContinuousAt (total A N) 0 := by
  have row0 (k : ℕ) : row A 0 k=1 := by
    simp [row,sum_range_succ',W_one]
  have cont (k : ℕ) : Continuous (fun y => row A y k) := by unfold row; fun_prop
  have term (k : ℕ) : ContinuousAt (fun y => 1/row A y k) 0 :=
    continuousAt_const.div (cont k).continuousAt (by rw [row0]; exact one_ne_zero)
  induction N with
  | zero =>
    have empty : total A 0=fun _ => 0 := by funext y; simp [total]
    rw [empty,Nat.cast_zero]
    exact ⟨rfl,continuousAt_const⟩
  | succ k ih =>
    have split (y) : total A (k+1) y=total A k y+1/row A y k := sum_range_succ _ _
    refine ⟨by rw [split,ih.1,row0,div_one,Nat.cast_succ],?_⟩
    rw [show total A (k+1)=(fun y => total A k y+1/row A y k) from funext split]
    exact ih.2.add (term k)

private theorem actual_total (A : Response) (p : Nat.Primes) (t : Duration) (N : ℕ) :
    packetTrace A p t N=total A N (Real.exp (logAction A (logOdds p t))) := by
  apply Finset.sum_congr rfl
  intro k _
  rw [packet_reading A (emit_pos t.property) (survive_pos t.val)]
  exact congrArg (fun y => 1/row A y k) (weight_from_action A (NormalizedTime.odds_pos p t))

/-- Small measured emission odds force the finite packet trace above any threshold
below the number of inputs. The same threshold in log odds works for every prime. -/
theorem low_energy_packets (A : Response) (N : ℕ) {M : ℝ} (small : M<(N:ℝ)) :
    ∃ L : ℝ, ∀ (p : Nat.Primes) (t : Duration), logAction A (logOdds p t)<L → M<packetTrace A p t N := by
  obtain ⟨value,continuous⟩ := total_at_zero A N
  obtain ⟨δ,pos,close⟩ := Metric.continuousAt_iff.mp continuous ((N:ℝ)-M) (sub_pos.mpr small)
  refine ⟨Real.log δ,?_⟩
  intro p t low
  let y := Real.exp (logAction A (logOdds p t))
  have smallOdds : y<δ := (Real.exp_lt_exp.mpr low).trans_eq (Real.exp_log pos)
  have near : dist y 0<δ := by
    rwa [Real.dist_eq,sub_zero,abs_of_pos (show 0<y from Real.exp_pos _)]
  have h := close near
  rw [Real.dist_eq,value,abs_lt] at h
  rw [actual_total]
  change M<total A N y
  linarith only [h.1]

/-- Every finite collection of packets of the same prime can survive almost completely
at a common time in any specified window. This uses no grouping assumption. -/
theorem packets_near_full (A : Response) (nonlinear : ¬scalar A) (p : Nat.Primes)
    {a b : Duration} (ab : a<b) (N : ℕ) {M : ℝ} (small : M<(N:ℝ)) :
    ∃ t∈Set.Ioo a b, M<packetTrace A p t N := by
  obtain ⟨L,above⟩ := low_energy_packets A N small
  obtain ⟨e,domain,low⟩ := arbitrarily_low (logAction A) nonlinear (clock_strict p ab) L
  obtain ⟨t,eqn⟩ := clock_onto p e
  rw [←eqn] at domain low
  exact ⟨t,⟨(clock_strict p).lt_iff_lt.mp domain.1,(clock_strict p).lt_iff_lt.mp domain.2⟩,above p t low⟩

#print axioms low_energy_packets
#print axioms packets_near_full

end GaloisForLFunctions.ArithmeticPositiveDuality.PrimeGas.OccupationRefinement.PacketCalibration
