import GaloisForLFunctions.ArithmeticPositiveDuality.PrimeGas.OccupationRefinement.PacketCalibration.Clock
import GaloisForLFunctions.ArithmeticPositiveDuality.PrimeGas.OccupationRefinement.PacketCalibration.EnergyRanges
import GaloisForLFunctions.ArithmeticPositiveDuality.PrimeGas.OccupationRefinement.PacketReadout.Partition

/-! # Full quantum agreement on a countable schedule, with dense exact alternative readings -/

noncomputable section

namespace GaloisForLFunctions.ArithmeticPositiveDuality.PrimeGas.OccupationRefinement.PacketCalibration

open ModeCapacities CoassociativeSplitting PacketReadout

def squareRoot : Conserving := ⟨1/2,by norm_num⟩

def atTime (A : Response) (t : Duration) := PacketReadout.instrument A (emit_pos t.property) (survive_pos t.val)

/-- Equality as isometries includes all wave amplitudes and their phases. -/
def agreesAt (A : Response) (t : Duration) := atTime A t=ModeCapacities.instrument squareRoot t

private theorem match_of_logs (T : ℝ →ₗ[ℚ] ℝ) (t : Duration)
    (fixed : ∀ a b : ℕ+, let x := branch (emit t.val) (survive t.val) a.val b.val
      T (Real.log x)=Real.log x) : agreesAt (fromAction T) t := by
  let u := emit t.val
  let v := survive t.val
  have raw : UniversalResponse.routing (fromAction T).val u v=kernel squareRoot.val u v := by
    funext a b
    let x := branch u v a.val b.val
    change (Real.exp (T (Real.log x)/2):ℂ)=Complex.exp ((1/2:ℂ)*(Real.log x:ℂ))
    rw [show T (Real.log x)=Real.log x from fixed a b,Complex.ofReal_exp]
    congr 1
    push_cast
    ring
  have eqn : device (fromAction T) u v=kernel squareRoot.val u v := by
    rw [device,raw,NormalizedTime.gain_on_line _ (emit_pos t.property) (survive_pos t.val) squareRoot.property]
  apply LinearIsometry.ext
  intro f
  apply lp.ext
  funext d
  have routed := Classical.choose_spec (device_isometry (fromAction T) (emit_pos t.property) (survive_pos t.val)) f d
  exact routed.trans ((congrArg (fun K => wave K f d) eqn).trans (ModeCapacities.instrument_apply squareRoot t f d).symm)

/-- All listed readings occur exactly, outside the schedule in every positive time window. -/
def alternativeReadings (A : Response) (S : Set Duration) (D : Set Probability) :=
  ∀ r∈D, ∀ p : Nat.Primes, ∀ a b : Duration, a<b →
    ∃ t∈Set.Ioo a b, t∉S ∧ reading A p t=r.val ∧ survive t.val p.val≠r.val

/-- One instrument matches every scheduled quantum experiment while reproducing each
listed alternative probability densely, simultaneously on every prime species. -/
theorem countable_schedule (S : Set Duration) (D : Set Probability) (times : S.Countable) (targets : D.Countable) :
    ∃ A : Response, (∀ u v, positive u → positive v → composes A u v) ∧
      (∀ t∈S, agreesAt A t) ∧ alternativeReadings A S D := by
  let primes := Set.range (fun p : Nat.Primes => Real.log (p.val:ℝ))
  let branches := Set.range (fun j : S × (ℕ+ × ℕ+) =>
    Real.log (branch (emit j.1.val.val) (survive j.1.val.val) j.2.1.val j.2.2.val))
  let odds := Set.range (fun j : S × Nat.Primes => logOdds j.2 j.1.val)
  let G := (primes ∪ branches) ∪ (odds ∪ target '' D)
  haveI : Countable S := times.to_subtype
  have count : G.Countable := ((Set.countable_range _).union (Set.countable_range _)).union
    ((Set.countable_range _).union (targets.image target))
  obtain ⟨T,fix,fibres⟩ := dense_fibres count
  have fixed {e : ℝ} (h : e∈G) : T e=e := fix _ (Submodule.subset_span h)
  have onPrimes : Set.EqOn T (LinearMap.id : ℝ →ₗ[ℚ] ℝ) primes := fun _ h => fixed (Or.inl (Or.inl h))
  have law : rationalLaw (fromAction T) := (fixes_span_iff _).mpr
    (fun e he => (action_from_linear T e).trans (LinearMap.eqOn_span onPrimes he))
  refine ⟨fromAction T,fun _ _ hu hv => (composition_iff _ hu hv).mpr law,?_,?_⟩
  · intro t ht
    exact match_of_logs T t (fun a b => fixed (Or.inl (Or.inr ⟨(⟨t,ht⟩,(a,b)),rfl⟩)))
  · intro r hr p a b ab
    have member : target r∈G := Or.inr (Or.inr ⟨r,hr,rfl⟩)
    obtain ⟨e,he,ne,hit⟩ := fibres _ (Submodule.subset_span member) _ _ (clock_strict p ab)
    obtain ⟨t,eqn⟩ := clock_onto p e
    rw [←eqn] at he ne hit
    have off : t∉S := fun ht => ne ((fixed (show logOdds p t∈G from Or.inr (Or.inl ⟨(⟨t,ht⟩,p),rfl⟩))).symm.trans hit)
    refine ⟨t,⟨(clock_strict p).lt_iff_lt.mp he.1,(clock_strict p).lt_iff_lt.mp he.2⟩,off,?_,?_⟩
    · rw [reading_from_action,action_from_linear,hit,probability_target]
    · intro equal
      exact ne (probability_anti.injective ((ordinary_reading p t).trans (equal.trans (probability_target r).symm)))

#print axioms countable_schedule

end GaloisForLFunctions.ArithmeticPositiveDuality.PrimeGas.OccupationRefinement.PacketCalibration
