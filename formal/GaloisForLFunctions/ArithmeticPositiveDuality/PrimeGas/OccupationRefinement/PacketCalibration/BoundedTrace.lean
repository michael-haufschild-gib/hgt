import GaloisForLFunctions.ArithmeticPositiveDuality.PrimeGas.OccupationRefinement.PacketCalibration.PacketMasses
import GaloisForLFunctions.ArithmeticPositiveDuality.PrimeGas.OccupationRefinement.PacketCalibration.SurvivalTrace
import GaloisForLFunctions.ArithmeticPositiveDuality.PrimeGas.OccupationRefinement.PacketReadout.TimeCalibration

/-! # A local bound on the full survival trace forces a scalar response -/

noncomputable section

namespace GaloisForLFunctions.ArithmeticPositiveDuality.PrimeGas.OccupationRefinement.PacketCalibration

open ModeCapacities CoassociativeSplitting PacketReadout NormalizedTrace ContinuousLinearMap Finset

def zeroPrep : Set.Ici (0:ℝ) := ⟨0,show (0:ℝ)≤0 from le_rfl⟩

theorem unprepared_term (A : Response) (t : Duration) (n : ℕ+) : thermalTerm A zeroPrep t n=population A t n := by
  simp only [thermalTerm,zeroPrep,boltzmann,neg_zero,zero_mul,Real.exp_zero,one_mul]

/-- Each finite packet sum is bounded by the genuine positive operator trace. -/
theorem packet_le_trace (A : Response) (p : Nat.Primes) (t : Duration) (N : ℕ)
    (cls : (survivalOperator A zeroPrep t).IsTraceClass) :
    packetTrace A p t N≤(opTrace (survivalOperator A zeroPrep t)).re := by
  let ray : ℕ ↪ ℕ+ := ⟨SquareTest.rayState p,fun _ _ e => Nat.pow_right_injective p.property.two_le (congrArg PNat.val e)⟩
  let s := (range N).map ray
  have finiteSum : packetTrace A p t N=∑ n∈s, thermalTerm A zeroPrep t n := by
    rw [show s=(range N).map ray from rfl,sum_map]
    exact sum_congr rfl fun k _ => (unprepared_term A t (ray k)).symm
  rw [finiteSum,trace_sum A t zeroPrep cls,Complex.ofReal_re]
  exact ((trace_domain A t zeroPrep).mp cls).sum_le_tsum s
    (fun n _ => (unprepared_term A t n).symm ▸ sq_nonneg _)

/-- The positive no-emission operator exists in trace class throughout the window,
with one common finite bound on its trace. -/
def boundedTrace (A : Response) (a b : Duration) :=
  ∃ M : ℝ, ∀ t∈Set.Ioo a b, (survivalOperator A zeroPrep t).IsTraceClass ∧
    (opTrace (survivalOperator A zeroPrep t)).re≤M

theorem scalar_of_bounded (A : Response) {a b : Duration} (ab : a<b) (bounded : boundedTrace A a b) : scalar A := by
  obtain ⟨M,bound⟩ := bounded
  by_contra nonlinear
  obtain ⟨N,large⟩ := exists_nat_gt M
  let p : Nat.Primes := ⟨2,Nat.prime_two⟩
  obtain ⟨t,ht,above⟩ := packets_near_full A nonlinear p ab N large
  obtain ⟨cls,cap⟩ := bound t ht
  exact above.not_ge ((packet_le_trace A p t N cls).trans cap)

theorem born_population (A : Response) (law : UniversalResponse.born A.val) (t : Duration) (n : ℕ+) :
    population A t n=boltzmann t.val n := by
  let u := emit t.val
  let v := survive t.val
  have hu := emit_pos t.property
  have hv := survive_pos t.val
  have raw := UniversalResponse.conserving_of_born law u v hu hv
  have mass : LossChannel.mass (UniversalResponse.routing A.val u v) n=1 :=
    (finite_shell _ n).unique ((CoassociativeSplitting.isometric_iff _).mp raw n)
  have share := UniversalResponse.branch_mem hu hv 1 n
  change ‖device A u v 1 n‖^2=_
  rw [device_probability A hu hv,one_mul,mass,div_one,W_share A share,show ReferenceDuration.weight A.val _=_ from law _ share]
  exact vacuum_probability t.val n

theorem bounded_of_born (A : Response) (law : UniversalResponse.born A.val) {a b : Duration} (above : 1<a.val) :
    boundedTrace A a b := by
  refine ⟨∑' n : ℕ+, boltzmann a.val n,?_⟩
  intro t ht
  have later := above.trans (show a.val<t.val from ht.1)
  have cls := (trace_of_population A t (born_population A law t) zeroPrep).1.mpr (by simpa only [zeroPrep,zero_add] using later)
  refine ⟨cls,?_⟩
  have terms : thermalTerm A zeroPrep t=boltzmann t.val :=
    funext fun n => (unprepared_term A t n).trans (born_population A law t n)
  rw [trace_sum A t zeroPrep cls,Complex.ofReal_re,terms]
  exact ((summable_boltzmann_iff _).mpr later).tsum_le_tsum
    (fun n => boltzmann_antitone n (show a.val≤t.val from ht.1.le)) ((summable_boltzmann_iff _).mpr above)

theorem born_of_unit_slope (A : Response) (power : scalar A) (unit : logAction A 1=1) : UniversalResponse.born A.val := by
  intro x hx
  have same := (W_share A hx).symm.trans (weight_from_action A hx.1)
  rw [power,unit,one_mul,Real.exp_log hx.1] at same
  exact same

/-- At observation times above one, one two-particle test and a locally bounded
unprepared survival trace are equivalent to the full Born modulus. -/
theorem bounded_and_two_iff (A : Response) {u v : ℕ → ℝ} (hu : positive u) (hv : positive v) (p : Nat.Primes)
    {a b : Duration} (above : 1<a.val) (ab : a<b) :
    passes A u v p 2 ∧ boundedTrace A a b ↔ UniversalResponse.born A.val := by
  constructor
  · rintro ⟨test,bound⟩
    have power := scalar_of_bounded A ab bound
    have fixed : logAction A (Real.log 2)=Real.log 2 := by
      rw [action_apply,Real.exp_log (by norm_num : (0:ℝ)<2),(two_iff A hu hv p).mp test]
    have eqn := (power (Real.log 2)).symm.trans fixed
    exact born_of_unit_slope A power (mul_right_cancel₀ (Real.log_pos one_lt_two).ne' (eqn.trans (one_mul _).symm))
  · intro law
    exact ⟨((born_iff_two_and_time A hu hv p p).mpr law).1,bounded_of_born A law above⟩

#print axioms scalar_of_bounded
#print axioms bounded_of_born
#print axioms bounded_and_two_iff

end GaloisForLFunctions.ArithmeticPositiveDuality.PrimeGas.OccupationRefinement.PacketCalibration
