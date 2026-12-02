import GaloisForLFunctions.ArithmeticPositiveDuality.PrimeGas.OccupationRefinement.PacketCalibration.BoundedTrace
import GaloisForLFunctions.ArithmeticPositiveDuality.PrimeGas.OccupationRefinement.NormalizedTrace.Partition

/-! # An interval of zeta traces characterizes the critical modulus without a power-law assumption -/

noncomputable section

namespace GaloisForLFunctions.ArithmeticPositiveDuality.PrimeGas.OccupationRefinement.PacketCalibration

open ModeCapacities PacketReadout NormalizedTrace ContinuousLinearMap

private def exponent (A : Response) : ℂ := ((logAction A 1/2:ℝ):ℂ)

private theorem twice_exponent (A : Response) : 2*(exponent A).re=logAction A 1 := by
  rw [exponent,Complex.ofReal_re]; ring

/-- Arbitrary phases disappear from the normalized survival measurement when the
squared amplitudes have the same real power. -/
private theorem power_population (A : Response) (power : scalar A) (t : TraceTime) (n : ℕ+) :
    population A (duration t) n=NormalizedTrace.population (2*(exponent A).re) t n := by
  let u := emit t.val
  let v := survive t.val
  let σ := exponent A
  have hu : positive u := emit_pos (duration t).property
  have hv : positive v := survive_pos t.val
  have weights (a b : ℕ+) : W A (branch u v a.val b.val)=‖NormalizedTime.raw σ t.val a b‖^2 := by
    change _=‖kernel σ u v a b‖^2
    rw [kernel_norm _ hu hv,weight_from_action A (branch_pos hu hv a b),power,Real.rpow_def_of_pos (branch_pos hu hv a b),
      show 2*σ.re=logAction A 1 from twice_exponent A,mul_comm]
  have mass (m : ℕ+) : LossChannel.mass (UniversalResponse.routing A.val u v) m=LossChannel.mass (NormalizedTime.raw σ t.val) m := by
    apply Finset.sum_congr rfl
    intro i _
    exact (raw_weight A hu hv _ _).trans (weights _ _)
  calc
    _ = W A (branch u v (1:ℕ+).val n.val)/LossChannel.mass (UniversalResponse.routing A.val u v) (1*n) :=
      device_probability A hu hv 1 n
    _ = ‖NormalizedTime.raw σ t.val 1 n‖^2/LossChannel.mass (NormalizedTime.raw σ t.val) (1*n) := by rw [weights,mass]
    _ = ‖NormalizedTime.calibrated σ (duration t) 1 n‖^2 :=
      (NormalizedTime.gained_probability (NormalizedTime.calibrated_isometric σ (duration t)) 1 n).symm
    _ = _ := calibrated_population σ t n

/-- For a scalar response one zeta measurement identifies the slope, including
trace-class membership and arbitrary sequential phases. -/
private theorem unit_of_zeta (A : Response) (power : scalar A) (t : TraceTime)
    (cls : (survivalOperator A zeroPrep (duration t)).IsTraceClass)
    (zeta : opTrace (survivalOperator A zeroPrep (duration t))=riemannZeta (t.val:ℂ)) : logAction A 1=1 := by
  let σ := exponent A
  have terms : thermalTerm A zeroPrep (duration t)=contribution zeroPrep.val (2*σ.re) t :=
    funext fun n => congrArg (fun w => boltzmann zeroPrep.val n*w) (power_population A power t n)
  have sum := (trace_domain A (duration t) zeroPrep).mp cls
  rw [terms] at sum
  have old : (NormalizedTrace.measured unprepared σ t).IsTraceClass :=
    (NormalizedTrace.trace_domain _ _ _).mpr ((summable_iff zeroPrep.property _ t).mp sum)
  have trace := trace_sum A (duration t) zeroPrep cls
  rw [terms] at trace
  have eqn : opTrace (NormalizedTrace.measured unprepared σ t)=riemannZeta (t.val:ℂ) :=
    (measured_trace unprepared σ t old).trans (trace.symm.trans zeta)
  have line := (unprepared_zeta_iff t σ).mp ⟨old,eqn⟩
  have twice : 2*σ.re=logAction A 1 := twice_exponent A
  rw [line] at twice
  linarith only [twice]

/-- The measured positive operator is trace class and its trace is the ordinary zeta value. -/
def readsZeta (A : Response) (t : Duration) :=
  (survivalOperator A zeroPrep t).IsTraceClass ∧ opTrace (survivalOperator A zeroPrep t)=riemannZeta (t.val:ℂ)

/-- Born weights give the ordinary zeta trace at every positive time above one. -/
theorem born_zeta (A : Response) (law : UniversalResponse.born A.val) (t : Duration) (above : 1<t.val) :
    readsZeta A t := by
  have h := trace_of_population A t (born_population A law t) zeroPrep
  simp only [zeroPrep,zero_add] at h
  exact ⟨h.1.mpr above,h.2 above⟩

/-- At a scalar response, one absolutely calibrated trace fixes the full modulus. -/
theorem scalar_reading_iff (A : Response) (power : scalar A) {t : Duration} (time : 1<t.val) :
    readsZeta A t ↔ UniversalResponse.born A.val :=
  ⟨fun ⟨cls,eqn⟩ => born_of_unit_slope A power (unit_of_zeta A power ⟨t.val,time⟩ cls eqn),
    fun law => born_zeta A law t time⟩

/-- Local boundedness and one absolute zeta reading suffice, with no prescribed exponent. -/
theorem one_zeta_and_bound_iff (A : Response) {a b t : Duration} (above : 1<a.val) (ab : a<b)
    (time : 1<t.val) : boundedTrace A a b ∧ readsZeta A t ↔ UniversalResponse.born A.val := by
  constructor
  · rintro ⟨bound,reading⟩
    exact (scalar_reading_iff A (scalar_of_bounded A ab bound) time).mp reading
  · intro law
    exact ⟨bounded_of_born A law above,born_zeta A law t time⟩

/-- At time two the single absolute trace required by the local bound is π²/6. -/
theorem basel_and_bound_iff (A : Response) {a b : Duration} (above : 1<a.val) (ab : a<b) :
    let t : Duration := ⟨2,by norm_num⟩
    (boundedTrace A a b ∧ (survivalOperator A zeroPrep t).IsTraceClass ∧
      opTrace (survivalOperator A zeroPrep t)=(Real.pi:ℂ)^2/6) ↔ UniversalResponse.born A.val := by
  let t : Duration := ⟨2,by norm_num⟩
  have criterion := one_zeta_and_bound_iff A above ab (show 1<t.val by norm_num [t])
  simpa only [readsZeta,t,Complex.ofReal_ofNat,riemannZeta_two] using criterion

/-- Full agreement with the Riemann zeta function on any real time interval above one
is equivalent to the Born weight on every share of the quantum system. -/
theorem zeta_interval_iff (A : Response) {a b : Duration} (above : 1<a.val) (ab : a<b) :
    (∀ t∈Set.Ioo a b, readsZeta A t) ↔ UniversalResponse.born A.val := by
  refine ⟨?_,fun law t ht => born_zeta A law t (above.trans ht.1)⟩
  intro reads
  obtain ⟨m,am,mb⟩ := exists_between (show a.val<b.val from ab)
  let mid : Duration := ⟨m,a.property.trans am⟩
  have bound : boundedTrace A a b := by
    refine ⟨∑' n : ℕ+, boltzmann a.val n,?_⟩
    intro t ht
    have later := above.trans (show a.val<t.val from ht.1)
    obtain ⟨cls,eqn⟩ := reads t ht
    refine ⟨cls,?_⟩
    rw [eqn,←tsum_boltzmann later,Complex.ofReal_re]
    exact ((summable_boltzmann_iff _).mpr later).tsum_le_tsum
      (fun n => boltzmann_antitone n (show a.val≤t.val from ht.1.le)) ((summable_boltzmann_iff _).mpr above)
  exact (one_zeta_and_bound_iff A above ab (show 1 < mid.val from above.trans am)).mp ⟨bound,reads mid ⟨am,mb⟩⟩

/-- The homogeneous complex amplitude on all positive shares. -/
def homogeneous (s : ℂ) : Response :=
  ⟨CoherentRay.power s,fun _ hx _ hy => CoherentRay.power_mul s hx.1 hy.1,Complex.exp_ne_zero _⟩

/-- A homogeneous amplitude gives the Born weights precisely on the critical line. -/
theorem homogeneous_born_iff (s : ℂ) : UniversalResponse.born (homogeneous s).val ↔ s.re=1/2 := by
  have one : positive (fun _ : ℕ => (1:ℝ)) := fun _ => zero_lt_one
  constructor
  · intro law
    exact (conserving_iff s one one).mp (UniversalResponse.conserving_of_born law _ _ one one)
  · intro line
    exact (UniversalResponse.conserving_iff_born _ (homogeneous s).property.1).mp
      (fun _ _ hu hv => (conserving_iff s hu hv).mpr line)

/-- For complex power amplitudes the measured zeta law on an interval is exactly
the critical line. The argument of the amplitude remains unrestricted. -/
theorem critical_line_iff (s : ℂ) {a b : Duration} (above : 1<a.val) (ab : a<b) :
    (∀ t∈Set.Ioo a b, readsZeta (homogeneous s) t) ↔ s.re=1/2 :=
  (zeta_interval_iff _ above ab).trans (homogeneous_born_iff s)

#print axioms scalar_reading_iff
#print axioms homogeneous_born_iff
#print axioms one_zeta_and_bound_iff
#print axioms basel_and_bound_iff
#print axioms zeta_interval_iff
#print axioms critical_line_iff

end GaloisForLFunctions.ArithmeticPositiveDuality.PrimeGas.OccupationRefinement.PacketCalibration
