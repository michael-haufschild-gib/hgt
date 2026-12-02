import GaloisForLFunctions.ArithmeticPositiveDuality.PrimeGas.OccupationRefinement.EnergyTomography.Observation

/-! # Finite-accuracy recovery at a fixed temperature and time -/

noncomputable section

namespace GaloisForLFunctions.ArithmeticPositiveDuality.PrimeGas.OccupationRefinement.EnergyTomography

open Filter Set ModeCapacities PacketReadout PacketCalibration ScheduledOdds NormalizedTrace
open scoped Topology

private def tolerance (N : ℕ) : ℝ := 1 / ((N:ℝ)+1)

private theorem tol_pos (N : ℕ) : 0 < tolerance N := one_div_pos.mpr (by positivity)

private theorem tol_anti : Antitone tolerance := by
  intro i j le
  apply one_div_le_one_div_of_le (by positivity)
  exact add_le_add_left (by exact_mod_cast le) _

/-- Given a desired accuracy on any prime or composite, finitely many noisy moments
give that accuracy simultaneously for every pair of bounded population profiles. -/
theorem finite_recovery (b : TraceTemperature) (m : ℕ+) (ε : Set.Ioi (0:ℝ)) :
    ∃ N : ℕ, ∃ η : ℝ, 0 < η ∧ ∀ u v : Population,
      (∀ k ≤ N, |moment b u k - moment b v k| ≤ η) → |(u m).val-(v m).val| < ε.val := by
  let K := {x : Population × Population | ε.val ≤ |(x.1 m).val - (x.2 m).val|}
  have ev : Continuous (fun u : Population => u m) := continuous_apply m
  have eval : Continuous (fun u : Population => (u m).val) := continuous_subtype_val.comp ev
  have compact : IsCompact K :=
    (isClosed_le continuous_const ((eval.comp continuous_fst).sub (eval.comp continuous_snd)).abs).isCompact
  let U (N : ℕ) := ⋃ k : Fin (N+1), {x : Population × Population |
    tolerance N < |moment b x.1 k.val - moment b x.2 k.val|}
  have opens (N : ℕ) : IsOpen (U N) := by
    apply isOpen_iUnion
    intro k
    have h := moment_continuous b k.val
    exact isOpen_lt continuous_const ((h.comp continuous_fst).sub (h.comp continuous_snd)).abs
  have mono : Monotone U := by
    intro i j le x hx
    obtain ⟨k,hk⟩ := mem_iUnion.mp hx
    exact mem_iUnion.mpr ⟨⟨k.val,k.isLt.trans_le (Nat.succ_le_succ le)⟩,(tol_anti le).trans_lt hk⟩
  have cover : K ⊆ ⋃ N, U N := by
    intro x hx
    have different : moment b x.1 ≠ moment b x.2 := by
      intro same
      have eqn := congrArg Subtype.val (congrFun (moment_injective b same) m)
      change ε.val ≤ |(x.1 m).val - (x.2 m).val| at hx
      rw [eqn,sub_self,abs_zero] at hx
      exact (show 0 < ε.val from ε.property).not_ge hx
    obtain ⟨k,hk⟩ := not_forall.mp (fun h => different (funext h))
    have positive := abs_pos.mpr (sub_ne_zero.mpr hk)
    obtain ⟨j,small⟩ := exists_nat_one_div_lt positive
    refine mem_iUnion.mpr ⟨max k j,mem_iUnion.mpr ⟨⟨k,Nat.lt_succ_of_le (le_max_left _ _)⟩,?_⟩⟩
    exact (tol_anti (le_max_right k j)).trans_lt small
  obtain ⟨N,bound⟩ := compact.elim_directed_cover U opens cover mono.directed_le
  refine ⟨N,tolerance N,tol_pos N,?_⟩
  intro u v close
  by_contra! far
  obtain ⟨k,hk⟩ := mem_iUnion.mp (bound (show (u,v) ∈ K from far))
  exact hk.not_ge (close k.val (Nat.le_of_lt_succ k.isLt))

private def state (t : Duration) := SquareTest.rayState (firstPrime t) 1

private def exponentAt (t : Duration) (r : ℝ) := Real.log (1/r-1) / (2*logOdds (firstPrime t) t)

private theorem prime_response (s : ℂ) (t : Duration) :
    (surviving (homogeneous s) t (state t)).val = PacketCalibration.probability ((2*s.re)*logOdds (firstPrime t) t) := by
  change reading (homogeneous s) (firstPrime t) t = _
  rw [reading_from_action,power_action]

/-- The selected prime has nonzero log odds, so its exact survival probability determines the exponent. -/
private theorem recover_exponent (s : ℂ) (t : Duration) :
    exponentAt t (surviving (homogeneous s) t (state t)).val = s.re := by
  rw [prime_response,exponentAt,PacketCalibration.probability,one_div_one_div,add_sub_cancel_left,Real.log_exp]
  apply (div_eq_iff (mul_ne_zero (by norm_num) (first_unbalanced t))).mpr
  ring

private theorem inverse_continuous (s : ℂ) (t : Duration) :
    ContinuousAt (exponentAt t) (surviving (homogeneous s) t (state t)).val := by
  rw [prime_response]
  let x := (2*s.re)*logOdds (firstPrime t) t
  have pos : 0 < PacketCalibration.probability x := one_div_pos.mpr (add_pos zero_lt_one (Real.exp_pos _))
  have logarg : 1/PacketCalibration.probability x-1 ≠ 0 := by
    rw [PacketCalibration.probability,one_div_one_div,add_sub_cancel_left]
    exact (Real.exp_pos _).ne'
  unfold exponentAt
  exact (((continuousAt_const.div continuousAt_id pos.ne').sub_const 1).log logarg).div_const _

/-- A finite set of noisy energy readings distinguishes a prescribed exponent from
every exponent whose real part differs by at least the requested accuracy. -/
theorem finite_exponent (b : TraceTemperature) (t : Duration) (w : ℂ) (δ : Set.Ioi (0:ℝ)) :
    ∃ N : ℕ, ∃ η : ℝ, 0 < η ∧ ∀ s : ℂ,
      (∀ k ≤ N, |measured (homogeneous s) t b k - measured (homogeneous w) t b k| ≤ η) →
      |s.re-w.re| < δ.val := by
  let v := surviving (homogeneous w) t
  obtain ⟨ε,pos,accurate⟩ := Metric.continuousAt_iff.mp (inverse_continuous w t) δ.val δ.property
  obtain ⟨N,η,positive,recover⟩ := finite_recovery b (state t) ⟨ε,pos⟩
  refine ⟨N,η,positive,?_⟩
  intro s close
  have good := recover (surviving (homogeneous s) t) v (by simpa only [v,←measured_eq] using close)
  have estimate := accurate (show dist (surviving (homogeneous s) t (state t)).val (v (state t)).val < ε from good)
  simpa only [v,recover_exponent,Real.dist_eq] using estimate

private theorem at_line (s : ℂ) (line : s.re = 1/2) (t : Duration) :
    surviving (homogeneous s) t = ordinary t :=
  funext fun n => Subtype.ext (born_population _ ((homogeneous_born_iff s).mpr line) t n)

private theorem zeta_error (A : Response) (b : TraceTemperature) (t : Duration) (k : ℕ) :
    ‖(-1:ℂ)^k * (measured A t b k : ℂ) - iteratedDeriv k riemannZeta ((b.val+t.val : ℝ) : ℂ)‖ =
      |measured A t b k - moment b (ordinary t) k| := by
  rw [reference,←mul_sub,←Complex.ofReal_sub,norm_mul,norm_pow,norm_neg,norm_one,one_pow,
    one_mul,Complex.norm_real,Real.norm_eq_abs]

/-- One preparation and finitely many energy moments separate the ordinary gas from all
real exponents at distance at least δ from the critical line, with a positive tolerance. -/
theorem finite_critical (b : TraceTemperature) (t : Duration) (δ : Set.Ioi (0:ℝ)) :
    ∃ N : ℕ, ∃ η : ℝ, 0 < η ∧ ∀ s : ℂ,
      (∀ k ≤ N, ‖(-1:ℂ)^k * (measured (homogeneous s) t b k : ℂ) -
        iteratedDeriv k riemannZeta ((b.val+t.val : ℝ) : ℂ)‖ ≤ η) →
      |s.re-1/2| < δ.val := by
  let w : ℂ := ((1/2 : ℝ) : ℂ)
  obtain ⟨N,η,pos,separate⟩ := finite_exponent b t w δ
  refine ⟨N,η,pos,fun s close => separate s ?_⟩
  intro k hk
  have observed := close k hk
  rw [zeta_error] at observed
  simpa only [measured_eq,at_line w rfl] using observed

/-- The full energy readings equal the signed zeta derivatives at one fixed temperature
and one fixed positive time precisely on the probability-conserving line. -/
theorem fixed_temperature_criterion (s : ℂ) (b : TraceTemperature) (t : Duration) :
    (∀ k : ℕ, (-1:ℂ)^k * (measured (homogeneous s) t b k : ℂ) =
      iteratedDeriv k riemannZeta ((b.val+t.val : ℝ) : ℂ)) ↔ s.re = 1/2 := by
  constructor
  · intro equal
    have same : moment b (surviving (homogeneous s) t) = moment b (ordinary t) := by
      funext k
      have hk := equal k
      rw [reference,measured_eq] at hk
      exact Complex.ofReal_injective (mul_left_cancel₀ (pow_ne_zero _ (by norm_num : (-1:ℂ) ≠ 0)) hk)
    have profiles := moment_injective b same
    have prime := congrArg Subtype.val (congrFun profiles (state t))
    change reading (homogeneous s) (firstPrime t) t = boltzmann t.val (state t) at prime
    rw [state,prime_weight] at prime
    exact ((prime_matches_iff _ _ _).mp prime).resolve_right (first_unbalanced t)
  · intro line k
    rw [reference,measured_eq,at_line s line]

#print axioms finite_recovery
#print axioms finite_exponent
#print axioms finite_critical
#print axioms fixed_temperature_criterion

end GaloisForLFunctions.ArithmeticPositiveDuality.PrimeGas.OccupationRefinement.EnergyTomography
