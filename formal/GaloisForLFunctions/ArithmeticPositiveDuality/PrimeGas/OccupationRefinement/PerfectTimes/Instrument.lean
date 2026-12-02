import GaloisForLFunctions.ArithmeticPositiveDuality.PrimeGas.OccupationRefinement.PacketCalibration.SurvivalTrace

/-! # Matching quantum amplitudes on a proper rational space of observed energies -/

noncomputable section

namespace GaloisForLFunctions.ArithmeticPositiveDuality.PrimeGas.OccupationRefinement.PerfectTimes

open ModeCapacities PacketReadout PacketCalibration

/-- Equality of all positive raw amplitudes passes through the same column normalization
to equality of the quantum instruments on every input wave. -/
theorem agrees_of_fixed_branches (T : ℝ →ₗ[ℚ] ℝ) (t : Duration)
    (fixed : ∀ a b : ℕ+, let x := branch (emit t.val) (survive t.val) a.val b.val
      T (Real.log x) = Real.log x) : agreesAt (fromAction T) t := by
  let u := emit t.val
  let v := survive t.val
  have raw : UniversalResponse.routing (fromAction T).val u v = kernel squareRoot.val u v := by
    funext a b
    let x := branch u v a.val b.val
    change (Real.exp (T (Real.log x)/2) : ℂ) = Complex.exp ((1/2 : ℂ) * (Real.log x : ℂ))
    rw [show T (Real.log x) = Real.log x from fixed a b, Complex.ofReal_exp]
    congr 1
    push_cast
    ring
  have kernelEq : device (fromAction T) u v = kernel squareRoot.val u v := by
    rw [device, raw, NormalizedTime.gain_on_line _ (emit_pos t.property) (survive_pos t.val) squareRoot.property]
  apply LinearIsometry.ext
  intro f
  apply lp.ext
  funext d
  exact (time_apply _ t f d).trans ((congrArg (fun K => CoassociativeSplitting.wave K f d) kernelEq).trans
    (ModeCapacities.instrument_apply squareRoot t f d).symm)

/-- Every value fixed by a rational map with nontrivial kernel has a dense fiber,
even after deleting the point at which the ordinary device gives that same value. -/
private theorem other_preimage (T : ℝ →ₗ[ℚ] ℝ) {h w a b : ℝ} (nh : h ≠ 0) (zero : T h = 0)
    (fixed : T w = w) (ab : a < b) : ∃ z ∈ Set.Ioo a b, z ≠ w ∧ T z = w := by
  have meet {u v : ℝ} (uv : u < v) : ∃ z ∈ Set.Ioo u v, T z = w := by
    obtain ⟨q, hit⟩ := rational_step w nh uv
    refine ⟨w + (q : ℝ)*h, hit, ?_⟩
    change T (w + q • h) = w
    rw [map_add, map_smul, zero, smul_zero, add_zero, fixed]
  obtain ⟨m, am, mb⟩ := exists_between ab
  rcases le_total w m with low | high
  · obtain ⟨z, hz, eqn⟩ := meet mb
    exact ⟨z, ⟨am.trans hz.1, hz.2⟩, (low.trans_lt hz.1).ne', eqn⟩
  · obtain ⟨z, hz, eqn⟩ := meet am
    exact ⟨z, ⟨hz.1, hz.2.trans mb⟩, (hz.2.trans_le high).ne, eqn⟩

/-- The Born modulus fixes the energy response on the entire real line. Values on
nonpositive energies are physical shares, and additivity determines their negatives. -/
theorem born_iff_fixed_action (A : Response) : UniversalResponse.born A.val ↔ ∀ e, logAction A e = e := by
  constructor
  · intro law
    have fixed (e : ℝ) (he : e ≤ 0) : logAction A e = e := by
      have share : Real.exp e ∈ UniversalResponse.Shares := ⟨Real.exp_pos _, Real.exp_le_one_iff.mpr he⟩
      have weight : ReferenceDuration.weight A.val (Real.exp e) = Real.exp e := law _ share
      rw [action_apply, W_share A share, weight, Real.log_exp]
    intro e
    rcases le_total e 0 with neg | pos
    · exact fixed e neg
    · simpa only [map_neg, neg_inj] using fixed (-e) (neg_nonpos.mpr pos)
  · intro fixed x hx
    change ReferenceDuration.weight A.val x = x
    rw [← W_share A hx, weight_from_action A hx.1, fixed, Real.exp_log hx.1]

/-- A proper span permits exact full-instrument agreement on the schedule and dense
alternative one-particle probabilities, simultaneously for every prime. -/
theorem instrument_of_proper_span (V : Submodule ℚ ℝ) (proper : V ≠ ⊤) (S : Set Duration) (D : Set Probability)
    (primes : ∀ p : Nat.Primes, Real.log (p.val : ℝ) ∈ V)
    (branches : ∀ t ∈ S, ∀ a b : ℕ+, Real.log (branch (emit t.val) (survive t.val) a.val b.val) ∈ V)
    (odds : ∀ t ∈ S, ∀ p, logOdds p t ∈ V) (targets : ∀ r ∈ D, target r ∈ V) :
    ∃ A : Response, ¬ UniversalResponse.born A.val ∧ (∀ u v, positive u → positive v → composes A u v) ∧
      (∀ t ∈ S, agreesAt A t) ∧ alternativeReadings A S D := by
  obtain ⟨h, outside⟩ := SetLike.exists_not_mem_of_ne_top V proper rfl
  obtain ⟨T, fixed, zero⟩ := prescribe LinearMap.id V outside 0
  have nh : h ≠ 0 := fun e => outside (e.symm ▸ V.zero_mem)
  have fixes {x : ℝ} (hx : x ∈ V) : T x = x := fixed x hx
  have primeSpan : primeLogFullSpan ≤ V := Submodule.span_le.mpr (Set.range_subset_iff.mpr primes)
  have law : rationalLaw (fromAction T) := (fixes_span_iff _).mpr
    (fun x hx => (action_from_linear T x).trans (fixes (primeSpan hx)))
  have wrong : ¬ UniversalResponse.born (fromAction T).val := by
    intro born
    have fixedH := (born_iff_fixed_action _).mp born h
    rw [action_from_linear, zero] at fixedH
    exact nh fixedH.symm
  refine ⟨fromAction T, wrong, fun _ _ hu hv => (composition_iff _ hu hv).mpr law, ?_, ?_⟩
  · exact fun t ht => agrees_of_fixed_branches T t (fun a b => fixes (branches t ht a b))
  · intro r hr p a b hab
    obtain ⟨e, he, other, hit⟩ := other_preimage T nh zero (fixes (targets r hr)) (clock_strict p hab)
    obtain ⟨t, rfl⟩ := clock_onto p e
    refine ⟨t, ⟨(clock_strict p).lt_iff_lt.mp he.1, (clock_strict p).lt_iff_lt.mp he.2⟩,
      fun ht => other ((fixes (odds t ht p)).symm.trans hit), ?_, ?_⟩
    · rw [reading_from_action, action_from_linear, hit, probability_target]
    · exact fun eqn => other (probability_anti.injective
        ((ordinary_reading p t).trans (eqn.trans (probability_target r).symm)))

#print axioms born_iff_fixed_action
#print axioms agrees_of_fixed_branches
#print axioms instrument_of_proper_span

end GaloisForLFunctions.ArithmeticPositiveDuality.PrimeGas.OccupationRefinement.PerfectTimes
