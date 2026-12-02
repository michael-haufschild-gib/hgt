import GaloisForLFunctions.ArithmeticPositiveDuality.PrimeGas.OccupationRefinement.PacketCalibration.BoundedTrace

/-! # A one-sided survival bound on one time window identifies the critical modulus -/

noncomputable section

namespace GaloisForLFunctions.ArithmeticPositiveDuality.PrimeGas.OccupationRefinement.PacketCalibration

open PacketReadout ModeCapacities UniversalResponse

private theorem born_of_fixed (A : PacketReadout.Response) (fixed : ∀ e, logAction A e=e) : born A.val := by
  intro x hx
  exact (W_share A hx).symm.trans ((weight_from_action A hx.1).trans ((congrArg Real.exp (fixed (Real.log x))).trans (Real.exp_log hx.1)))

/-- Failure of the Born law after two-particle grouping makes the measured log odds
hit every open energy interval during every open time window. -/
theorem energy_in_window (A : PacketReadout.Response) {u v : ℕ → ℝ} (hu : positive u) (hv : positive v)
    (p : Nat.Primes) (test : passes A u v p 2) (different : ¬born A.val)
    (q : Nat.Primes) {a b : Duration} (ab : a<b) {l r : ℝ} (lr : l<r) :
    ∃ t∈Set.Ioo a b, logAction A (logOdds q t)∈Set.Ioo l r := by
  have two := (two_iff A hu hv p).mp test
  have E : 0<Real.log 2 := Real.log_pos one_lt_two
  have fixed : logAction A (Real.log 2)=Real.log 2 := by
    rw [action_apply,Real.exp_log (by norm_num : (0:ℝ)<2),two]
  obtain ⟨z,moves⟩ : ∃ z, logAction A z≠z := by
    by_contra! h
    exact different (born_of_fixed A h)
  obtain ⟨e,domain,codomain⟩ := graph_in_window (logAction A) E.ne' fixed moves (clock_strict q ab) lr
  obtain ⟨t,eqn⟩ := clock_onto q e
  rw [←eqn] at domain codomain
  exact ⟨t,⟨(clock_strict q).lt_iff_lt.mp domain.1,(clock_strict q).lt_iff_lt.mp domain.2⟩,codomain⟩

/-- If two particles group correctly but the Born law fails, survival on any one prime
reaches every open band of probabilities in every open window of positive times. -/
theorem every_probability_band (A : PacketReadout.Response) {u v : ℕ → ℝ} (hu : positive u) (hv : positive v)
    (p : Nat.Primes) (test : passes A u v p 2) (different : ¬born A.val)
    (q : Nat.Primes) {a b : Duration} (ab : a<b) {r s : Probability} (rs : r<s) :
    ∃ t∈Set.Ioo a b, reading A q t∈Set.Ioo r.val s.val := by
  have order : target s<target r := by
    apply probability_anti.lt_iff_gt.mp
    simpa only [probability_target] using (show r.val<s.val from rs)
  obtain ⟨t,ht,codomain⟩ := energy_in_window A hu hv p test different q ab order
  refine ⟨t,ht,?_⟩
  rw [reading_from_action]
  exact ⟨(probability_target r).symm.trans_lt (probability_anti codomain.2),
    (probability_anti codomain.1).trans_eq (probability_target s)⟩

/-- Throughout the window the observed survival stays away from at least one extreme. -/
def oneSided (A : PacketReadout.Response) (q : Nat.Primes) (a b : Duration) :=
  ∃ r : Probability, (∀ t∈Set.Ioo a b, r.val≤reading A q t) ∨ (∀ t∈Set.Ioo a b, reading A q t≤r.val)

/-- One two-particle test and either one-sided bound are necessary and sufficient.
The time window, apparatus settings and species are arbitrary. -/
theorem window_iff_born (A : PacketReadout.Response) {u v : ℕ → ℝ} (hu : positive u) (hv : positive v)
    (p q : Nat.Primes) {a b : Duration} (ab : a<b) :
    passes A u v p 2 ∧ oneSided A q a b ↔ born A.val := by
  constructor
  · rintro ⟨test,r,lower|upper⟩
    · by_contra wrong
      let s : Probability := ⟨r.val/2,half_pos r.property.1,(half_lt_self r.property.1).trans r.property.2⟩
      obtain ⟨t,ht,out⟩ := every_probability_band A hu hv p test wrong q ab (show s<r from half_lt_self r.property.1)
      exact out.2.not_ge (lower t ht)
    · by_contra wrong
      obtain ⟨y,ry,hy⟩ := exists_between r.property.2
      let s : Probability := ⟨y,r.property.1.trans ry,hy⟩
      obtain ⟨t,ht,out⟩ := every_probability_band A hu hv p test wrong q ab (show r<s from ry)
      exact out.1.not_ge (upper t ht)
  · intro law
    have tests := (born_iff_two_and_time A hu hv p q).mpr law
    have fixed (t : Duration) : reading A q t=survive t.val q.val := by
      let x := NormalizedTime.odds q t.val
      have pos : 0<x := NormalizedTime.odds_pos q t
      have wt : W A x=x := by
        let d := 1+x
        have den : 0<d := add_pos zero_lt_one pos
        have l : x/d∈Shares := ⟨div_pos pos den,(div_le_one den).mpr (le_add_of_nonneg_left zero_le_one)⟩
        have h : 1/d∈Shares := ⟨one_div_pos.mpr den,(div_le_one den).mpr (le_add_of_nonneg_right pos.le)⟩
        have weight (w : ℝ) (hw : w∈Shares) : ReferenceDuration.weight A.val w=w := law w hw
        change ReferenceDuration.weight A.val (x/d)/ReferenceDuration.weight A.val (1/d)=x
        rw [weight _ l,weight _ h,div_div_div_cancel_right₀ den.ne',div_one]
      rw [reading_from_action,action_apply,logOdds,Real.exp_log pos,show W A (NormalizedTime.odds q t.val)=_ from wt]
      exact ordinary_reading q t
    have inside : survive a.val q.val∈Set.Ioo (0:ℝ) 1 := ⟨survive_pos a.val q,sub_pos.mp (emit_pos a.property q)⟩
    refine ⟨tests.1,⟨_,inside⟩,Or.inr ?_⟩
    intro t ht
    exact (fixed t).trans_le (((ordinary_reading q t).symm.trans_le
      (probability_anti (clock_strict q ht.1)).le).trans_eq (ordinary_reading q a))

/-- A uniform bound for finite packet traces of just one species. -/
def boundedPackets (A : PacketReadout.Response) (p : Nat.Primes) (a b : Duration) :=
  ∃ M : ℝ, ∀ t∈Set.Ioo a b, ∀ N, packetTrace A p t N≤M

private theorem packets_of_born (A : PacketReadout.Response) (law : born A.val) (p : Nat.Primes) (a b : Duration) :
    boundedPackets A p a b := by
  let x := survive a.val p.val
  have pos : 0<x := survive_pos a.val p
  have small : x<1 := sub_pos.mp (emit_pos a.property p)
  have sum := summable_geometric_of_lt_one pos.le small
  have geometric (k : ℕ) : NormalizedTrace.boltzmann a.val (SquareTest.rayState p k)=x^k := by
    change Real.exp (-a.val*Real.log ((p.val^k:ℕ):ℝ))=(Real.exp (-a.val*Real.log (p.val:ℝ)))^k
    rw [Nat.cast_pow,Real.log_pow,←Real.exp_nat_mul]
    congr 1
    ring
  refine ⟨∑' k : ℕ, x^k,?_⟩
  intro t ht N
  calc
    _ ≤ ∑ k∈Finset.range N, x^k := by
      apply Finset.sum_le_sum
      intro k _
      exact (born_population A law t (SquareTest.rayState p k)).trans_le
        ((NormalizedTrace.boltzmann_antitone _ (show a.val≤t.val from ht.1.le)).trans_eq (geometric k))
    _ ≤ _ := sum.sum_le_tsum _ (fun k _ => pow_nonneg pos.le k)

/-- Even below the full-gas trace threshold, finite packet traces of one species
and one grouping test characterize the Born law. -/
theorem single_species_bound_iff (A : PacketReadout.Response) {u v : ℕ → ℝ} (hu : positive u) (hv : positive v)
    (p q : Nat.Primes) {a b : Duration} (ab : a<b) :
    passes A u v p 2 ∧ boundedPackets A q a b ↔ born A.val := by
  constructor
  · rintro ⟨two,M,bound⟩
    by_contra wrong
    obtain ⟨N,large⟩ := exists_nat_gt M
    obtain ⟨L,above⟩ := low_energy_packets A N large
    obtain ⟨t,ht,low⟩ := energy_in_window A hu hv p two wrong q ab (sub_lt_self L zero_lt_one)
    exact (above q t low.2).not_ge (bound t ht N)
  · intro law
    exact ⟨((born_iff_two_and_time A hu hv p q).mpr law).1,packets_of_born A law q a b⟩

#print axioms every_probability_band
#print axioms window_iff_born
#print axioms single_species_bound_iff

end GaloisForLFunctions.ArithmeticPositiveDuality.PrimeGas.OccupationRefinement.PacketCalibration
