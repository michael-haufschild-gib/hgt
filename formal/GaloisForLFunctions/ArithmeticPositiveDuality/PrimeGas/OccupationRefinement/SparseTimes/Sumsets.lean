import GaloisForLFunctions.ArithmeticPositiveDuality.PrimeGas.OccupationRefinement.PacketCalibration.ZetaInterval

/-! # Bounded survival traces on schedules whose log odds fill an interval under addition -/

noncomputable section

namespace GaloisForLFunctions.ArithmeticPositiveDuality.PrimeGas.OccupationRefinement.SparseTimes

open ModeCapacities PacketReadout PacketCalibration NormalizedTrace ContinuousLinearMap Finset

/-- One bound on the full positive survival trace over a set of observation times. -/
def boundedOn (A : Response) (S : Set Duration) :=
  ∃ M : ℝ, ∀ t ∈ S, (survivalOperator A zeroPrep t).IsTraceClass ∧
    (opTrace (survivalOperator A zeroPrep t)).re ≤ M

/-- Sums of a fixed number of samples cover a nonempty open interval. -/
def thickSums (E : Set ℝ) :=
  ∃ (k : ℕ) (a b : ℝ), a < b ∧ ∀ z ∈ Set.Ioo a b,
    ∃ f : Fin k → ℝ, (∀ i, f i ∈ E) ∧ ∑ i, f i = z

theorem thick_of_pair {E : Set ℝ} {a b : ℝ} (ab : a < b)
    (cover : ∀ z ∈ Set.Ioo a b, ∃ u ∈ E, ∃ v ∈ E, u + v = z) : thickSums E := by
  refine ⟨2, a, b, ab, ?_⟩
  intro z hz
  obtain ⟨u, hu, v, hv, eqn⟩ := cover z hz
  refine ⟨![u,v], ?_, ?_⟩
  · intro i
    fin_cases i
    · exact hu
    · exact hv
  · simpa only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.head_cons] using eqn

/-- Finite packets bound the additive response from below on each sampled energy.
The same bound adds across samples, ruling out every nonscalar response. -/
theorem scalar_of_sumset (A : Response) (p : Nat.Primes) {S : Set Duration}
    (cap : boundedOn A S) (rich : thickSums (logOdds p '' S)) : scalar A := by
  obtain ⟨M, bound⟩ := cap
  obtain ⟨N, large⟩ := exists_nat_gt M
  obtain ⟨L, exceed⟩ := low_energy_packets A N large
  have lower (x : ℝ) (hx : x ∈ logOdds p '' S) : L ≤ logAction A x := by
    obtain ⟨t, ht, rfl⟩ := hx
    apply le_of_not_gt
    intro low
    obtain ⟨cls, up⟩ := bound t ht
    exact (exceed p t low).not_ge ((packet_le_trace A p t N cls).trans up)
  obtain ⟨k, a, b, ab, cover⟩ := rich
  by_contra nonlinear
  obtain ⟨z, inside, tooLow⟩ := arbitrarily_low (logAction A) nonlinear ab ((k : ℝ) * L)
  obtain ⟨f, hf, sum⟩ := cover z inside
  have h := Finset.sum_le_sum (s := Finset.univ) (fun (i : Fin k) _ => lower _ (hf i))
  rw [← map_sum, sum, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul] at h
  exact tooLow.not_ge h

/-- Away from time one, the Dirichlet series at the earliest allowed time bounds every reading. -/
theorem bounded_of_zeta (A : Response) {S : Set Duration} {a : ℝ} (above : 1 < a)
    (floor : ∀ t ∈ S, a ≤ t.val) (reads : ∀ t ∈ S, readsZeta A t) : boundedOn A S := by
  refine ⟨∑' n : ℕ+, boltzmann a n, ?_⟩
  intro t ht
  have later := above.trans_le (floor t ht)
  obtain ⟨cls, eqn⟩ := reads t ht
  refine ⟨cls, ?_⟩
  rw [eqn, ← tsum_boltzmann later, Complex.ofReal_re]
  exact ((summable_boltzmann_iff _).mpr later).tsum_le_tsum
    (fun n => boltzmann_antitone n (floor t ht)) ((summable_boltzmann_iff _).mpr above)

/-- Agreement with zeta on an additively large schedule determines all squared amplitudes. -/
theorem schedule_iff (A : Response) (p : Nat.Primes) {S : Set Duration} (inh : S.Nonempty)
    {a : ℝ} (above : 1 < a) (floor : ∀ t ∈ S, a ≤ t.val) (rich : thickSums (logOdds p '' S)) :
    (∀ t ∈ S, readsZeta A t) ↔ UniversalResponse.born A.val := by
  refine ⟨?_, fun law t ht => born_zeta A law t (above.trans_le (floor t ht))⟩
  intro reads
  obtain ⟨t, ht⟩ := inh
  have power := scalar_of_sumset A p (bounded_of_zeta A above floor reads) rich
  exact (scalar_reading_iff A power (above.trans_le (floor t ht))).mp (reads t ht)

#print axioms scalar_of_sumset
#print axioms schedule_iff

end GaloisForLFunctions.ArithmeticPositiveDuality.PrimeGas.OccupationRefinement.SparseTimes
