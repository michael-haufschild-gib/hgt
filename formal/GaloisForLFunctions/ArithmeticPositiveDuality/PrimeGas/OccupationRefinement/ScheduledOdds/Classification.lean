import GaloisForLFunctions.ArithmeticPositiveDuality.PrimeGas.OccupationRefinement.ScheduledOdds.Gauge

/-! # Exact identifiability from an arbitrary schedule of prime-gas observations -/

noncomputable section

namespace GaloisForLFunctions.ArithmeticPositiveDuality.PrimeGas.OccupationRefinement.ScheduledOdds

open Set ModeCapacities PacketReadout PacketCalibration PerfectTimes

def grouped (A : Response) := ∀ u v, positive u → positive v → composes A u v

theorem grouped_iff (A : Response) : grouped A ↔ rationalLaw A := by
  have one : positive (fun _ : ℕ => (1 : ℝ)) := fun _ => zero_lt_one
  exact ⟨fun h => (composition_iff A one one).mp (h _ _ one one),
    fun law _ _ hu hv => (composition_iff A hu hv).mpr law⟩

/-- Individual readings add one log odds per sampled species and time to the prime energies. -/
def energies (S : Set Duration) : Submodule ℚ ℝ := Submodule.span ℚ
  (range (fun p : Nat.Primes => Real.log (p.val : ℝ)) ∪
    {e | ∃ t ∈ S, ∃ p, logOdds p t = e})

theorem prime_subspace (S : Set Duration) : primeLogFullSpan ≤ energies S :=
  Submodule.span_le.mpr (fun _ h => Submodule.subset_span (Or.inl h))

theorem odds_mem {S : Set Duration} {t : Duration} (ht : t ∈ S) (p : Nat.Primes) :
    logOdds p t ∈ energies S := Submodule.subset_span (Or.inr ⟨t,ht,p,rfl⟩)

/-- Matching the one-particle readings and grouping amounts exactly to fixing the span. -/
theorem readings_iff (A : Response) (S : Set Duration) :
    grouped A ∧ (∀ t ∈ S, ∀ p, reading A p t = survive t.val p.val) ↔
      ∀ e ∈ energies S, logAction A e = e := by
  constructor
  · rintro ⟨group, reads⟩ e he
    apply LinearMap.eqOn_span (f := logAction A) (g := (LinearMap.id : ℝ →ₗ[ℚ] ℝ)) _ he
    intro x hx
    rcases hx with ⟨p,rfl⟩ | ⟨t,ht,p,rfl⟩
    · exact (fixes_span_iff A).mp ((grouped_iff A).mp group) _ (prime_mem_span p)
    · exact (reading_iff_fixed A p t).mp (reads t ht p)
  · intro fixed
    exact ⟨(grouped_iff A).mpr ((fixes_span_iff A).mpr (fun e he => fixed e (prime_subspace S he))),
      fun t ht p => (reading_iff_fixed A p t).mpr (fixed _ (odds_mem ht p))⟩

/-- Full complex-wave matching imposes these exact constraints on the underlying energy map.
The positive-real representative realizes every map satisfying them. -/
theorem action_realizable_iff (S : Set Duration) (T : ℝ →ₗ[ℚ] ℝ) :
    (∃ A : Response, grouped A ∧ (∀ t ∈ S, agreesAt A t) ∧ logAction A = T) ↔
      ∀ e ∈ energies S, T e = e := by
  constructor
  · rintro ⟨A,group,same,rfl⟩
    exact (readings_iff A S).mp ⟨group, fun t ht p => reading_of_agrees (same t ht) p⟩
  · intro fixed
    have eqn : logAction (fromAction T) = T := LinearMap.ext (fun e => action_from_linear T e)
    obtain ⟨group, _⟩ := (readings_iff (fromAction T) S).mpr (fun e he => (action_from_linear T e).trans (fixed e he))
    exact ⟨_, group, fun t ht => agrees_of_fixed_odds T ((grouped_iff _).mp group) t
      (fun p => fixed _ (odds_mem ht p)), eqn⟩

/-- Beyond the observed space an arbitrary positive odds weight can be prescribed without
altering a single scheduled quantum amplitude. -/
theorem possible_weight (S : Set Duration) {x : ℝ} (pos : 0 < x) (y : ℝ) :
    (∃ A : Response, grouped A ∧ (∀ t ∈ S, agreesAt A t) ∧ W A x = y) ↔
      0 < y ∧ (Real.log x ∈ energies S → y = x) := by
  constructor
  · rintro ⟨A,group,same,rfl⟩
    have fixed := (action_realizable_iff S (logAction A)).mp ⟨A,group,same,rfl⟩
    exact ⟨W_pos A pos, fun h => (weight_from_action A pos).trans
      ((congrArg Real.exp (fixed _ h)).trans (Real.exp_log pos))⟩
  · rintro ⟨hy, forced⟩
    have extn : ∃ T : ℝ →ₗ[ℚ] ℝ, (∀ e ∈ energies S, T e = e) ∧ T (Real.log x) = Real.log y := by
      by_cases inside : Real.log x ∈ energies S
      · exact ⟨LinearMap.id,fun _ _ => rfl,(congrArg Real.log (forced inside)).symm⟩
      · exact prescribe LinearMap.id (energies S) inside _
    obtain ⟨T, fixed, hit⟩ := extn
    obtain ⟨A,group,same,eqn⟩ := (action_realizable_iff S T).mpr fixed
    exact ⟨A,group,same,by rw [weight_from_action A pos,eqn,hit,Real.exp_log hy]⟩

/-- An arbitrary time schedule forces the full Born modulus from all scheduled waves
exactly when its one-particle odds and the prime energies span the real line over ℚ. -/
theorem determining_iff (S : Set Duration) :
    (∀ A : Response, grouped A → (∀ t ∈ S, agreesAt A t) → UniversalResponse.born A.val) ↔
      energies S = ⊤ := by
  constructor
  · intro forces
    by_contra proper
    obtain ⟨e, out⟩ := SetLike.exists_not_mem_of_ne_top (energies S) proper rfl
    obtain ⟨T,fix,hit⟩ := prescribe LinearMap.id (energies S) out (e+1)
    obtain ⟨A,group,same,eqn⟩ := (action_realizable_iff S T).mpr fix
    have unchanged := (born_iff_fixed_action A).mp (forces A group same) e
    rw [eqn,hit] at unchanged
    linarith only [unchanged]
  · intro full A group same
    apply (born_iff_fixed_action A).mpr
    have fixed := (action_realizable_iff S (logAction A)).mp ⟨A,group,same,rfl⟩
    exact fun e => fixed e (full ▸ Submodule.mem_top)

#print axioms readings_iff
#print axioms action_realizable_iff
#print axioms possible_weight
#print axioms determining_iff

end GaloisForLFunctions.ArithmeticPositiveDuality.PrimeGas.OccupationRefinement.ScheduledOdds
