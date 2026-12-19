import GaloisForLFunctions.HTGeometry.SpectralCharacterReplicaHeightLaw

/-!
# A first joint difference costs exponentially many copies

A row lists the questions on which one item answers yes. Differences of
two histograms give signed integer weights. If a set of questions is
minimal among those with different joint yes-counts, fixing the answer
to one of them leaves opposite first differences on the remaining ones.
This argument needs neither all possible rows nor distinct rows.
-/

namespace GaloisForLFunctions.HTGeometry.Distinctions.Physics

open Finset

variable {X V : Type*} [Fintype X] [DecidableEq V]

/-- Signed count of items answering yes to every question in a given set. -/
def tally (row : X → Finset V) (z : X → ℤ) (s : Finset V) : ℤ :=
  ∑ x, if s ⊆ row x then z x else 0

variable {row : X → Finset V} {z : X → ℤ} {s : Finset V}

@[simp] theorem tally_empty (row : X → Finset V) (z : X → ℤ) :
    tally row z ∅ = ∑ x, z x := by simp [tally]

omit [Fintype X] in
private theorem variation_bound (u : Finset X) (z : X → ℤ) :
    (∑ x ∈ u, z x).natAbs ≤ ∑ x ∈ u, (z x).natAbs := by
  classical
  induction u using Finset.induction_on with
  | empty => simp
  | @insert x u hx ih =>
    rw [sum_insert hx, sum_insert hx]
    exact (Int.natAbs_add_le _ _).trans (Nat.add_le_add_left ih _)

/-- Each fixed answer to the first question retains the full magnitude
of the discrepancy on the remaining questions. -/
theorem first_variation (low : ∀ t, t ⊂ s → tally row z t = 0) :
    2 ^ s.card * (tally row z s).natAbs ≤ ∑ x, (z x).natAbs := by
  induction s using Finset.induction_on generalizing z with
  | empty =>
    rw [card_empty, pow_zero, one_mul, tally_empty]
    exact variation_bound _ _
  | @insert i s hi ih =>
    let yes : X → ℤ := fun x => if i ∈ row x then z x else 0
    let no : X → ℤ := fun x => if i ∈ row x then 0 else z x
    have y (t : Finset V) : tally row yes t = tally row z (insert i t) := by
      apply sum_congr rfl
      intro x _
      simp only [yes, insert_subset_iff]
      by_cases a : i ∈ row x <;> simp [a]
    have n (t : Finset V) : tally row no t = tally row z t - tally row yes t := by
      unfold tally
      rw [← sum_sub_distrib]
      apply sum_congr rfl
      intro x _
      by_cases a : i ∈ row x <;> simp [yes, no, a]
    have proper (t : Finset V) (ht : t ⊆ s) : t ⊂ insert i s :=
      ⟨ht.trans (subset_insert _ _), fun h => hi (ht (h (mem_insert_self _ _)))⟩
    have sub (t : Finset V) (ht : t ⊂ s) : tally row yes t = 0 := by
      rw [y]
      apply low
      refine ⟨insert_subset_insert i ht.1, fun h => ht.2 ?_⟩
      intro j hj
      exact (mem_insert.mp (h (mem_insert_of_mem hj))).resolve_left
        (fun e => hi (e ▸ hj))
    have Y := ih sub
    have N := ih (z := no) (fun t ht => by
      rw [n, low t (proper t ht.1), sub t ht, sub_self])
    rw [n, low s (ssubset_insert hi), zero_sub, Int.natAbs_neg] at N
    rw [card_insert_of_notMem hi, pow_succ, ← y, mul_comm _ 2, mul_assoc, two_mul]
    refine (Nat.add_le_add Y N).trans_eq ?_
    rw [← sum_add_distrib]
    apply sum_congr rfl
    intro x _
    by_cases a : i ∈ row x <;> simp [yes, no, a]

/-- Total variation is twice the number of uncancelled positive copies. -/
theorem variation_balanced (hz : SpectralCharacterBalanced z) :
    (∑ x, (z x).natAbs) = 2 * spectralCharacterPositiveMass z := by
  have split (x : X) : (z x).natAbs = (z x).toNat + (-z x).toNat := by omega
  simp_rw [split]
  rw [sum_add_distrib, ← sum_toNat_eq_sum_neg_toNat_of_spectralCharacterBalanced hz,
    two_mul, spectralCharacterPositiveMass]

/-- Exponential lower bound over every witness of a first joint difference. -/
theorem first_mass (bal : SpectralCharacterBalanced z) (hz : tally row z s ≠ 0)
    (low : ∀ t, t ⊂ s → tally row z t = 0) :
    2 ^ (s.card - 1) * (tally row z s).natAbs ≤ spectralCharacterPositiveMass z := by
  have pos : 0 < s.card := card_pos.mpr (nonempty_iff_ne_empty.mpr (by
    rintro rfl
    exact hz ((tally_empty _ _).trans bal)))
  have h := first_variation low
  rw [variation_balanced bal] at h
  apply Nat.le_of_mul_le_mul_left _ (by decide : 0 < 2)
  rw [← mul_assoc, mul_comm 2, ← pow_succ, Nat.sub_add_cancel pos]
  exact h

/-- A visible difference in any conjunction contains one whose size
fits the available number of copies. -/
theorem small_difference (bal : SpectralCharacterBalanced z) (hz : tally row z s ≠ 0) :
    ∃ t ⊆ s, t.Nonempty ∧ tally row z t ≠ 0 ∧
      2 ^ (t.card - 1) ≤ spectralCharacterPositiveMass z := by
  let u := s.powerset.filter (fun t => tally row z t ≠ 0)
  have m : s ∈ u := mem_filter.mpr ⟨mem_powerset.mpr (Subset.refl _), hz⟩
  obtain ⟨t, ht, least⟩ := exists_min_image u card ⟨s, m⟩
  obtain ⟨a,b⟩ := mem_filter.mp ht
  have sub := mem_powerset.mp a
  have ne : t ≠ ∅ := by
    rintro rfl
    exact b ((tally_empty _ _).trans bal)
  refine ⟨t, sub, nonempty_iff_ne_empty.mpr ne, b, ?_⟩
  refine (Nat.le_mul_of_pos_right _ (Int.natAbs_pos.mpr b)).trans (first_mass bal b ?_)
  intro r hr
  exact by_contra fun f => (card_lt_card hr).not_ge
    (least r (mem_filter.mpr ⟨mem_powerset.mpr (hr.1.trans sub), f⟩))

#print axioms first_variation
#print axioms variation_balanced
#print axioms first_mass
#print axioms small_difference

end GaloisForLFunctions.HTGeometry.Distinctions.Physics
