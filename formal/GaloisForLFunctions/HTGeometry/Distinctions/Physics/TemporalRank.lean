import GaloisForLFunctions.HTGeometry.Distinctions.Physics.ReplicaThreshold
import GaloisForLFunctions.HTGeometry.AnchoredProjectiveRecurrenceConservationLaw

/-!
# Temporal rank behind the first visible departure

The gaps of the binary interaction table span exactly its nonconstant
coefficients over the rationals. Thus records agreeing through 2^k−1
copies can have temporal ranks given by the partial and full binomial
sums on the very same set of configurations.
-/

noncomputable section

namespace GaloisForLFunctions.HTGeometry.Distinctions.Physics

open Finset

variable {V : Type*} [DecidableEq V]

private theorem gap (K : Finset (Finset V)) (c : Finset V → ℝ) (x : Finset V) :
    energy K c x - energy K c ∅ =
      ∑ s ∈ K.erase ∅, if s ⊆ x then c s else 0 := by
  have u : energy K c ∅ = if ∅ ∈ K then c ∅ else 0 := by
    simp [energy, subset_empty]
  rw [u]
  by_cases h : ∅ ∈ K
  · rw [sum_erase_eq_sub h, if_pos h, if_pos (empty_subset x)]
    rfl
  rw [erase_eq_of_notMem h, if_neg h, sub_zero]
  rfl

variable [Fintype V]

/-- Subtract all previously recovered strict subfaces from the gap
on the given face. No coefficient independence is needed. -/
private theorem coefficient_from_gaps (K : Finset (Finset V)) (c : Finset V → ℝ)
    (s : Finset V) (h : s ∈ K.erase ∅) :
    c s ∈ anchoredGapSubspace (energy K c) ∅ := by
  revert h
  refine Finset.strongInductionOn s (p := fun u => u ∈ K.erase ∅ →
    c u ∈ anchoredGapSubspace (energy K c) ∅) ?_
  intro s ih h
  let U := anchoredGapSubspace (energy K c) ∅
  have y : energy K c s - energy K c ∅ ∈ U := Submodule.subset_span ⟨s,rfl⟩
  rw [gap] at y
  have z : (∑ t ∈ (K.erase ∅).erase s, if t ⊆ s then c t else 0) ∈ U := by
    apply U.sum_mem
    intro t m
    obtain ⟨n,b⟩ := mem_erase.mp m
    by_cases a : t ⊆ s
    · rw [if_pos a]
      exact ih t ⟨a,fun r => n (Subset.antisymm a r)⟩ b
    rw [if_neg a]
    exact U.zero_mem
  have a := U.sub_mem y z
  rw [sum_erase_eq_sub h, if_pos (Subset.refl _), sub_sub_cancel] at a
  exact a

/-- The complete gap subspace, even for degenerate coefficients. -/
theorem gap_span (K : Finset (Finset V)) (c : Finset V → ℝ) :
    anchoredGapSubspace (energy K c) ∅ =
      Submodule.span ℚ (Set.range fun s : K.erase ∅ => c s.val) := by
  apply le_antisymm
  · apply Submodule.span_le.mpr
    rintro _ ⟨x,rfl⟩
    change energy K c x - energy K c ∅ ∈ Submodule.span ℚ (Set.range fun s : K.erase ∅ => c s.val)
    rw [gap]
    apply Submodule.sum_mem
    intro s h
    by_cases a : s ⊆ x
    · rw [if_pos a]
      exact Submodule.subset_span ⟨⟨s,h⟩,rfl⟩
    rw [if_neg a]
    exact Submodule.zero_mem _
  apply Submodule.span_le.mpr
  rintro _ ⟨s,rfl⟩
  exact coefficient_from_gaps K c _ s.property

theorem temporal_rank (K : Finset (Finset V)) {c : Finset V → ℝ}
    (hc : LinearIndependent ℚ c) :
    anchoredTemporalRank (energy K c) ∅ = (K.erase ∅).card := by
  rw [anchoredTemporalRank, gap_span]
  have h := hc.comp (fun s : K.erase ∅ => s.val) Subtype.val_injective
  exact (finrank_span_eq_card h).trans (Fintype.card_coe _)

/-- Counting by the successive sizes of the interactions. -/
theorem card_through (V : Type*) [DecidableEq V] [Fintype V] (k : ℕ) :
    (through V k).card = ∑ j ∈ range (k+1), (Fintype.card V).choose j := by
  induction k with
  | zero =>
    have eq : through V 0 = {∅} := by ext s; simp
    rw [eq, card_singleton, sum_range_one, Nat.choose_zero_right]
  | succ k ih =>
    have add : through V (k+1) = through V k ∪ powersetCard (k+1) univ := by
      ext s
      simp only [mem_union,mem_through,mem_powersetCard,subset_univ,true_and]
      omega
    have d : Disjoint (through V k) (powersetCard (k+1) univ) := by
      apply disjoint_left.mpr
      intro s a b
      have p := mem_through.mp a
      have q := (mem_powersetCard.mp b).2
      omega
    rw [add,card_union_of_disjoint d,card_powersetCard,card_univ,ih,sum_range_succ _ (k+1)]

/-- **Indistinguishable ranks.** The same coefficient table gives
both spectra. The smaller rank grows polynomially for fixed k. -/
theorem rank_and_record {k : ℕ} (hk : k < Fintype.card V) :
    ∃ c : Finset V → ℝ, LinearIndependent ℚ c ∧
      anchoredTemporalRank (energy (through V k) c) ∅ =
        (∑ j ∈ range (k+1), (Fintype.card V).choose j) - 1 ∧
      anchoredTemporalRank (energy univ c) ∅ = 2 ^ Fintype.card V - 1 ∧
      ∀ m, (ResolvedReplicaDetects (energy (through V k) c) m =
        ResolvedReplicaDetects (energy univ c) m ↔ m < 2 ^ k) := by
  obtain ⟨c,hc⟩ := exists_independent V
  refine ⟨c,hc,?_,?_,full_record_iff hk hc hc⟩
  · rw [temporal_rank _ hc,card_erase_of_mem (by simp),card_through]
  rw [temporal_rank _ hc,card_erase_of_mem (mem_univ _),card_univ,Fintype.card_finset]

#print axioms gap_span
#print axioms temporal_rank
#print axioms card_through
#print axioms rank_and_record

end GaloisForLFunctions.HTGeometry.Distinctions.Physics
