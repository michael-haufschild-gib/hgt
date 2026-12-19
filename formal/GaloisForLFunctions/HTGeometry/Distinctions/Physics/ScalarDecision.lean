import GaloisForLFunctions.HTGeometry.Distinctions.Physics.ScalarLocality
import GaloisForLFunctions.HTGeometry.Distinctions.Physics.ReplicaThreshold

/-!
# Scalar decision and the largest compatible interaction order

All completed moments decide a family exactly when it contains constants
and is closed under unions. For k-local energies, order min(2k,n) is
the tight uniform bound on the locality of indistinguishable competitors.
-/

noncomputable section

namespace GaloisForLFunctions.HTGeometry.Distinctions.Physics

open Finset Scalar

variable {X : Type*} [Fintype X] [DecidableEq X]

theorem ScalarEqual.trans {E F G : X → ℝ} (h : ScalarEqual E F) (k : ScalarEqual F G) :
    ScalarEqual E G := by
  intro m w p
  exact (same_limit_iff _).mpr (((same_limit_iff _).mp (h m w p)).trans
    ((same_limit_iff _).mp (k m w p)))

variable {V : Type*} [DecidableEq V] [Fintype V] {K L : Finset (Finset V)}
  {E F c : Finset V → ℝ}

theorem Fits.mono (h : Fits K E) (sub : K ⊆ L) : Fits L E :=
  (fits_iff _ _).mpr fun s n => (fits_iff _ _).mp h s (fun a => n (sub a))

private theorem restore_constant (K : Finset (Finset V)) (hc : LinearIndependent ℚ c) :
    ScalarEqual (energy K c) (energy (insert ∅ K) c) := by
  apply all_moments_iff.mpr
  refine ⟨fun _ => false,fun z => ?_⟩
  rw [signed_trivial,mem_projectiveSpectralRelationLattice_iff,
    mem_projectiveSpectralRelationLattice_iff]
  apply and_congr_right
  intro b
  rw [show energy K c = energy K c ∘ id from rfl,
    show energy (insert ∅ K) c = energy (insert ∅ K) c ∘ id from rfl,
    resonance_iff id z _ hc,resonance_iff id z _ hc]
  constructor
  · intro h s a
    rcases mem_insert.mp a with rfl | d
    · rw [tally_empty]
      exact b
    exact h s d
  exact fun h s a => h s (mem_insert_of_mem a)

/-- Exact sharp containing family for arbitrary support sets, including
families omitting the physically invisible additive constant. -/
theorem scalar_containment (K L : Finset (Finset V)) :
    (∀ E F, Fits K E → ScalarEqual E F → Fits L F) ↔ unions (insert ∅ K) ⊆ L := by
  constructor
  · intro h
    obtain ⟨c,hc⟩ := exists_independent V
    apply (scalar_envelope (mem_insert_self ∅ K) hc).mp
    intro F eq
    exact h (energy K c) _ ⟨c,rfl⟩ ((restore_constant K hc).trans eq)
  intro sub E F e eq
  exact (scalar_bound (mem_insert_self ∅ K) (e.mono (subset_insert _ _)) eq).mono sub

/-- Scalar decision for the full hierarchy. -/
def ScalarDecides (K : Finset (Finset V)) :=
  ∀ E F : Finset V → ℝ, ScalarEqual E F → (Fits K E ↔ Fits K F)

theorem scalar_decision (K : Finset (Finset V)) :
    ScalarDecides K ↔ ∅ ∈ K ∧ unions K ⊆ K := by
  have rule := scalar_containment K K
  constructor
  · intro h
    have sub := rule.mp fun E F e eq => (h E F eq).mp e
    have a : ∅ ∈ K := sub (mem_unions.mpr
      ⟨∅,mem_insert_self _ _,∅,mem_insert_self _ _,union_empty _⟩)
    rw [insert_eq_of_mem a] at sub
    exact ⟨a,sub⟩
  rintro ⟨a,b⟩ E F eq
  rw [insert_eq_of_mem a] at rule
  exact ⟨fun e => rule.mpr b E F e eq,fun f => rule.mpr b F E f eq.symm⟩

/-- The union of two interactions of order at most k is exactly
an interaction of order at most 2k. -/
theorem unions_through (V : Type*) [DecidableEq V] [Fintype V] (k : ℕ) :
    unions (through V k) = through V (2 * k) := by
  ext s
  rw [mem_unions,mem_through]
  constructor
  · rintro ⟨t,a,u,b,rfl⟩
    have p := mem_through.mp a
    have q := mem_through.mp b
    have r := card_union_le t u
    omega
  intro a
  obtain ⟨t,b⟩ := powersetCard_nonempty.mpr (min_le_right k s.card)
  obtain ⟨p,q⟩ := mem_powersetCard.mp b
  refine ⟨t,mem_through.mpr (by omega),s \ t,mem_through.mpr ?_,union_sdiff_of_subset p⟩
  rw [card_sdiff_of_subset p]
  omega

/-- Exact range of locality allowed by all scalar data from the
class of k-local Hamiltonians, including arbitrary degeneracies. -/
theorem scalar_locality (V : Type*) [DecidableEq V] [Fintype V] (k l : ℕ) :
    (∀ E F, Fits (through V k) E → ScalarEqual E F → Fits (through V l) F) ↔
      min (2 * k) (Fintype.card V) ≤ l := by
  have a : ∅ ∈ through V k := by simp
  rw [scalar_containment,insert_eq_of_mem a,unions_through]
  constructor
  · intro sub
    have r : min (2 * k) (Fintype.card V) ≤ (univ : Finset V).card := by
      rw [card_univ]
      exact min_le_right _ _
    obtain ⟨s,b⟩ := powersetCard_nonempty.mpr r
    have e := (mem_powersetCard.mp b).2
    rw [← e]
    exact mem_through.mp (sub (mem_through.mpr (by omega)))
  intro h s b
  have p := mem_through.mp b
  exact mem_through.mpr ((le_min p (card_le_univ _)).trans h)

/-- In the entire nontrivial range the scalar hierarchy cannot decide
k-locality, even with arbitrary labelled preparations and unbounded order. -/
theorem scalar_locality_fails {k : ℕ} (p : 0 < k) (q : k < Fintype.card V) :
    ∃ E F : Finset V → ℝ, Fits (through V k) E ∧ ScalarEqual E F ∧ ¬Fits (through V k) F := by
  by_contra! h
  have a := (scalar_locality V k k).mp h
  omega

#print axioms scalar_containment
#print axioms scalar_decision
#print axioms unions_through
#print axioms scalar_locality
#print axioms scalar_locality_fails

end GaloisForLFunctions.HTGeometry.Distinctions.Physics
