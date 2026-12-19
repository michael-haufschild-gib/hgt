import GaloisForLFunctions.HTGeometry.Distinctions.Physics.SparseExposure
import GaloisForLFunctions.HTGeometry.Distinctions.Physics.HereditaryLocality

/-!
# Both sparse exposure bounds are sharp at every size

For a face s of size r, retaining just the r immediate subfaces makes
the new interaction visible at order r. Retaining all proper subfaces
postpones its first appearance to order 2^(r−1), although both models
have the same smallest uncovered subset of s.
-/

namespace GaloisForLFunctions.HTGeometry.Distinctions.Physics

open Finset

variable {V : Type*} [DecidableEq V]

/-- The immediate subfaces, one for each erased position. -/
def neighbors (s : Finset V) := s.image (fun i => s.erase i)

/-- All proper subsets are covered by the immediate subfaces. -/
theorem neighbors_uncovered {s u : Finset V} (h : Uncovered (neighbors s) s u) :
    u = s := by
  apply Subset.antisymm h.2.1
  by_contra n
  obtain ⟨i,a,b⟩ := not_subset.mp n
  exact h.2.2 (s.erase i) (mem_image.mpr ⟨i,a,rfl⟩) (erase_subset _ _)
    (subset_erase.mpr ⟨h.2.1,b⟩)

variable [Fintype V]

private theorem count_single (t s : Finset V) (a : ℤ) :
    (∑ x : Finset V, if t ⊆ x then (if x = s then a else 0) else 0) =
      if t ⊆ s then a else 0 := by
  rw [sum_eq_single s]
  · simp
  · intro x _ n
    simp [n]
  exact fun h => (h (mem_univ _)).elim

/-- Take the full row once and pad with empty rows. Oppose them by
one copy of every immediate subface. -/
private theorem neighbors_history {s : Finset V} (h : 2 ≤ s.card) :
    Exposes (neighbors s) s.card s := by
  let p : Finset V → ℕ := fun x =>
    (if x = s then 1 else 0) + if x = ∅ then s.card - 1 else 0
  let q : Finset V → ℕ := fun x => ∑ i ∈ s, if x = s.erase i then 1 else 0
  let z := replicaMultiplicityCharacter p q
  have P : ∑ x, p x = s.card := by
    unfold p
    rw [sum_add_distrib]
    simp only [sum_ite_eq',mem_univ,ite_true]
    omega
  have Q : ∑ x, q x = s.card := by
    unfold q
    rw [sum_comm]
    simp
  have eval (t : Finset V) : tally id z t =
      ((if t ⊆ s then 1 else 0) + (if t ⊆ ∅ then ((s.card - 1 : ℕ) : ℤ) else 0)) -
        ∑ i ∈ s, if t ⊆ s.erase i then 1 else 0 := by
    have split (x : Finset V) : (if t ⊆ x then z x else 0) =
        ((if t ⊆ x then (if x = s then 1 else 0) else 0) +
          (if t ⊆ x then (if x = ∅ then ((s.card - 1 : ℕ) : ℤ) else 0) else 0)) -
          ∑ i ∈ s, if t ⊆ x then (if x = s.erase i then 1 else 0) else 0 := by
      by_cases a : t ⊆ x <;> simp [a,z,replicaMultiplicityCharacter,p,q]
    change (∑ x, if t ⊆ x then z x else 0) = _
    simp only [split,sum_sub_distrib,sum_add_distrib]
    rw [sum_comm (s := univ) (t := s)]
    simp only [count_single]
  refine ⟨z,⟨p,q,P,Q,fun _ => rfl⟩,?_,?_⟩
  · intro t a
    obtain ⟨i,b,rfl⟩ := mem_image.mp a
    have ne : s.erase i ≠ ∅ := by
      have u := card_erase_of_mem b
      exact fun e => by rw [e,card_empty] at u; omega
    have count : (∑ j ∈ s, if s.erase i ⊆ s.erase j then (1:ℤ) else 0) = 1 := by
      rw [sum_eq_single i]
      · exact if_pos (Subset.refl _)
      · intro j c n
        exact if_neg fun l => notMem_erase _ _ (l (mem_erase.mpr ⟨n,c⟩))
      exact fun k => (k b).elim
    rw [eval,if_pos (erase_subset _ _),if_neg (mt subset_empty.mp ne),count,add_zero,sub_self]
  have ne : s ≠ ∅ := nonempty_iff_ne_empty.mp (card_pos.mp (by omega))
  have count : (∑ i ∈ s, if s ⊆ s.erase i then (1:ℤ) else 0) = 0 :=
    sum_eq_zero fun _ a => if_neg (erase_ssubset a).2
  rw [eval,if_pos (Subset.refl _),if_neg (mt subset_empty.mp ne),count,add_zero,sub_zero]
  exact one_ne_zero

theorem exposes_neighbors {s : Finset V} (h : 2 ≤ s.card) (m : ℕ) :
    Exposes (neighbors s) m s ↔ s.card ≤ m := by
  constructor
  · intro e
    obtain ⟨u,a,b⟩ := uncovered_of_exposes e
    rwa [neighbors_uncovered a] at b
  intro b
  obtain ⟨z,r,a,n⟩ := neighbors_history h
  exact ⟨z,spectralCharacterReplicaRealizes_of_balanced_of_positiveMass_le
    (spectralCharacterBalanced_of_replicaRealizes r)
    ((spectralCharacterPositiveMass_le_of_replicaRealizes r).trans b),a,n⟩

theorem exposes_proper {s : Finset V} (h : s.Nonempty) (m : ℕ) :
    Exposes (through V (s.card - 1)) m s ↔ 2 ^ (s.card - 1) ≤ m := by
  rw [exposes_iff_visible (hereditary_through _ _)]
  have pos := card_pos.mpr h
  constructor
  · rintro ⟨u,sub,n,_,e⟩
    have g : s.card - 1 < u.card := lt_of_not_ge fun k => n (mem_through.mpr k)
    have a := eq_of_subset_of_card_le sub (by omega)
    rwa [a] at e
  intro b
  refine ⟨s,Subset.refl _,fun n => ?_,h,b⟩
  have g := mem_through.mp n
  omega

/-- Comparison of complete resolved records, with independently
realized coefficients for every finite set of sites. -/
theorem sparse_extremes {s : Finset V} (h : 2 ≤ s.card) :
    ∃ c : Finset V → ℝ, LinearIndependent ℚ c ∧ ∀ m,
      (ResolvedReplicaDetects (energy (neighbors s) c) m =
        ResolvedReplicaDetects (energy (insert s (neighbors s)) c) m ↔ m < s.card) ∧
      (ResolvedReplicaDetects (energy (through V (s.card - 1)) c) m =
        ResolvedReplicaDetects (energy (insert s (through V (s.card - 1))) c) m ↔
          m < 2 ^ (s.card - 1)) := by
  obtain ⟨c,hc⟩ := exists_independent V
  have p : s.Nonempty := card_pos.mp (by omega)
  refine ⟨c,hc,fun m => ?_⟩
  rw [adjoining_iff hc, adjoining_iff hc, exposes_neighbors h, exposes_proper p, not_le, not_le]
  exact ⟨Iff.rfl,Iff.rfl⟩

#print axioms neighbors_uncovered
#print axioms exposes_neighbors
#print axioms exposes_proper
#print axioms sparse_extremes

end GaloisForLFunctions.HTGeometry.Distinctions.Physics
