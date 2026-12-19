import GaloisForLFunctions.HTGeometry.Distinctions.Families.GeneratorDuality

/-!
# Unions of neighbourhoods

For a symmetric incidence table, taking failed generators is an
order-reversing involution on all unions. Every edge meets the set of
abundant vertices. With loops everywhere, equality at a vertex is exactly
the condition that its neighbours form a clique.
-/

open scoped Classical
noncomputable section

namespace GaloisForLFunctions.HTGeometry.Distinctions.Families

variable {I : Type*} {G : I → Set I} {i j : I}

def SymmetricTable (G : I → Set I) := ∀ i j, j ∈ G i ↔ i ∈ G j

theorem SymmetricTable.transpose_eq (h : SymmetricTable G) : transpose G = G :=
  funext fun i => Set.ext fun j => h j i

theorem SymmetricTable.reverse (h : SymmetricTable G) {S : Set I} (s : S ∈ generated G) :
    denied G S ∈ generated G ∧ denied G (denied G S) = S := by
  have a := denied_generated G S
  have b := recovered s
  rw [h.transpose_eq] at a b
  exact ⟨a,b⟩

variable [Finite I]

/-- Rows missing j correspond bijectively to rows containing all its neighbours. -/
theorem SymmetricTable.identity (h : SymmetricTable G) (j : I) :
    frequency (generated G) j + (containing (generated G) (G j)).ncard =
      (generated G).ncard := by
  have e := dual_frequency G j
  rwa [h.transpose_eq] at e

theorem SymmetricTable.cover (h : SymmetricTable G) (p : j ∈ G i) :
    Abundant (generated G) j ∨ Abundant (generated G) i := by
  have e := dual_edge p
  rwa [h.transpose_eq] at e

theorem SymmetricTable.abundant (h : SymmetricTable G) (p : j ∈ G j) :
    Abundant (generated G) j :=
  (h.cover p).elim id id

/-- Exact frequency excess at a looped vertex. -/
theorem SymmetricTable.excess (h : SymmetricTable G) (p : j ∈ G j) :
    2 * frequency (generated G) j = (generated G).ncard +
      (affirmative (generated G) j \ containing (generated G) (G j)).ncard := by
  have l : containing (generated G) (G j) ⊆ affirmative (generated G) j :=
    fun _ s => ⟨s.1,s.2 p⟩
  have b := Set.ncard_sdiff_add_ncard_of_subset l
  have e := h.identity j
  change _ = frequency (generated G) j at b
  omega

/-- Half occurs precisely when the neighbourhood of j is a clique. -/
theorem SymmetricTable.half_iff (h : SymmetricTable G) (p : j ∈ G j) :
    2 * frequency (generated G) j = (generated G).ncard ↔
      ∀ x ∈ G j, G j ⊆ G x := by
  have e := h.excess p
  have t : 2 * frequency (generated G) j = (generated G).ncard ↔
      (affirmative (generated G) j \ containing (generated G) (G j)).ncard = 0 := by omega
  rw [t,Set.ncard_eq_zero,Set.sdiff_eq_empty]
  constructor
  · intro a x b
    exact (a ⟨generator G x,(h j x).mp b⟩).2
  intro a S s
  obtain ⟨x,b,r⟩ := s.1 j s.2
  exact ⟨s.1,(a x ((h x j).mp b)).trans r⟩

theorem SymmetricTable.half_everywhere_iff (h : SymmetricTable G) (p : ∀ j, j ∈ G j) :
    (∀ j, 2 * frequency (generated G) j = (generated G).ncard) ↔
      Equivalence (fun x y => y ∈ G x) := by
  constructor
  · intro a
    refine ⟨p,fun {x y} => (h x y).mp,fun {x y z} b c => ?_⟩
    exact (h.half_iff (p y)).mp (a y) x ((h x y).mp b) c
  intro a j
  exact (h.half_iff (p j)).mpr fun _ b _ c => a.trans (a.symm b) c

#print axioms SymmetricTable.transpose_eq
#print axioms SymmetricTable.reverse
#print axioms SymmetricTable.identity
#print axioms SymmetricTable.cover
#print axioms SymmetricTable.abundant
#print axioms SymmetricTable.excess
#print axioms SymmetricTable.half_iff
#print axioms SymmetricTable.half_everywhere_iff

end GaloisForLFunctions.HTGeometry.Distinctions.Families
