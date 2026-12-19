import GaloisForLFunctions.HTGeometry.Distinctions.LeastChanges
import Mathlib.Order.Zorn

/-!
# Separation by a question on the set of readings

One finite difference outside a space of invisible differences
can be detected by a single parity question which misses the
entire space. The ambient set of readings can be infinite.
-/

open scoped Classical
noncomputable section

namespace GaloisForLFunctions.HTGeometry.Distinctions

namespace Contrast

open Records Laws

namespace Experiments

open Observations

variable {I : Type*} {C P Q K L M : Set (Set I)} {S T D E : Set I}

def adjoin (K : Set (Set I)) (S : Set I) := {D | D ∈ K ∨ toggle S D ∈ K}

theorem adjoin_linear (k : Linear K) (S : Set I) : Linear (adjoin K S) := by
  refine ⟨.inl k.1,?_⟩
  rintro D E (a|a) (b|b)
  · exact .inl (k.2 a b)
  · exact .inr (by rw [toggle_commute D E,← toggle_assoc]; exact k.2 b a)
  · exact .inr (by rw [← toggle_assoc]; exact k.2 a b)
  exact .inl (by rw [← Maps.two_copies S]; exact k.2 a b)

theorem separation (k : Linear K) (d : D ∉ K) :
    ∃ L, Character L ∧ K ⊆ L ∧ D ∉ L := by
  let A := {U : Set (Set I) | Linear U ∧ D ∉ U}
  have up (c : Set (Set (Set I))) (l : c ⊆ A) (t : IsChain (· ⊆ ·) c) (a : c.Nonempty) :
      ∃ U ∈ A, ∀ V ∈ c, V ⊆ U := by
    obtain ⟨V,q⟩ := a
    refine ⟨⋃₀ c,⟨⟨Set.mem_sUnion.mpr ⟨V,q,(l q).1.1⟩,?_⟩,?_⟩,
      fun _ p => Set.subset_sUnion_of_mem p⟩
    · intro S T s u
      obtain ⟨X,x,i⟩ := Set.mem_sUnion.mp s
      obtain ⟨Y,y,j⟩ := Set.mem_sUnion.mp u
      obtain ⟨Z,z,h,m⟩ := t.directedOn _ x _ y
      exact Set.mem_sUnion.mpr ⟨Z,z,(l z).1.2 (h i) (m j)⟩
    intro w
    obtain ⟨X,x,i⟩ := Set.mem_sUnion.mp w
    exact (l x).2 i
  obtain ⟨L,g,h⟩ := zorn_subset_nonempty A up K ⟨k,d⟩
  have a : Linear L := h.1.1
  have b : D ∉ L := h.1.2
  have coset (S : Set I) (n : S ∉ L) : toggle D S ∈ L := by
    rw [toggle_commute]
    by_contra m
    have e := h.eq_of_le (y := adjoin L S) ⟨adjoin_linear a S,fun v => v.elim b m⟩
      (fun _ i => Or.inl i)
    have w : S ∈ adjoin L S := .inr (by rw [toggle_same]; exact a.1)
    exact n (e.symm ▸ w)
  refine ⟨L,?_,g,b⟩
  intro S T
  by_cases m : S ∈ L
  · rw [a.shift m]
    tauto
  by_cases n : T ∈ L
  · rw [toggle_commute,a.shift n]
    tauto
  have v := a.2 (coset S m) (coset T n)
  rw [Maps.two_copies] at v
  exact iff_of_true v (iff_of_false m n)

def annihilator (K : Set (Set I)) :=
  {S : Set I | ∀ D ∈ K, Even (S ∩ D).ncard}

theorem finite_separation (k : Linear K) (f : ∀ T ∈ K, Set.Finite T)
    (u : D.Finite) (d : D ∉ K) :
    ∃ S ∈ annihilator K, ¬Even (S ∩ D).ncard := by
  obtain ⟨L,l,m,g⟩ := separation k d
  exact ⟨kept L,fun T w => (l.finite_diff (f T w)).mp (m w),mt (l.finite_diff u).mpr g⟩

theorem double (k : Linear K) (f : ∀ T ∈ K, Set.Finite T) (u : D.Finite) :
    D ∈ K ↔ ∀ S ∈ annihilator K, Even (S ∩ D).ncard := by
  refine ⟨fun w _ t => t D w,fun w => ?_⟩
  by_contra d
  obtain ⟨S,h,n⟩ := finite_separation k f u d
  exact n (w S h)

theorem annihilator_linear (f : ∀ T ∈ K, Set.Finite T) : Linear (annihilator K) := by
  refine ⟨fun D _ => by rw [Set.empty_inter,Set.ncard_empty]; exact ⟨0,rfl⟩,?_⟩
  intro S T i j D d
  rw [Set.inter_comm,inter_toggle,toggle_even ((f _ d).inter_of_left _)
    ((f _ d).inter_of_left _),Set.inter_comm D S,Set.inter_comm D T]
  exact iff_of_true (i D d) (j D d)

#print axioms adjoin_linear
#print axioms separation
#print axioms finite_separation
#print axioms double
#print axioms annihilator_linear

end Experiments

end Contrast

end GaloisForLFunctions.HTGeometry.Distinctions
