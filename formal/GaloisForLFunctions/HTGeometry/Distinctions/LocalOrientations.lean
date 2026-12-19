import GaloisForLFunctions.HTGeometry.Distinctions.MissingRegion

/-!
# Comparing unlabeled answers on overlaps

Each view supplies two complementary records on the region of interest.
Locally the labels may be exchanged. A joint nonnegative population
would provide one global choice of labels by any occupied record.
-/

open scoped Classical
noncomputable section

namespace GaloisForLFunctions.HTGeometry.Distinctions

namespace Contrast

open Records Laws

namespace Margins

open Observations

variable {I R : Type*} {C H : Set (Set I)} {A B S T D : Set I} {i : I}

/-- Every common view agrees up to interchanging zero and one. -/
def ConsistentCuts (H : Set (Set I)) (U : Set I) (f : Set I → Set I) :=
  ∀ A ∈ H, ∀ B ∈ H,
    (∀ i ∈ U, i ∈ A → i ∈ B → (i ∈ f A ↔ i ∈ f B)) ∨
    (∀ i ∈ U, i ∈ A → i ∈ B → (i ∈ f A ↔ i ∉ f B))

def RealizesCuts (H : Set (Set I)) (U : Set I) (f : Set I → Set I) (S : Set I) :=
  ∀ A ∈ H, ∀ i ∈ U, i ∈ A → ∀ j ∈ U, j ∈ A →
    ((i ∈ S ↔ j ∈ S) ↔ (i ∈ f A ↔ j ∈ f A))

def Orientable (H : Set (Set I)) :=
  ∀ U f, ConsistentCuts H U f → ∃ S, RealizesCuts H U f S

variable [Fintype I] [AddCommGroup R] {w v : Set I → R}

variable {U : Set I} {f : Set I → Set I}

def twoRows (U A : Set I) (r : R) := pointMass (U ∩ A) r + pointMass (U \ A) r

omit [Fintype I] in
theorem two_support (U A : Set I) (r : R) :
    Supported {U ∩ A,U \ A} (twoRows U A r) :=
  (point_supported (Or.inl rfl : U ∩ A ∈ ({U ∩ A,U \ A} : Set (Set I))) _).add
    (point_supported (Or.inr rfl) _)

theorem ConsistentCuts.populations (t : ConsistentCuts H U f) (r : R) :
    Compatible Set.univ H (fun A => twoRows U (f A) r) := by
  refine ⟨fun _ _ => all_supported _,fun A a B b => ?_⟩
  dsimp only [twoRows]
  rcases t _ a _ b with e|e
  · apply Agree.add
    · apply point_agree
      exact match_iff.mpr fun _ l => and_congr_right fun m => (e _ m l.1 l.2).symm
    apply point_agree
    exact match_iff.mpr fun _ l => and_congr_right fun m => not_congr (e _ m l.1 l.2).symm
  rw [add_comm (pointMass (U ∩ f B) r)]
  apply Agree.add
  · apply point_agree
    exact match_iff.mpr fun _ l => and_congr_right fun m => (e _ m l.1 l.2).symm
  apply point_agree
  refine match_iff.mpr fun _ l => and_congr_right fun m => ?_
  exact not_not.symm.trans (not_congr (e _ m l.1 l.2)).symm

variable [LinearOrder R] [IsOrderedAddMonoid R] {r : R}

omit [Fintype I] in
theorem two_positive (p : 0 ≤ r) (U A : Set I) : Positive (twoRows U A r) :=
  (point_positive _ p).add (point_positive _ p)

theorem two_realize (j : Joint Set.univ H (fun A => twoRows U (f A) r) w)
    (p : Positive w) (t : w S ≠ 0) : RealizesCuts H U f S := by
  intro A a i u m k v n
  obtain ⟨T,b,o⟩ := p.local_record (two_support _ _ _) (j.2 _ a) t
  rw [← match_iff.mp o i m,← match_iff.mp o k n]
  rcases b with rfl|rfl
  · simp only [Set.mem_inter_iff,u,v,true_and]
  simp only [Set.mem_sdiff,u,v,true_and,not_iff_not]

theorem PositiveGlue.orientable [Nontrivial R] (g : PositiveGlue Set.univ H R) :
    Orientable H := by
  intro U f t
  by_cases h : H.Nonempty
  · obtain ⟨A,a⟩ := h
    obtain ⟨r,p⟩ := exists_gt (0 : R)
    obtain ⟨w,j,q⟩ := g _ (t.populations r) fun _ _ => two_positive p.le _ _
    have n : moment w ∅ ≠ 0 := by
      rw [(j.2 _ a).sample (Set.empty_subset _)]
      simp only [twoRows,moment_sum,point_empty,point_empty]
      exact (add_pos p p).ne'
    obtain ⟨S,b⟩ := mass_ne_zero n
    exact ⟨S,two_realize j q b⟩
  exact ⟨∅,fun _ a => (h ⟨_,a⟩).elim⟩

#print axioms two_support
#print axioms ConsistentCuts.populations
#print axioms two_realize
#print axioms PositiveGlue.orientable

end Margins

end Contrast

end GaloisForLFunctions.HTGeometry.Distinctions
