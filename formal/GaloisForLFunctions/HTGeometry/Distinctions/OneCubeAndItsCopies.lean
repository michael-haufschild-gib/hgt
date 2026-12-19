import GaloisForLFunctions.HTGeometry.Distinctions.EveryMinimumDetector

/-!
# Conditions on a population giving exactly the extremal case

A nonzero population can be tested by one cube alone.
First use the cube to explain the signs. Then test the
remaining readings one at a time. This is sufficient
over any torsion-free coefficient group.
-/

open scoped Classical
noncomputable section

namespace GaloisForLFunctions.HTGeometry.Distinctions

namespace Contrast

open Records Laws Observations

variable {I X R : Type*} [Fintype X] [AddCommGroup R]
  {F : I → Setoid X} {w : X → R} {A B : Set I} {o x y z v : X}
  {i j k : I} {D E : Set A} {C U : Set X}


def Copies (F : I → Setoid X) (w : X → R) (A : Set I) :=
  ∀ k, Silent F w k ∨ ∃ u : A, SameReading F w u.val k

def Follows (F : I → Setoid X) (U : Set X) (A B : Set I) :=
  ∀ x ∈ U, ∀ y ∈ U, y ∈ block F A x → y ∈ block F B x

theorem total_congr_on (e : ∀ x ∈ occupied w, x ∈ C ↔ x ∈ U) :
    total w C = total w U := by
  apply Finset.sum_congr rfl
  intro x _
  by_cases h : w x = 0
  · rw [h,ite_self,ite_self]
  rw [e x h]

theorem Follows.detects (t : Follows F (occupied w) A B)
    (d : Detects F w B) : Detects F w A := by
  obtain ⟨x,k⟩ := d
  let C := {y | ∃ z ∈ occupied w, z ∈ block F B x ∧ y ∈ block F A z}
  have r : Readable F A C := by
    intro y z e
    constructor
    · rintro ⟨u,p,g,l⟩
      exact ⟨u,p,g,fun i h => (F i).trans (l i h) (e i h)⟩
    rintro ⟨u,p,g,l⟩
    exact ⟨u,p,g,fun i h => (F i).trans (l i h) ((F i).symm (e i h))⟩
  refine detects_iff.mpr ⟨C,r,fun n => k ((total_congr_on ?_).trans n)⟩
  intro y p
  refine ⟨fun m => ⟨_,p,m,fun i _ => (F i).refl _⟩,?_⟩
  rintro ⟨z,b,m,u⟩
  exact fun i v => (F i).trans (m i v) (t z b y p u i v)

theorem Copies.subfamily (h : Copies F w A) (b : B.Finite) :
    ∃ C ⊆ A, C.ncard ≤ B.ncard ∧ Follows F (occupied w) C B := by
  induction B,b using Set.Finite.induction_on with
  | empty => exact ⟨∅,Set.empty_subset _,le_rfl,fun _ _ _ _ _ _ g => g.elim⟩
  | @insert i B n f ih =>
    obtain ⟨D,p,q,d⟩ := ih
    rw [Set.ncard_insert_of_notMem n f]
    rcases h i with k|⟨u,k⟩
    · refine ⟨D,p,q.trans (Nat.le_succ _),?_⟩
      rintro x a y b g j (rfl|m)
      · exact k x a y b
      exact d x a y b g j m
    refine ⟨insert u.val D,?_,(Set.ncard_insert_le _ _).trans (Nat.succ_le_succ q),?_⟩
    · rintro _ (rfl|m)
      · exact u.property
      exact p m
    rintro x a y b g j (rfl|m)
    · exact (k x a y b).mp (g _ (.inl rfl))
    exact d x a y b (fun _ l => g _ (.inr l)) j m

theorem Copies.least (h : Copies F w A) (p : Essential F w A) (b : B.Finite)
    (d : Detects F w B) : A.ncard ≤ B.ncard := by
  obtain ⟨C,l,v,g⟩ := h.subfamily b
  exact (Set.ncard_le_ncard (p.2 C l (g.detects d)) (p.finite.subset l)).trans v

theorem Tight.copies (t : Tight F w A) (g : SimpleWeights w) : Copies F w A := by
  intro k
  rcases t.all_readings g k with a|a
  · exact .inl a
  exact .inr a.exists

theorem tight_copies (g : SimpleWeights w) :
    Tight F w A ↔ Essential F w A ∧ (occupied w).ncard = 2 ^ A.ncard ∧ Copies F w A :=
  ⟨fun t => ⟨t.1,t.2.1,t.copies g⟩,fun m =>
    ⟨m.1,m.2.1,fun _ => m.2.2.least m.1⟩⟩


#print axioms total_congr_on
#print axioms Follows.detects
#print axioms Copies.subfamily
#print axioms Copies.least
#print axioms Tight.copies
#print axioms tight_copies

end Contrast

end GaloisForLFunctions.HTGeometry.Distinctions
