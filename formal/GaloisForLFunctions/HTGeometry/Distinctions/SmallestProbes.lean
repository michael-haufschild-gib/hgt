import GaloisForLFunctions.HTGeometry.Distinctions.OccupiedHistories

/-!
# Equality in the bound for a smallest detector

When no smaller detector exists and the support has
the least possible cardinality, every detector of that
size has the same properties. Its coordinates identify
a full binary cube on the nonzero histories.
-/

open scoped Classical
noncomputable section

namespace GaloisForLFunctions.HTGeometry.Distinctions

namespace Contrast

open Records Laws Observations

variable {I X R : Type*} [Fintype X] [AddCommGroup R]
  {F : I → Setoid X} {w : X → R} {A B : Set I} {o x y z v : X}
  {i j k : I} {D E : Set A} {C U : Set X}


def Tight (F : I → Setoid X) (w : X → R) (A : Set I) :=
  Essential F w A ∧ (occupied w).ncard = 2 ^ A.ncard ∧
    ∀ B, B.Finite → Detects F w B → A.ncard ≤ B.ncard

theorem tight_iff :
    Tight F w A ↔ Detects F w A ∧ A.Finite ∧ (occupied w).ncard ≤ 2 ^ A.ncard ∧
      ∀ B, B.Finite → Detects F w B → A.ncard ≤ B.ncard := by
  refine ⟨fun t => ⟨t.1.1,t.1.finite,t.2.1.le,t.2.2⟩,fun ⟨d,f,p,l⟩ => ?_⟩
  have h : Essential F w A :=
    ⟨d,fun B b k => (Set.eq_of_subset_of_ncard_le b (l B (f.subset b) k) f).ge⟩
  exact ⟨h,le_antisymm p h.occupied_size,l⟩

namespace Tight

variable (t : Tight F w A)
include t

theorem change (d : Detects F w B) (f : B.Finite) (c : B.ncard ≤ A.ncard) :
    Tight F w B := by
  have e := le_antisymm c (t.2.2 B f d)
  exact tight_iff.mpr ⟨d,f,by rw [e,t.2.1],fun U l b => e.le.trans (t.2.2 _ l b)⟩

theorem nonempty : (occupied w).Nonempty := by
  obtain ⟨x,p⟩ := t.1.populated
  exact ⟨x,p.1⟩

theorem branches : Branches F A (occupied w) := t.1.sharp_branches t.2.1

theorem cube (p : o ∈ occupied w) :
    Function.Bijective (fun x : occupied w => pattern F A o x.val) :=
  (t.branches.sharp p (Set.toFinite _)).mp (by rw [Nat.card_coe_set_eq,t.2.1])

theorem labels (p : o ∈ occupied w) (a : x ∈ occupied w) (b : y ∈ occupied w) (u : A) :
    F u.val x y ↔ (u ∈ pattern F A o x ↔ u ∈ pattern F A o y) :=
  t.branches.rigid p (Set.toFinite _) (by rw [Nat.card_coe_set_eq,t.2.1]) a b u

theorem separated (a : x ∈ occupied w) (b : y ∈ occupied w)
    (k : y ∈ block F A x) : x = y :=
  ((t.branches.equality a (Set.toFinite _)).mp
    (by rw [Nat.card_coe_set_eq,t.2.1])).1 _ a _ b k

theorem binary (u : A) : Narrow (Setoid.comap (Subtype.val : occupied w → X) (F u.val)) := by
  obtain ⟨x,a⟩ := t.nonempty
  exact ((t.branches.equality a (Set.toFinite _)).mp
    (by rw [Nat.card_coe_set_eq,t.2.1])).2 u

theorem next (a : x ∈ occupied w) (j : A) :
    ∃ y ∈ occupied w, y ∈ block F (A \ {j.val}) x ∧ x ≠ y := by
  obtain ⟨y,b,k,n⟩ := t.branches x a j
  exact ⟨y,b,k,fun e => n (e ▸ (F j.val).refl _)⟩

theorem at_most_two (a : x ∈ occupied w) (b : y ∈ occupied w)
    (c : z ∈ occupied w) (u : A) (h : y ∈ block F (A \ {u.val}) x)
    (g : z ∈ block F (A \ {u.val}) x) : x = y ∨ y = z ∨ x = z := by
  rcases t.binary u ⟨_,a⟩ ⟨_,b⟩ ⟨_,c⟩ with e|e|e
  · exact .inl (t.separated a b (full_of_missing u h e))
  · exact .inr (.inl (t.separated b c (full_of_missing u
      (fun i m => (F i).trans ((F i).symm (h i m)) (g i m)) e)))
  exact .inr (.inr (t.separated a c (full_of_missing u g e)))

end Tight


#print axioms tight_iff
#print axioms Tight.change
#print axioms Tight.nonempty
#print axioms Tight.branches
#print axioms Tight.cube
#print axioms Tight.labels
#print axioms Tight.separated
#print axioms Tight.binary
#print axioms Tight.next
#print axioms Tight.at_most_two

end Contrast

end GaloisForLFunctions.HTGeometry.Distinctions
