import GaloisForLFunctions.HTGeometry.Distinctions.AllCompatibilityPatterns

/-!
# The least state space at a prescribed failure

For any finite nonempty set of directions take one ordinary cube
and one cube with opposite vertices identified. This realizes the
sharp bound on the number of states for an obstruction of commuting
involutions.
-/

open scoped Classical
noncomputable section

namespace GaloisForLFunctions.HTGeometry.Distinctions

namespace Dynamics

open Records Laws Contrast Observations

variable {X I : Type*} {F : I → X → X} {A B D E : Set I} {i j : I}
  {f g : X → X} {P Q : Set X} {x y z : X}

def twoTypes (A : Set I) (b : Bool) := if b then line A else line ∅

def exampleSystem (A : Set I) := switches A (twoTypes A)

theorem example_laws (A : Set I) : CommutingInvolutions (exampleSystem A) A :=
  switches_regular _ _

theorem types_linear (A : Set I) (b : Bool) : Linear (twoTypes A b) := by
  cases b <;> exact line_linear _

theorem example_test (a : A.Finite) (n : A.Nonempty) (l : B ⊆ A) :
    Observable (exampleSystem A) B ↔ ¬ A ⊆ B := by
  rw [exampleSystem,common_relations l (types_linear A)]
  constructor
  · intro t g
    have e : A ∈ line ∅ ∩ parts B :=
      (t true false).le (show A ∈ line A ∩ parts B from ⟨Or.inr rfl,a,g⟩)
    exact n.ne_empty (e.1.elim id id)
  intro h i j
  have eq (b : Bool) : twoTypes A b ∩ parts B = {∅} := by
    ext D
    constructor
    · rintro ⟨p,d⟩
      cases b
      · exact (show D ∈ line ∅ from p).elim id id
      exact (show D ∈ line A from p).elim id fun e => (h (e ▸ d.2)).elim
    rintro rfl
    exact ⟨(types_linear _ _).1,(parts_linear B).1⟩
  exact (eq i).trans (eq j).symm

theorem example_minimal (a : A.Finite) (n : A.Nonempty) :
    Obstruction (exampleSystem A) A :=
  ⟨fun k => (example_test a n Set.Subset.rfl).mp k Set.Subset.rfl,
    fun _ l => (example_test a n l.1).mpr l.2⟩

namespace Obstruction

theorem disjoint_shapes (k : Obstruction F A) (h : CommutingInvolutions F A)
    (p : move F A x = x) (q : move F A y ≠ y) :
    Disjoint (orbit F A y) (orbit F A x) := by
  apply orbit_disjoint h
  intro e
  exact q (show A ∈ stabilizer F A y from
    (stable_along h (h.same_region.mpr e)).le ⟨whole k.finite,p⟩).2

theorem union_size (k : Obstruction F A) (h : CommutingInvolutions F A)
    (p : move F A x = x) (q : move F A y ≠ y) :
    (orbit F A y ∪ orbit F A x).ncard = 2 ^ A.ncard + 2 ^ (A.ncard - 1) := by
  rw [Set.ncard_union_eq (k.disjoint_shapes h p q)
    (orbit_finite k.finite _ _) (orbit_finite k.finite _ _),k.full_size h q,k.folded_size h p]

end Obstruction

theorem just_two (A : Set I) :
    orbit (exampleSystem A) A (centre A (twoTypes A) false) ∪
      orbit (exampleSystem A) A (centre A (twoTypes A) true) = Set.univ := by
  apply Set.eq_univ_of_forall
  intro p
  have v := visits p
  change p ∈ orbit (exampleSystem A) A (centre A (twoTypes A) p.val.1) at v
  cases t : p.val.1
  · rw [t] at v; exact Or.inl v
  rw [t] at v; exact Or.inr v

theorem two_base_points (a : A.Finite) (n : A.Nonempty) :
    move (exampleSystem A) A (centre A (twoTypes A) true) = centre A (twoTypes A) true ∧
    move (exampleSystem A) A (centre A (twoTypes A) false) ≠ centre A (twoTypes A) false := by
  have t (b : Bool) := restricted_stabilizer (A := A) Set.Subset.rfl (types_linear A)
    (centre A (twoTypes A) b)
  constructor
  · exact (show A ∈ stabilizer (exampleSystem A) A (centre A (twoTypes A) true) from
      (t true).ge ⟨Or.inr rfl,whole a⟩).2
  intro e
  have k : A ∈ line ∅ ∩ parts A := (t false).le ⟨whole a,e⟩
  exact n.ne_empty (k.1.elim id id)

theorem sharp_size (a : A.Finite) (n : A.Nonempty) :
    Nat.card (Bundle A (twoTypes A)) = 2 ^ A.ncard + 2 ^ (A.ncard - 1) := by
  obtain ⟨p,q⟩ := two_base_points a n
  have v := (example_minimal a n).union_size (example_laws _) p q
  rwa [just_two A,Set.ncard_univ] at v

theorem example_finite (a : A.Finite) : Finite (Bundle A (twoTypes A)) := by
  apply Set.finite_univ_iff.mp
  rw [← just_two A]
  exact (orbit_finite a _ _).union (orbit_finite a _ _)

theorem sharp_bound [Finite X] (k : Obstruction F A) (h : CommutingInvolutions F A)
    (p : move F A x = x) (q : move F A y ≠ y) :
    Nat.card X = 2 ^ A.ncard + 2 ^ (A.ncard - 1) ↔ orbit F A y ∪ orbit F A x = Set.univ := by
  rw [← k.union_size h p q,← Set.ncard_univ]
  exact ⟨fun e => Set.eq_of_subset_of_ncard_le (Set.subset_univ _) e.le,
    fun e => by rw [e]⟩

#print axioms example_test
#print axioms example_minimal
#print axioms Obstruction.union_size
#print axioms just_two
#print axioms two_base_points
#print axioms sharp_size
#print axioms example_finite
#print axioms sharp_bound

end Dynamics

end GaloisForLFunctions.HTGeometry.Distinctions
