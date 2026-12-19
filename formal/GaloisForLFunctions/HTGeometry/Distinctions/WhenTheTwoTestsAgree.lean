import GaloisForLFunctions.HTGeometry.Distinctions.TwoColumnsLost

/-!
# When minimizing changed questions agrees with minimizing moved items

For a closed table with pure exchange, the two notions of
first movement coincide with precisely two exceptions.
Both exceptions can be read without knowing any changes.
-/

open scoped Classical
noncomputable section

namespace GaloisForLFunctions.HTGeometry.Distinctions

namespace Statements.Experiments

open Readings.Incidence.Changes

variable {X Y : Type*} {H : Set (Set X)} {D E : Set X} {f g k : X → X} {x y : X}
  {M : Set (X → X)}

namespace Rows

variable {Q : Type*} {a : Q → Set X} {i j l m p q : Q} {s t : Q → Q} {U V W : Set Q}

open Equiv

theorem fixed_subset (s : Q → Q) : (moved s)ᶜ ⊆ Set.range s :=
  fun x t => ⟨x,by_contra fun n => t n⟩

theorem third (e : moved s = {i,j}) (n : ¬ Function.Injective s) :
    ∃ z : Q, z ∉ ({i,j} : Set Q) := by
  by_contra t
  have l (z : Q) : z = i ∨ z = j := by_contra fun k => t ⟨z,k⟩
  have u : s i ≠ i := e.ge (.inl rfl)
  have v : s j ≠ j := e.ge (.inr rfl)
  have p := (l (s i)).resolve_left u
  have q := (l (s j)).resolve_right v
  apply n
  intro x y z
  rcases l x with rfl|rfl <;> rcases l y with rfl|rfl <;> grind only

theorem only_small [Nontrivial Q] (d : Reduced a) (h : Pure a) (c : ClosedPatterns a)
    (r : Valid a s) (b : i ≠ j) (e : moved s = {i,j}) (n : ¬ Function.Injective s) :
    Nat.card Q = 3 ∨ Nat.card Q = 4 := by
  have k : ¬ Function.Surjective (row a) := fun t => h.no_copy d i j b (fun _ _ => t _)
  have o := finite_rank d h.1 c k r n
  have f : (moved s).Finite := by rw [e]; exact (Set.finite_singleton j).insert i
  haveI : Finite Q := Set.finite_univ_iff.mp
    (by rw [← Set.union_compl_self (moved s)]; exact f.union (o.subset (fixed_subset s)))
  obtain ⟨z,m⟩ := third e n
  have a := Set.ncard_le_card (insert z ({i,j} : Set Q))
  rw [Set.ncard_insert_of_notMem m,Set.ncard_pair b] at a
  have w := Set.ncard_le_ncard (fixed_subset s)
  rw [e,Set.ncard_compl,Set.ncard_pair b] at w
  have u := half_rank d h.1 k r n
  omega

theorem two_tests [Nontrivial Q] (d : Reduced a) (h : Pure a) (c : ClosedPatterns a) :
    SameFirst a ↔ ¬ Collision a := by
  rw [same_first d h]
  refine ⟨fun k w => w.fails k,fun k s l i j n e => by_contra fun z => k ?_⟩
  refine ⟨h.1.extremes d c l z,?_⟩
  rcases only_small d h c l n e z with m|m
  · exact .inl m
  refine .inr ⟨m,?_⟩
  haveI : Finite Q := by
    by_contra b
    haveI := not_finite_iff_infinite.mp b
    rw [Nat.card_eq_zero_of_infinite] at m
    contradiction
  have u : (moved s)ᶜ.ncard = 2 := by rw [e,Set.ncard_compl,Set.ncard_pair n,m]
  obtain ⟨p,q,o,t⟩ := Set.ncard_eq_two.mp u
  obtain ⟨x,b⟩ := fixed_subset s (t.ge (.inl rfl))
  obtain ⟨y,w⟩ := fixed_subset s (t.ge (.inr rfl))
  have v := (singular d h.1 c z).mp l
  refine ⟨s ⁻¹' {p},⟨x,b⟩,⟨y,fun a => o ((show s y = p from a).symm.trans w)⟩,v _,?_⟩
  rw [← Set.preimage_compl]
  exact v _

theorem finite_classification [Finite Q] [Nontrivial Q] (d : Function.Injective a) :
    Pure a ∧ SameFirst a ↔ Counts a ∧ ¬ Collision a := by
  constructor
  · rintro ⟨h,k⟩
    exact ⟨(pure_iff d).mp h,(two_tests ⟨d,h.distinct d⟩ h (finite_closed a)).mp k⟩
  rintro ⟨l,u⟩
  have h := (pure_iff d).mpr l
  exact ⟨h,(two_tests ⟨d,l.1⟩ h (finite_closed a)).mpr u⟩

#print axioms fixed_subset
#print axioms third
#print axioms only_small
#print axioms two_tests
#print axioms finite_classification

end Rows

end Statements.Experiments

end GaloisForLFunctions.HTGeometry.Distinctions
