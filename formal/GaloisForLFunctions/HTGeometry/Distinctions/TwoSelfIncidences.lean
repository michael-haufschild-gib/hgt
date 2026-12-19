import GaloisForLFunctions.HTGeometry.Distinctions.FirstDiagonals

/-!
# The two items of an elementary reading

For a minimal loss its truth reading is precisely the set of
self-incidences of its assigned predicates. These items are
the complements of the two atoms lost.
-/

open scoped Classical
noncomputable section

namespace GaloisForLFunctions.HTGeometry.Distinctions

namespace Statements

open Loss

variable {B : Type*} [BooleanAlgebra B] {x y z b c d r s : B} {u v w : Loss B}

variable {C : Type*} [BooleanAlgebra C]

namespace Readings

open Feasible

variable {S T : Set (Loss B)} {F : Set (Loss C)} {a p q m : B}

variable {i j k : Item B} {e : Item B ≃ Item C} {f : B ≃o C}

namespace Incidence

variable {g : Equiv.Perm (Item B)} {l : B ≃o B} {t : Item B ≃ family B}

variable {f₁ f₂ : B ≃o B} {t' : Item B ≃ family B}

def missing (h : Ample B) (a : IsAtom x) : Item B :=
  ⟨xᶜ,h.other a,mt compl_eq_top.mp a.1⟩

theorem missing_injective (h : Ample B) (a : IsAtom x) (b : IsAtom y) :
    missing h a = missing h b ↔ x = y := by
  rw [Subtype.ext_iff]
  exact compl_inj_iff

theorem missing_member (h : Ample B) (a : IsAtom x) :
    missing h a ∈ row i ↔ x ≤ i.val := by
  rw [transpose,member]
  change xᶜᶜ < i.val ↔ _
  rw [compl_compl]
  exact ⟨fun t => t.le,fun t => lt_of_le_of_ne t fun e => i.property.1.2 (e ▸ a)⟩

theorem reading_pair (h : Ample B) (a : IsAtom x) (b : IsAtom y) (n : x ≠ y) :
    yes (forget (x ⊔ y)) = {missing h a,missing h b} := by
  have v := wide.mp (pair_loss a b n).1
  ext i
  rw [erasure,← compl_lt_compl_iff_lt (x := (x ⊔ y)ᶜ),compl_compl]
  constructor
  · intro t
    rcases parts a b t.le with p|p|p|p
    · exact (i.property.2 (compl_eq_bot.mp p)).elim
    · exact .inl (Subtype.ext ((compl_compl _).symm.trans (congrArg (·ᶜ) p)))
    · exact .inr (Subtype.ext ((compl_compl _).symm.trans (congrArg (·ᶜ) p)))
    exact (t.ne p).elim
  rintro (rfl|rfl)
  · change xᶜᶜ < x ⊔ y
    rw [compl_compl]
    exact lt_of_le_of_ne le_sup_left fun e => v.2 (e ▸ a)
  change yᶜᶜ < x ⊔ y
  rw [compl_compl]
  exact lt_of_le_of_ne le_sup_right fun e => v.2 (e ▸ b)

theorem two_readings (h : Ample B) (m : IsAtom u) : (yes u).ncard = 2 := by
  obtain ⟨x,y,a,b,n,rfl⟩ := Loss.minimal.mp m
  rw [reading_pair h a b n,Set.ncard_pair (mt (missing_injective h a b).mp n)]

theorem Acts.subset (k : Acts t u) : diagonal t ⊆ yes u := by
  obtain ⟨l,rfl⟩ := k
  intro i r
  apply always_in.mpr
  rw [← turn_meet]
  exact (self_incidence.mp r).disjoint.symm.eq_bot

theorem Acts.elementary (h : Ample B) (k : Acts t u) (a : IsAtom u) :
    diagonal t = yes u := by
  have m := two_readings h a
  have n : (diagonal t).Nonempty := by
    obtain ⟨l,rfl⟩ := k
    exact (marked h l).mpr a.1
  obtain ⟨x,p,y,q,d⟩ := at_least_two k.symmetric n
  have b : {x,y} ⊆ diagonal t := Set.pair_subset_iff.mpr ⟨p,q⟩
  have f := Set.finite_of_ncard_ne_zero (show (yes u).ncard ≠ 0 by rw [m]; decide)
  have z := Set.eq_of_subset_of_ncard_le (b.trans k.subset) (by rw [m,Set.ncard_pair d]) f
  exact Set.Subset.antisymm k.subset (z.ge.trans b)

theorem elementary (h : Ample B) : Primitive t ↔ ∃ u, IsAtom u ∧ Acts t u := by
  constructor
  · intro k
    obtain ⟨u,m,_⟩ := (observation h).mp k.1
    exact ⟨_,k.atom h m,m⟩
  rintro ⟨u,a,k⟩
  exact primitive_of_two k.symmetric (by rw [k.elementary h a,two_readings h a])

theorem arity : Primitive t ↔ Symmetric t ∧ (diagonal t).ncard = 2 := by
  refine ⟨fun k => ⟨k.1,?_⟩,fun p => primitive_of_two p.1 p.2⟩
  obtain ⟨i,_⟩ := k.2.1
  have h : Ample B := ⟨_,i.property⟩
  obtain ⟨u,a,j⟩ := (elementary h).mp k
  rw [j.elementary h a,two_readings h a]

#print axioms missing_member
#print axioms reading_pair
#print axioms two_readings
#print axioms Acts.subset
#print axioms Acts.elementary
#print axioms elementary
#print axioms arity

end Incidence

end Readings

end Statements

end GaloisForLFunctions.HTGeometry.Distinctions
