import GaloisForLFunctions.HTGeometry.Distinctions.AllAssignmentFamilies

/-!
# Universal gluing tested by disjoint families

The gluing principle is equivalent to one restricted to
families of disjoint binary losses. It holds for arbitrary
finite systems of assignments, and for all families on
complete logics.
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

namespace Unions

variable {f : B → B}

variable {A : Set (Item B ≃ family B)}

def assignments (S : Set (Loss B)) := {t | ∃ u ∈ S, Acts t u}

theorem symm_family (S : Set (Loss B)) : ∀ t ∈ assignments S, Symmetric t := by
  rintro _ ⟨_,_,k⟩
  exact k.symmetric

theorem recovered_family (h : Ample B) (k : Coherent S) :
    losses (assignments S) = S := by
  ext u
  constructor
  · rintro ⟨t,⟨v,m,a⟩,b⟩
    exact a.unique h b ▸ m
  intro p
  have g : Acts (assign (k.binary p).orderIso) u := ⟨k.binary p,rfl⟩
  exact ⟨_,⟨_,p,g⟩,g⟩

theorem all_families (h : Ample B) : Joins B ↔
    ∀ A : Set (Item B ≃ family B), (∀ p ∈ A, Symmetric p) → Consistent A →
      ∃! t, LeastExtension A t := by
  constructor
  · intro k A a m
    obtain ⟨u,g⟩ := k _ ((coherent h a).mp m)
    exact (arbitrary_gluing h a).mpr ⟨m,hull_iff.mp ⟨_,g.hull⟩⟩
  intro k S m
  have a := symm_family S
  have b := recovered_family h m
  have c := (coherent h a).mpr (b.symm ▸ m)
  have g := ((arbitrary_gluing h a).mp (k _ a c)).2
  rw [b] at g
  exact exists_iff.mpr ⟨m,hull_iff.mpr g⟩

theorem finite_family (h : Ample B) (a : ∀ p ∈ A, Symmetric p) (m : A.Finite) :
    (∃! t, LeastExtension A t) ↔ Consistent A := by
  let g (t : Item B ≃ family B) :=
    if v : t ∈ A then ((observation h).mp (a t v)).exists.choose else ⊥
  have l : losses A ⊆ g '' A := by
    rintro u ⟨t,v,r⟩
    refine ⟨t,v,?_⟩
    unfold g
    rw [dif_pos v]
    exact ((observation h).mp (a t v)).exists.choose_spec.unique h r
  exact (arbitrary_gluing h a).trans (and_iff_left
    (hull_iff.mp (finite_hull ((m.image g).subset l))))

theorem complete_family {D : Type*} [CompleteBooleanAlgebra D]
    {A : Set (Item D ≃ family D)} (h : Ample D) (a : ∀ p ∈ A, Symmetric p) :
    (∃! t, LeastExtension A t) ↔ Consistent A :=
  (arbitrary_gluing h a).trans (and_iff_left (hull_iff.mp ⟨_,complete_hull _⟩))

#print axioms recovered_family
#print axioms all_families
#print axioms finite_family
#print axioms complete_family

end Unions

end Incidence

end Readings

end Statements

end GaloisForLFunctions.HTGeometry.Distinctions
