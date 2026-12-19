import GaloisForLFunctions.HTGeometry.Distinctions.ThreeMatchings

/-!
# The fibres of the diagonal map

A fibre on symmetric assignments has one or three elements.
There is at most one three-element fibre, and it occurs
exactly when four atoms exhaust truth.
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

def Exceptional (t : Item B ≃ family B) :=
  ∃ f : B ≃o B, Perfect f ∧ t = assign f

def Same {X : Type*} {H : Set (Set X)} (t s : X ≃ H) :=
  Symmetric s ∧ diagonal s = diagonal t

theorem same_test (h : Ample B) (s : Symmetric t) :
    Same t t' ↔ t' = t ∨ Exceptional t ∧ Exceptional t' := by
  constructor
  · rintro ⟨k,e⟩
    exact ((diagonal_test h s k).mp e.symm).imp Eq.symm
      fun ⟨⟨f,a,b,v⟩,⟨g,c,d,w⟩⟩ => ⟨⟨_,⟨a,b⟩,v⟩,⟨_,⟨c,d⟩,w⟩⟩
  rintro (rfl|⟨⟨f,a,rfl⟩,⟨g,b,rfl⟩⟩)
  · exact ⟨s,rfl⟩
  exact ⟨assigns b.1,(ambiguity h b.1 a.1).mpr (.inr ⟨b.2,a.2⟩)⟩

theorem Exceptional.same (h : Ample B) (k : Exceptional t) :
    Same t t' ↔ Exceptional t' := by
  obtain ⟨f,a,rfl⟩ := k
  rw [same_test h (assigns a.1)]
  exact ⟨by rintro (rfl|p); exact ⟨_,a,rfl⟩; exact p.2,fun b => .inr ⟨⟨_,a,rfl⟩,b⟩⟩

theorem Four.all (k : Four a b c d) : ∃ t u v : Item B ≃ family B,
    t ≠ u ∧ t ≠ v ∧ u ≠ v ∧ ∀ s, Exceptional s ↔ s = t ∨ s = u ∨ s = v := by
  obtain ⟨f,g,j,p,q,r,e⟩ := k.three
  have i := assign_injective k.ample
  refine ⟨assign f,assign g,assign j,fun z => p (i z),fun z => q (i z),fun z => r (i z),fun s => ⟨?_,?_⟩⟩
  · rintro ⟨l,h,rfl⟩
    simpa only [i.eq_iff] using (e l).mp h
  rintro (rfl|rfl|rfl)
  · exact ⟨_,(e f).mpr (.inl rfl),rfl⟩
  · exact ⟨_,(e g).mpr (.inr (.inl rfl)),rfl⟩
  exact ⟨_,(e j).mpr (.inr (.inr rfl)),rfl⟩

theorem Exceptional.partition (k : Exceptional t) : ∃ a b c d : B, Four a b c d := by
  obtain ⟨f,h,_⟩ := k
  exact h.2.partition

theorem Exceptional.fibre (k : Exceptional t) : ∃ u v w : Item B ≃ family B,
    u ≠ v ∧ u ≠ w ∧ v ≠ w ∧ ∀ s, Same t s ↔ s = u ∨ s = v ∨ s = w := by
  obtain ⟨a,b,c,d,l⟩ := k.partition
  obtain ⟨u,v,w,p,q,r,e⟩ := l.all
  exact ⟨_,_,_,p,q,r,fun s => (k.same l.ample).trans (e s)⟩

theorem exception_iff : (∃ t s : Item B ≃ family B, Symmetric t ∧ Same t s ∧ t ≠ s) ↔
    ∃ a b c d : B, Four a b c d := by
  constructor
  · rintro ⟨t,s,k,e,n⟩
    have h : Ample B := by
      by_contra m
      exact n (Equiv.ext fun i => (m ⟨_,i.property⟩).elim)
    exact (((same_test h k).mp e).resolve_left n.symm).1.partition
  rintro ⟨a,b,c,d,l⟩
  obtain ⟨t,u,v,n,_,_,e⟩ := l.all
  have k := (e t).mpr (.inl rfl)
  refine ⟨t,u,?_,(k.same l.ample).mpr ((e u).mpr (.inr (.inl rfl))),n⟩
  obtain ⟨f,a,rfl⟩ := k
  exact assigns a.1

#print axioms same_test
#print axioms Exceptional.same
#print axioms Four.all
#print axioms Exceptional.fibre
#print axioms exception_iff

end Incidence

end Readings

end Statements

end GaloisForLFunctions.HTGeometry.Distinctions
