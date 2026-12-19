import GaloisForLFunctions.HTGeometry.Distinctions.NoCommonEndpoint

/-!
# At least three answers must each have a second witness

Take all singleton classes, with one further whole class.
No mixed pair in the set has spares on both sides. An
outside pair supplies two repeated answers.
-/

open scoped Classical
noncomputable section

namespace GaloisForLFunctions.HTGeometry.Distinctions

namespace Statements

namespace Tests

open Loss Observations Records

variable {X Y Z I : Type*} {x y z : X} {s t r : Setoid X} {A D H : Set X}
  {u v w : Loss (Set X)} {f : X → Y} {g : X → Z}

namespace Collections

variable {V : I → Type*} {F : ∀ i, X → V i}

variable {n m : ℕ}

variable {a b c d e l p q : X} {J : Type*} {j k : I}

variable {P Q : I → X}

def Twin (g : X → Z) (x y : X) := g x = g y ∧ x ≠ y

def Repeats (g : X → Z) (x : X) := ∃ y, Twin g x y

def ThreeTwins (g : X → Z) :=
  ∃ a b c, g a ≠ g b ∧ g a ≠ g c ∧ g b ≠ g c ∧
    Repeats g a ∧ Repeats g b ∧ Repeats g c

theorem Spare.repeats (m : Spare g A x) : Repeats g x := by
  obtain ⟨y,_,p,t⟩ := m
  exact ⟨y,t.symm,p.symm⟩

theorem Repeats.same (h : Repeats g x) (e : g x = g y) : Repeats g y := by
  by_cases t : x = y
  · exact t ▸ h
  exact ⟨x,e.symm,Ne.symm t⟩

theorem Covers.away (h : Covers g P Q) (z : Z) :
    ∃ i, g (P i) ≠ z ∧ g (Q i) ≠ z ∧ Repeats g (P i) ∧ Repeats g (Q i) := by
  let S := {x | g x = z ∨ ¬Repeats g x}
  have b {x} (p : Spare g S x) : g x = z := by
    have r := p.repeats
    obtain ⟨a,m,_,l⟩ := p
    exact l.symm.trans (m.resolve_right (not_not.mpr (r.same l.symm)))
  obtain ⟨i,t⟩ := h.2 S
  rcases t with ⟨a,c⟩|⟨m,n⟩
  · exact ⟨i,fun e => a (.inl e),fun e => c (.inl e),
      by_contra fun t => a (.inr t),by_contra fun t => c (.inr t)⟩
  exact (h.1 i ((b m).trans (b n).symm)).elim

theorem Covers.three_twins (h : Covers g P Q) : ThreeTwins g := by
  obtain ⟨i,_⟩ := h.2 ∅
  obtain ⟨j,_,_,a,_⟩ := h.away (g (P i))
  obtain ⟨k,t,p,b,c⟩ := h.away (g (P j))
  exact ⟨P j,P k,Q k,t.symm,p.symm,h.1 k,a,b,c⟩

theorem Covers.omits (h : Covers g P Q) (z : Z) :
    ∃ i, g (P i) ≠ z ∧ g (Q i) ≠ z := by
  obtain ⟨i,a,b,_⟩ := h.away z
  exact ⟨i,a,b⟩

#print axioms Spare.repeats
#print axioms Repeats.same
#print axioms Covers.away
#print axioms Covers.three_twins
#print axioms Covers.omits

end Collections

end Tests

end Statements

end GaloisForLFunctions.HTGeometry.Distinctions
