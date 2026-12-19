import GaloisForLFunctions.HTGeometry.Distinctions.NoChangeOfSide

/-!
# Every two-reading response is an invariant choice

The selection is constant along every pair of reports
on a common sample. It is uniquely determined on all
values participating in a disagreement.
-/

open scoped Classical
noncomputable section

namespace GaloisForLFunctions.HTGeometry.Distinctions

namespace Samples

open Statements.Tests Statements.Tests.Collections

variable {X Y Z I J W : Type*} {x y : X} {a b c d : Z}
  {i j : I} {F : I → X → Z} {f g : X → Z}

variable {A B : Sample X Z} {U V : Set Z} {S : Set X}
  {T : Sample X Z → Set Z} {L : Set (Sample X Z) → Set (Sample X Z)}


def prefer (T : Sample X Z → Set Z) (f g : X → Z) (U : Set Z) :=
  ¬ Owns T g U ∨
    (Owns T f U ∧ ∃ A : Sample X Z, report f A = U ∧ report g A ≠ U)

theorem Available.left (h : Available (duo f g) T) (n : report f A ≠ report g A) :
    prefer T f g (report f A) ↔ Owns T f (report f A) :=
  ⟨fun p => p.elim (h.either _).resolve_right And.left,
    fun p => .inr ⟨p,A,rfl,n.symm⟩⟩

theorem Available.right (h : Available (duo f g) T) (n : report f A ≠ report g A) :
    prefer T f g (report g A) ↔ ¬Owns T g (report g A) := by
  refine ⟨fun p => ?_,Or.inl⟩
  rcases p with d|⟨p,B,r,s⟩
  · exact d
  exact fun q => h.no_turn p q rfl n r s

theorem Available.invariant (h : Available (duo f g) T) :
    Common f g (prefer T f g) := by
  intro A
  by_cases n : report f A = report g A
  · rw [n]
  rw [h.left n,h.right n]
  exact ⟨fun p => p.forbids rfl (Ne.symm n),(duo_iff.mp h A).resolve_right⟩

theorem Available.choice (h : Available (duo f g) T) :
    T = select f g (prefer T f g) := by
  funext A
  have t := duo_iff.mp h A
  by_cases n : report f A = report g A
  · have u : T A = report g A :=
      t.elim (fun p => (p A rfl).trans n) fun p => p A rfl
    rw [select,n,u]
    split <;> rfl
  by_cases q : prefer T f g (report f A)
  · rw [select,if_pos q]
    exact (h.left n |>.mp q) A rfl
  rw [select,if_neg q]
  exact (t.resolve_left (mt (h.left n).mpr q)) A rfl

theorem selection :
    Available (duo f g) T ↔ ∃ P, Common f g P ∧ T = select f g P := by
  refine ⟨fun k => ⟨_,k.invariant,k.choice⟩,?_⟩
  rintro ⟨P,t,rfl⟩
  exact t.dual

theorem select_unique {P Q : Set Z → Prop} (h : Common f g P) (k : Common f g Q) :
    select f g P = select f g Q ↔
      ∀ A, report f A ≠ report g A → (P (report f A) ↔ Q (report f A)) ∧
        (P (report g A) ↔ Q (report g A)) := by
  constructor
  · intro t A n
    have b := congrFun t A
    have l : P (report f A) ↔ Q (report f A) := by
      refine ⟨fun p => by_contra fun r => n ?_,fun r => by_contra fun p => n ?_⟩
      · rwa [select,select,if_pos p,if_neg r] at b
      rw [select,select,if_pos r,if_neg p] at b
      exact b.symm
    exact ⟨l,(h A).symm.trans (l.trans (k A))⟩
  intro t
  funext A
  by_cases n : report f A = report g A
  · rw [select,select,n]
    split <;> split <;> rfl
  rw [select,select,propext (t A n).1]

#print axioms Available.left
#print axioms Available.right
#print axioms Available.invariant
#print axioms Available.choice
#print axioms selection
#print axioms select_unique

end Samples

end GaloisForLFunctions.HTGeometry.Distinctions
