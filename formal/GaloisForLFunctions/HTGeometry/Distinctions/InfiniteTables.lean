import GaloisForLFunctions.HTGeometry.Distinctions.RecoveringTheCutoffs

/-!
# Recognition on infinitely many questions

In an infinite closed table the four-column exception
disappears. Distinct profiles and two finite cutoffs are
both necessary and sufficient for pure exchange.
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

variable {b c n : ℕ}

theorem closed_no_copy [Nontrivial Q] (d : Reduced a) (h : Symmetric a)
    (r : ClosedPatterns a) (m : ¬ Function.Surjective (row a)) : NoCopy a := by
  intro i j n t
  apply m
  intro V
  apply r
  intro W w
  obtain ⟨U,p,s⟩ := seed d h V
  obtain ⟨T,y,k,_⟩ := finite_match (fun _ _ => h.copies n t) s p w
  exact ⟨T,y,k⟩

variable [Infinite Q]

theorem Cutoffs.exchange (d : Reduced a) (k : Cutoffs a b c) : Pure a := by
  apply (pure d).mpr
  refine ⟨k.symmetric,closed_no_copy d k.symmetric k.closed k.missing,?_⟩
  intro i j p q l m
  have e := (exhaustive d k.symmetric l m).count
  rw [Nat.card_eq_zero_of_infinite] at e
  contradiction

theorem infinite_classification (d : Function.Injective a) :
    ClosedPatterns a ∧ Pure a ↔ Function.Injective (row a) ∧
      ∃! t : ℕ × ℕ, Cutoffs a t.1 t.2 := by
  constructor
  · rintro ⟨k,h⟩
    have m := h.distinct d
    obtain ⟨i,j,n⟩ := exists_pair_ne Q
    have y : ¬ Function.Surjective (row a) :=
      fun t => h.no_copy ⟨d,m⟩ i j n (fun _ _ => t _)
    obtain ⟨b,c,r⟩ := h.1.cutoffs k y
    exact ⟨m,⟨b,c⟩,r,fun _ l => Prod.ext (l.unique r).1 (l.unique r).2⟩
  rintro ⟨m,_,l,_⟩
  exact ⟨l.closed,l.exchange ⟨d,m⟩⟩

theorem infinite_agreement (d : Reduced a) (k : ClosedPatterns a) (h : Pure a) :
    SameFirst a := by
  apply (two_tests d h k).mpr
  rintro ⟨_,e|⟨e,_⟩⟩ <;> rw [Nat.card_eq_zero_of_infinite] at e <;> contradiction

#print axioms closed_no_copy
#print axioms Cutoffs.exchange
#print axioms infinite_classification
#print axioms infinite_agreement

end Rows

end Statements.Experiments

end GaloisForLFunctions.HTGeometry.Distinctions
