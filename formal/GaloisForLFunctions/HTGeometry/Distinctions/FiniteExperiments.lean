import GaloisForLFunctions.HTGeometry.Distinctions.ConnectedButUnbounded
import Mathlib.Data.Set.Finite.Lattice

/-!
# Finite samples and connectedness

A fixed finite set needs only finitely many distance
bounds. Thus connectedness is sufficient to force one
reading on all finite samples, without a common bound
on distances throughout the answer space.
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


variable {P : Set Z → Prop}
variable {n m : ℕ} {D E : Set Z}

variable {R : Sample X Z → Set Z} {Q : Set Z → Prop}

def Connected (f g : X → Z) := ∀ a b, ∃ n, b ∈ ball f g n {a}

def FiniteRigid (f g : X → Z) := ∀ T, Available (duo f g) T →
  (∀ A : Sample X Z, A.Finite → T A = report f A) ∨ (∀ A : Sample X Z, A.Finite → T A = report g A)

def Determined (f g : X → Z) := ∀ T R, Available (duo f g) T → Available (duo f g) R →
  (∀ A : Sample X Z, A.Finite → T A = R A) → T = R

theorem finite_report (f : X → Z) (h : A.Finite) : (report f A).Finite := h.image _

theorem finite_test (x : X) (h : U.Finite) : (testAt x U).Finite :=
  (h.image Sum.inr).insert _

theorem agrees_on_finite {A : Sample ℕ ℕ} (p : A.Finite) :
    switching A = report id A := bounded_sample (finite_report _ p).exists_le

theorem Reach.of_subset (f g : X → Z) (s : V ⊆ U) : Reach f g U V := ⟨0,s⟩

theorem Reach.union (k : Reach f g U D) (l : Reach f g U E) : Reach f g U (D ∪ E) := by
  obtain ⟨n,p⟩ := k
  obtain ⟨m,q⟩ := l
  exact ⟨max n m,Set.union_subset (p.trans (ball_grows _ _ _ (Nat.le_max_left _ _)))
    (q.trans (ball_grows _ _ _ (Nat.le_max_right _ _)))⟩

theorem Connected.finite_reach (t : Connected f g) (h : U.Nonempty) (l : V.Finite) :
    Reach f g U V := by
  obtain ⟨a,p⟩ := h
  induction V,l using Set.Finite.induction_on with
  | empty => exact Reach.of_subset _ _ (Set.empty_subset _)
  | @insert b S _ _ ih =>
    obtain ⟨n,q⟩ := t a b
    have d : Reach f g U {b} := ⟨n,Set.singleton_subset_iff.mpr
      (ball_mono f g n (Set.singleton_subset_iff.mpr p) q)⟩
    rw [← Set.singleton_union]
    exact d.union ih

theorem Connected.finite_close (t : Connected f g)
    (au : U.Nonempty) (av : V.Nonempty) (p : U.Finite) (q : V.Finite) :
    Close f g U V :=
  ⟨t.finite_reach au q,t.finite_reach av p⟩

theorem Connected.one_choice (h : Connected f g) : FiniteRigid f g := by
  intro T k
  obtain ⟨P,t,rfl⟩ := selection.mp k
  by_cases s : ∀ A : Sample X Z, A.Finite → select f g P A = report f A
  · exact .inl s
  obtain ⟨A,m⟩ := not_forall.mp s
  have a : A.Finite := by_contra fun n => m fun l => (n l).elim
  have u : A.Nonempty := by
    by_contra n
    have e : A = ∅ := by_contra fun p => n (Set.nonempty_iff_ne_empty.mpr p)
    apply m
    intro _
    simp only [e,select,report,Set.image_empty,ite_self]
  have v : ¬ P (report f A) := fun l => m fun _ => if_pos l
  refine .inr fun B b => ?_
  by_cases r : B.Nonempty
  · have d := h.finite_close (u.image (label f)) (r.image (label f))
      (finite_report f a) (finite_report f b)
    exact if_neg (mt (common_iff.mp t _ _ d).mpr v)
  have e : B = ∅ := by_contra fun p => r (Set.nonempty_iff_ne_empty.mpr p)
  simp only [e,select,report,Set.image_empty,ite_self]

#print axioms finite_report
#print axioms finite_test
#print axioms agrees_on_finite
#print axioms Reach.of_subset
#print axioms Reach.union
#print axioms Connected.finite_reach
#print axioms Connected.finite_close
#print axioms Connected.one_choice

end Samples

end GaloisForLFunctions.HTGeometry.Distinctions
