import GaloisForLFunctions.HTGeometry.Distinctions.EveryChoice

/-!
# The distance determined by disagreement

Join the two answers of each item. Growing a region n
times reaches precisely the answers accessible by walks
of at most n steps. Two sets are close when each lies
in some finite enlargement of the other.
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

def Linked (f g : X → Z) (a b : Z) :=
  a = b ∨ (∃ x, f x = a ∧ g x = b) ∨ ∃ x, g x = a ∧ f x = b

def near (f g : X → Z) (U : Set Z) := {b | ∃ a ∈ U, Linked f g a b}

def ball (f g : X → Z) : ℕ → Set Z → Set Z
  | 0, U => U
  | n+1, U => near f g (ball f g n U)

def Reach (f g : X → Z) (U V : Set Z) := ∃ n, V ⊆ ball f g n U

def Close (f g : X → Z) (U V : Set Z) := Reach f g U V ∧ Reach f g V U

def Bounded (f g : X → Z) := ∃ n, ∀ a b, b ∈ ball f g n {a}

theorem Linked.symm (t : Linked f g a b) : Linked f g b a := by
  rcases t with rfl|⟨x,rfl,rfl⟩|⟨x,rfl,rfl⟩
  · exact .inl rfl
  · exact .inr (.inr ⟨x,rfl,rfl⟩)
  exact .inr (.inl ⟨x,rfl,rfl⟩)

theorem near_self (f g : X → Z) (U) : U ⊆ near f g U := fun x p => ⟨x,p,.inl rfl⟩

theorem near_mono (f g : X → Z) : Monotone (near f g) :=
  fun _ _ t _ ⟨a,p,q⟩ => ⟨a,t p,q⟩

theorem ball_mono (f g : X → Z) (n : ℕ) : Monotone (ball f g n) := by
  induction n with
  | zero => exact fun _ _ h => h
  | succ n ih => exact fun _ _ h => near_mono f g (ih h)

theorem ball_grows (f g : X → Z) (U) (p : n ≤ m) : ball f g n U ⊆ ball f g m U := by
  induction p with
  | refl => exact fun _ h => h
  | step _ ih => exact ih.trans (near_self _ _ _)

theorem ball_self (f g : X → Z) (n U) : U ⊆ ball f g n U :=
  ball_grows f g U (Nat.zero_le n)

theorem ball_add (f g : X → Z) (m n U) :
    ball f g (m+n) U = ball f g n (ball f g m U) := by
  induction n with
  | zero => rfl
  | succ n ih => exact congrArg (near f g) ih

theorem Reach.refl (f g : X → Z) (U) : Reach f g U U := ⟨0,fun _ h => h⟩

theorem Reach.trans (p : Reach f g U V) (q : Reach f g V D) : Reach f g U D := by
  obtain ⟨m,t⟩ := p
  obtain ⟨n,s⟩ := q
  exact ⟨m+n,by rw [ball_add]; exact s.trans (ball_mono _ _ _ t)⟩

theorem Close.symm (h : Close f g U V) : Close f g V U := ⟨h.2,h.1⟩

theorem Close.trans (h : Close f g U V) (k : Close f g V D) : Close f g U D :=
  ⟨h.1.trans k.1,k.2.trans h.2⟩

theorem reports_near (f g : X → Z) (A) : Close f g (report f A) (report g A) := by
  have t (z) : Linked f g (label f z) (label g z) := by
    cases z with
    | inl x => exact .inr (.inl ⟨x,rfl,rfl⟩)
    | inr => exact .inl rfl
  refine ⟨⟨1,?_⟩,⟨1,?_⟩⟩
  · rintro _ ⟨z,p,rfl⟩
    exact ⟨_,⟨z,p,rfl⟩,t z⟩
  rintro _ ⟨z,p,rfl⟩
  exact ⟨_,⟨z,p,rfl⟩,(t z).symm⟩

#print axioms Linked.symm
#print axioms near_self
#print axioms near_mono
#print axioms ball_mono
#print axioms ball_grows
#print axioms ball_self
#print axioms ball_add
#print axioms Reach.refl
#print axioms Reach.trans
#print axioms Close.symm
#print axioms Close.trans
#print axioms reports_near

end Samples

end GaloisForLFunctions.HTGeometry.Distinctions
