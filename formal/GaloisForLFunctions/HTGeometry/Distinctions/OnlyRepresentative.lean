import GaloisForLFunctions.HTGeometry.Distinctions.EightInputs

/-!
# One witness and the two possible sides of a cut

An input blocks every pair containing it if it is the
sole representative of its answer. Away from such
inputs, a failed pair forces one answer to be absent
and the other to have multiple representatives.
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

variable {a₀ a₁ a₂ b₀ b₁ b₂ c₀ c₁ : X}

def Blocked (g : X → Z) (A : Set X) (x : X) := x ∈ A ∧ ¬Spare g A x

def Ordinary (g : X → Z) (A : Set X) (x : X) :=
  ∀ y, g x = g y → ¬Blocked g A y

theorem Blocked.unique (h : Blocked g A x) (t : Blocked g A y) (e : g x = g y) :
    x = y := by_contra fun n => t.2 ⟨x,h.1,n,e⟩

theorem Blocked.inj (g : X → Z) (A : Set X) : Set.InjOn g {x | Blocked g A x} :=
  fun _ a _ b e => Blocked.unique a b e

theorem Ordinary.self (h : Ordinary g A x) : ¬Blocked g A x := h _ rfl

theorem Ordinary.same (h : Ordinary g A x) (e : g x = g y) : Ordinary g A y :=
  fun z p => h z (e.trans p)

theorem ends_ordinary (l : ¬Safe g A x y) (t : ¬Blocked g A x) (p : ¬Blocked g A y) :
    Ordinary g A x := by
  intro z e m
  have n : x ≠ z := fun q => t (q.symm ▸ m)
  have k : x ∉ A := fun b => m.2 ⟨_,b,n,e⟩
  have d : y ∈ A := by_contra fun b => l (.inl ⟨k,b⟩)
  exact p ⟨d,fun v => l (.inr ⟨⟨z,m.1,n.symm,e.symm⟩,v⟩)⟩

theorem from_ordinary (l : ¬Safe g A x y) (t : Ordinary g A x) (p : ¬Ordinary g A y) :
    Blocked g A y :=
  by_contra fun d => p (ends_ordinary (fun a => l a.flip) d t.self)

theorem Ordinary.spare (h : Ordinary g A x) (e : g x ∈ reportSet g A) : Spare g A x := by
  by_cases m : x ∈ A
  · exact by_contra fun b => h.self ⟨m,b⟩
  obtain ⟨y,l,r⟩ := e
  exact ⟨y,l,fun a => m (a ▸ l),r⟩

theorem opposite (l : ¬Safe g A x y) (t : Ordinary g A x) (p : Ordinary g A y) :
    g x ∈ reportSet g A ↔ g y ∉ reportSet g A := by
  refine ⟨fun a b => l (.inr ⟨t.spare a,p.spare b⟩),fun b => by_contra fun a =>
    l (.inl ⟨fun i => a ⟨_,i,rfl⟩,fun i => b ⟨_,i,rfl⟩⟩)⟩

#print axioms Blocked.unique
#print axioms Blocked.inj
#print axioms Ordinary.self
#print axioms Ordinary.same
#print axioms ends_ordinary
#print axioms from_ordinary
#print axioms Ordinary.spare
#print axioms opposite

end Collections

end Tests

end Statements

end GaloisForLFunctions.HTGeometry.Distinctions
