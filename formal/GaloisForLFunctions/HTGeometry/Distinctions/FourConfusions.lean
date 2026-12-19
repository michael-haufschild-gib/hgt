import GaloisForLFunctions.HTGeometry.Distinctions.DoubledSide

/-!
# Input data of a triangle with one repeated side

The three answer classes have three, three and two
occurrences respectively. Keep track of which inputs
occur before deciding whether any may coincide.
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

def SameThree (g : X → Z) (x y z : X) := g x = g y ∧ g x = g z

def TrianglePattern (g : X → Z) (a₀ a₁ a₂ b₀ b₁ b₂ c₀ c₁ : X) :=
  g a₀ ≠ g b₀ ∧ g a₀ ≠ g c₀ ∧ g b₀ ≠ g c₀ ∧
  SameThree g a₀ a₁ a₂ ∧ SameThree g b₀ b₁ b₂ ∧ g c₀ = g c₁

def FourPairs (P Q : I → X) (a₀ a₁ a₂ b₀ b₁ b₂ c₀ c₁ : X) :=
  ∃ i j k l, Joins P Q i a₀ b₀ ∧ Joins P Q j a₁ b₁ ∧
    Joins P Q k a₂ c₀ ∧ Joins P Q l b₂ c₁ ∧
    ∀ t, t = i ∨ t = j ∨ t = k ∨ t = l

def AllSets (g : X → Z) (a₀ a₁ a₂ b₀ b₁ b₂ c₀ c₁ : X) :=
  ∀ A : Set X, Safe g A a₀ b₀ ∨ Safe g A a₁ b₁ ∨ Safe g A a₂ c₀ ∨ Safe g A b₂ c₁

theorem FourSides.pattern (h : FourSides g P Q) :
    ∃ a₀ a₁ a₂ b₀ b₁ b₂ c₀ c₁,
      TrianglePattern g a₀ a₁ a₂ b₀ b₁ b₂ c₀ c₁ ∧ FourPairs P Q a₀ a₁ a₂ b₀ b₁ b₂ c₀ c₁ := by
  obtain ⟨u,v,w,p,q,r,i,j,k,l,⟨a₀,b₀,ha,hb,s⟩,⟨a₁,b₁,da,db,t⟩,
    ⟨a₂,c₀,ea,hc,m⟩,⟨b₂,c₁,eb,dc,n⟩,z⟩ := h
  subst u v w
  exact ⟨a₀,a₁,a₂,b₀,b₁,b₂,c₀,c₁,⟨p,q,r,⟨da.symm,ea.symm⟩,⟨db.symm,eb.symm⟩,dc.symm⟩,
    i,j,k,l,s,t,m,n,z⟩

theorem FourPairs.all (h : FourPairs P Q a₀ a₁ a₂ b₀ b₁ b₂ c₀ c₁) (d : Covers g P Q) :
    AllSets g a₀ a₁ a₂ b₀ b₁ b₂ c₀ c₁ := by
  obtain ⟨i,j,k,l,p,q,r,s,t⟩ := h
  intro A
  obtain ⟨m,e⟩ := d.2 A
  rcases t m with rfl|rfl|rfl|rfl
  · exact .inl (p.safe e)
  · exact .inr (.inl (q.safe e))
  · exact .inr (.inr (.inl (r.safe e)))
  exact .inr (.inr (.inr (s.safe e)))

theorem FourPairs.covers (h : FourPairs P Q a₀ a₁ a₂ b₀ b₁ b₂ c₀ c₁)
    (m : Mixed g P Q) (d : AllSets g a₀ a₁ a₂ b₀ b₁ b₂ c₀ c₁) :
    Covers g P Q := by
  obtain ⟨i,j,k,l,p,q,r,s,_⟩ := h
  have f {x y t} (b : Joins P Q t x y) (A) (v : Safe g A x y) :
      ∃ i, Safe g A (P i) (Q i) := by
    rcases b with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
    · exact ⟨t,v⟩
    exact ⟨t,v.flip⟩
  refine ⟨m,fun A => ?_⟩
  rcases d A with v|v|v|v
  · exact f p _ v
  · exact f q _ v
  · exact f r _ v
  exact f s _ v

#print axioms FourSides.pattern
#print axioms FourPairs.all
#print axioms FourPairs.covers

end Collections

end Tests

end Statements

end GaloisForLFunctions.HTGeometry.Distinctions
