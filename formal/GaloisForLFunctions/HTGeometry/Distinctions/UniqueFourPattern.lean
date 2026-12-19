import GaloisForLFunctions.HTGeometry.Distinctions.FourSuffice

/-!
# The complete four-reading classification for selected pairs

Every possible selection of one mixed confusion from
each reading has the same form. The form alone suffices
when each reading hides just its designated confusion.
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

def FourPattern (g : X → Z) (P Q : I → X) :=
  ∃ a₀ a₁ a₂ b₀ b₁ b₂ c₀ c₁, TrianglePattern g a₀ a₁ a₂ b₀ b₁ b₂ c₀ c₁ ∧
    Fresh a₀ a₁ a₂ b₀ b₁ b₂ c₀ c₁ ∧ FourPairs P Q a₀ a₁ a₂ b₀ b₁ b₂ c₀ c₁

theorem four_pattern [Fintype I] (l : Fintype.card I = 4) :
    Covers g P Q ↔ FourPattern g P Q := by
  constructor
  · intro h
    obtain ⟨a,b,c,d,e,f,u,v,p,t⟩ := (h.sides l.le).pattern
    exact ⟨a,b,c,d,e,f,u,v,p,(t.all h).distinct p,t⟩
  rintro ⟨_,_,_,_,_,_,_,_,p,q,r⟩
  exact r.suffice p q

theorem Breaks.all_choices [Fintype I] (l : Fintype.card I = 4)
    (h : Breaks 2 F g) (m : Mixed g P Q) (t : ∀ i, F i (P i) = F i (Q i)) :
    FourPattern g P Q :=
  (four_pattern l).mp (need_cover h.1 m t)

theorem TwoTriples.occurs (h : TwoTriples g) : Occurs 2 g (Fin 4) := by
  obtain ⟨a,b,c,d,e,f,u,v,p,q⟩ := h
  refine cover_criterion.mpr ⟨![a,b,c,f],![d,e,u,v],(four_pattern (Fintype.card_fin _)).mpr
    ⟨a,b,c,d,e,f,u,v,p,q,0,1,2,3,.inl ⟨rfl,rfl⟩,.inl ⟨rfl,rfl⟩,.inl ⟨rfl,rfl⟩,
      .inl ⟨rfl,rfl⟩,?_⟩⟩
  exact Fin.forall_fin_succ.mpr ⟨.inl rfl,Fin.forall_fin_succ.mpr
    ⟨.inr (.inl rfl),Fin.forall_fin_two.mpr ⟨.inr (.inr (.inl rfl)),.inr (.inr (.inr rfl))⟩⟩⟩

#print axioms four_pattern
#print axioms Breaks.all_choices
#print axioms TwoTriples.occurs

end Collections

end Tests

end Statements

end GaloisForLFunctions.HTGeometry.Distinctions
