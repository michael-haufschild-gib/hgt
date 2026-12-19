import GaloisForLFunctions.HTGeometry.Distinctions.TriangleTest

/-!
# Four disjoint pairs suffice in the specified arrangement

With three occurrences of each end of the doubled side,
and two of the opposite answer, a transversal cannot
meet the four pairs.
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

theorem Joins.defines (p : Joins P Q j x y) (t : g x ≠ g y) :
    g (P j) ≠ g (Q j) := by
  rcases p with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · exact t
  exact t.symm

theorem Joins.only (p : Joins P Q j x y) (t : z = P j ∨ z = Q j) : z = x ∨ z = y := by
  rcases p with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · exact t
  exact t.symm

theorem must_hit (k : ¬∃ i, P i ∉ A ∧ Q i ∉ A) (p : Joins P Q j x y) :
    x ∈ A ∨ y ∈ A := by
  by_contra n
  exact k ⟨j,fun a => n ((p.only (.inl rfl)).elim
    (fun b => .inl (b ▸ a)) fun b => .inr (b ▸ a)),
    fun a => n ((p.only (.inr rfl)).elim (fun b => .inl (b ▸ a)) fun b => .inr (b ▸ a))⟩

theorem FourPairs.suffice (h : FourPairs P Q a₀ a₁ a₂ b₀ b₁ b₂ c₀ c₁)
    (d : TrianglePattern g a₀ a₁ a₂ b₀ b₁ b₂ c₀ c₁) (t : Fresh a₀ a₁ a₂ b₀ b₁ b₂ c₀ c₁) :
    Covers g P Q := by
  obtain ⟨i,j,k,l,p,q,r,s,f⟩ := h
  obtain ⟨x,y,z,⟨a,b⟩,⟨c,e⟩,u⟩ := d
  obtain ⟨⟨p₁,p₂,p₃⟩,⟨q₁,q₂,q₃⟩,n⟩ := t
  have m : Mixed g P Q := by
    intro t
    rcases f t with rfl|rfl|rfl|rfl
    · exact p.defines x
    · exact q.defines (by rw [← a,← c]; exact x)
    · exact r.defines (by rw [← b]; exact y)
    exact s.defines (by rw [← e,← u]; exact z)
  refine triangle_cover (i := i) (j := k) (k := l) (u := g a₀) (v := g b₀) (w := g c₀)
    m ⟨_,_,rfl,rfl,p⟩ ⟨_,_,b.symm,rfl,r⟩ ⟨_,_,e.symm,u.symm,s⟩ ?_
    ⟨a₀,a₁,p.ends.1,q.ends.1,rfl,a,p₁⟩ ⟨b₀,b₁,p.ends.2,q.ends.2,rfl,c,q₁⟩
    ⟨c₀,c₁,r.ends.2,s.ends.2,rfl,u,n⟩ ?_
  · rintro w ⟨t,d⟩
    rcases f t with rfl|rfl|rfl|rfl
    · rcases p.only d with rfl|rfl
      · exact .inl rfl
      exact .inr (.inl rfl)
    · rcases q.only d with rfl|rfl
      · exact .inl a.symm
      exact .inr (.inl c.symm)
    · rcases r.only d with rfl|rfl
      · exact .inl b.symm
      exact .inr (.inr rfl)
    rcases s.only d with rfl|rfl
    · exact .inr (.inl e.symm)
    exact .inr (.inr u.symm)
  intro S v
  by_contra h
  have w := must_hit h p
  have d := must_hit h q
  have a₂n : a₂ ∉ S := by
    intro g
    have a₀n := fun i => p₂ (v i g b)
    have a₁n := fun i => p₃ (v i g (a.symm.trans b))
    exact q₁ (v (w.resolve_left a₀n) (d.resolve_left a₁n) c)
  have b₂n : b₂ ∉ S := by
    intro g
    have b₀n := fun i => q₂ (v i g e)
    have b₁n := fun i => q₃ (v i g (c.symm.trans e))
    exact p₁ (v (w.resolve_right b₀n) (d.resolve_right b₁n) a)
  exact n (v ((must_hit h r).resolve_left a₂n) ((must_hit h s).resolve_left b₂n) u)

#print axioms Joins.defines
#print axioms Joins.only
#print axioms must_hit
#print axioms FourPairs.suffice

end Collections

end Tests

end Statements

end GaloisForLFunctions.HTGeometry.Distinctions
