import GaloisForLFunctions.HTGeometry.Distinctions.UniqueFourPattern

/-!
# Five readings always suffice on three repeated answers

Use one input of the first class against two of the
second, the other against two of the third. Close the
triangle using the other two classes.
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

theorem ThreeTwins.occurs (h : ThreeTwins g) : Occurs 2 g (Fin 5) := by
  obtain ⟨a,b,c,p,q,r,⟨x,t,u⟩,⟨y,l,v⟩,⟨z,e,w⟩⟩ := h
  let P := ![a,a,x,x,b]
  let Q := ![b,y,c,z,c]
  have k₀ : Joins P Q 0 a b := .inl ⟨rfl,rfl⟩
  have k₁ : Joins P Q 1 a y := .inl ⟨rfl,rfl⟩
  have k₂ : Joins P Q 2 x c := .inl ⟨rfl,rfl⟩
  have k₃ : Joins P Q 3 x z := .inl ⟨rfl,rfl⟩
  have k₄ : Joins P Q 4 b c := .inl ⟨rfl,rfl⟩
  have m : Mixed g P Q :=
    Fin.forall_fin_succ.mpr ⟨k₀.defines p,Fin.forall_fin_succ.mpr
      ⟨k₁.defines (by rw [← l]; exact p),Fin.forall_fin_succ.mpr
      ⟨k₂.defines (by rw [← t]; exact q),Fin.forall_fin_two.mpr
      ⟨k₃.defines (by rw [← t,← e]; exact q),k₄.defines r⟩⟩⟩⟩
  refine cover_criterion.mpr ⟨P,Q,triangle_cover (i := 0) (j := 2) (k := 4)
    (u := g a) (v := g b) (w := g c) m ⟨a,b,rfl,rfl,k₀⟩
    ⟨x,c,t.symm,rfl,k₂⟩ ⟨b,c,rfl,rfl,k₄⟩ ?_
    ⟨a,x,k₀.ends.1,k₂.ends.1,rfl,t,u⟩ ⟨b,y,k₀.ends.2,k₁.ends.2,rfl,l,v⟩
    ⟨c,z,k₂.ends.2,k₃.ends.2,rfl,e,w⟩ ?_⟩
  · let R := fun d => g d = g a ∨ g d = g b ∨ g d = g c
    have j : ∀ i, R (P i) ∧ R (Q i) :=
      Fin.forall_fin_succ.mpr ⟨⟨.inl rfl,.inr (.inl rfl)⟩,Fin.forall_fin_succ.mpr
        ⟨⟨.inl rfl,.inr (.inl l.symm)⟩,Fin.forall_fin_succ.mpr
        ⟨⟨.inl t.symm,.inr (.inr rfl)⟩,Fin.forall_fin_two.mpr
        ⟨⟨.inl t.symm,.inr (.inr e.symm)⟩,⟨.inr (.inl rfl),.inr (.inr rfl)⟩⟩⟩⟩⟩
    rintro _ ⟨i,rfl|rfl⟩
    · exact (j i).1
    exact (j i).2
  intro S d
  by_contra n
  have aS : a ∈ S := by_contra fun o =>
    v (d ((must_hit n k₀).resolve_left o) ((must_hit n k₁).resolve_left o) l)
  have xS : x ∈ S := by_contra fun o =>
    w (d ((must_hit n k₂).resolve_left o) ((must_hit n k₃).resolve_left o) e)
  exact u (d aS xS t)

theorem two_break :
    Occurs 2 g I ↔ (AtLeast 4 I ∧ TwoTriples g) ∨ (AtLeast 5 I ∧ ThreeTwins g) := by
  refine ⟨fun h => ?_,fun r => r.elim
    (fun ⟨k,m⟩ => m.occurs.raise (by decide) k) fun ⟨k,m⟩ => m.occurs.raise (by decide) k⟩
  obtain ⟨l,u⟩ := minimum_two h
  by_cases t : AtLeast 5 I
  · exact .inr ⟨t,u⟩
  obtain ⟨P,Q,c⟩ := cover_criterion.mp h
  rcases finite_or_infinite I with d|d
  · letI := Fintype.ofFinite I
    have k := mt AtLeast.finite.mpr t
    exact .inl ⟨l,c.two_triples (by omega)⟩
  exact (t AtLeast.infinite).elim

theorem no_higher (l : 3 ≤ n) : ¬Occurs n g I :=
  fun ⟨_,h⟩ => h.below_three.not_ge l

#print axioms ThreeTwins.occurs
#print axioms two_break
#print axioms no_higher

end Collections

end Tests

end Statements

end GaloisForLFunctions.HTGeometry.Distinctions
