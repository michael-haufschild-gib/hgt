import GaloisForLFunctions.HTGeometry.Distinctions.FourConfusions

/-!
# The eight occurrences are eight distinct inputs

Choosing at most one input of each answer cannot meet
all four confusions. Any repeated endpoint would give
such a choice.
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

def DistinctThree (x y z : X) := x ≠ y ∧ x ≠ z ∧ y ≠ z

def Fresh (a₀ a₁ a₂ b₀ b₁ b₂ c₀ c₁ : X) :=
  DistinctThree a₀ a₁ a₂ ∧ DistinctThree b₀ b₁ b₂ ∧ c₀ ≠ c₁

def TwoTriples (g : X → Z) := ∃ a₀ a₁ a₂ b₀ b₁ b₂ c₀ c₁,
  TrianglePattern g a₀ a₁ a₂ b₀ b₁ b₂ c₀ c₁ ∧ Fresh a₀ a₁ a₂ b₀ b₁ b₂ c₀ c₁

theorem three_injective (p : g x ≠ g y) (q : g x ≠ g z) (r : g y ≠ g z) :
    Set.InjOn g ({x,y,z} : Set X) := by
  have s : g x ∉ g '' ({y,z} : Set X) := by
    rintro ⟨t,h,e⟩
    exact h.elim (fun m => p (e.symm.trans (congrArg g m)))
      fun m => q (e.symm.trans (congrArg g (Set.mem_singleton_iff.mp m)))
  exact (Set.injOn_insert (fun t => s ⟨_,t,rfl⟩)).mpr
    ⟨Set.injOn_pair.mpr fun n => (r n).elim,s⟩

theorem Safe.avoids (h : Safe g A a b) (m : Set.InjOn g A) : a ∉ A ∧ b ∉ A := by
  rcases h with p|⟨⟨x,u,n,p⟩,⟨y,v,t,q⟩⟩
  · exact p
  exact ⟨fun r => n (m u r p),fun r => t (m v r q)⟩

theorem AllSets.no_three (h : AllSets g a₀ a₁ a₂ b₀ b₁ b₂ c₀ c₁)
    (p : g x ≠ g y) (q : g x ≠ g z) (r : g y ≠ g z)
    (s : a₀ = x ∨ b₀ = y) (t : a₁ = x ∨ b₁ = y)
    (m : a₂ = x ∨ c₀ = z) (l : b₂ = y ∨ c₁ = z) : False := by
  have d := three_injective p q r
  rcases h {x,y,z} with k|k|k|k
  · exact s.elim (fun e => (k.avoids d).1 (.inl e))
      fun e => (k.avoids d).2 (.inr (.inl e))
  · exact t.elim (fun e => (k.avoids d).1 (.inl e))
      fun e => (k.avoids d).2 (.inr (.inl e))
  · exact m.elim (fun e => (k.avoids d).1 (.inl e))
      fun e => (k.avoids d).2 (.inr (.inr e))
  exact l.elim (fun e => (k.avoids d).1 (.inr (.inl e)))
    fun e => (k.avoids d).2 (.inr (.inr e))

theorem AllSets.distinct (h : AllSets g a₀ a₁ a₂ b₀ b₁ b₂ c₀ c₁)
    (d : TrianglePattern g a₀ a₁ a₂ b₀ b₁ b₂ c₀ c₁) : Fresh a₀ a₁ a₂ b₀ b₁ b₂ c₀ c₁ := by
  obtain ⟨p,q,r,⟨a,b⟩,⟨c,e⟩,f⟩ := d
  have t {x y z} (u : g a₀ = g x) (v : g b₀ = g y) (w : g c₀ = g z) :=
    h.no_three (x := x) (y := y) (z := z)
      (by rw [← u,← v]; exact p) (by rw [← u,← w]; exact q) (by rw [← v,← w]; exact r)
  exact ⟨⟨fun l => t a e rfl (.inl l) (.inl rfl) (.inr rfl) (.inl rfl),
    fun l => t b c f (.inl l) (.inr rfl) (.inl rfl) (.inr rfl),
    fun l => t b rfl f (.inr rfl) (.inl l) (.inl rfl) (.inr rfl)⟩,
    ⟨fun l => t b c f (.inr l) (.inr rfl) (.inl rfl) (.inr rfl),
    fun l => t a e rfl (.inr l) (.inl rfl) (.inr rfl) (.inl rfl),
    fun l => t rfl e rfl (.inl rfl) (.inr l) (.inr rfl) (.inl rfl)⟩,
    fun l => t rfl c f (.inl rfl) (.inr rfl) (.inr l) (.inr rfl)⟩

theorem Covers.two_triples [Fintype I] (h : Covers g P Q) (l : Fintype.card I ≤ 4) :
    TwoTriples g := by
  obtain ⟨a,b,c,d,e,f,y,z,p,t⟩ := (h.sides l).pattern
  exact ⟨a,b,c,d,e,f,y,z,p,(t.all h).distinct p⟩

#print axioms three_injective
#print axioms Safe.avoids
#print axioms AllSets.no_three
#print axioms AllSets.distinct
#print axioms Covers.two_triples

end Collections

end Tests

end Statements

end GaloisForLFunctions.HTGeometry.Distinctions
