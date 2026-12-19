import GaloisForLFunctions.HTGeometry.Distinctions.ThreeAnswerCriterion

/-!
# A triangle test on the selected pairs

When each of three answer pairs occurs and no other
answers occur, only repetition and the absence of a
transversal have to be checked.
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

def TwiceAt (g : X → Z) (P Q : I → X) (u : Z) :=
  ∃ x y, Endpoint P Q x ∧ Endpoint P Q y ∧ g x = u ∧ Twin g x y

theorem TwiceAt.another (p : TwiceAt g P Q (g x)) : ∃ y, Endpoint P Q y ∧ Twin g x y := by
  obtain ⟨y,z,l,m,e,u,n⟩ := p
  by_cases r : y = x
  · subst y
    exact ⟨z,m,u,n⟩
  exact ⟨y,l,e.symm,Ne.symm r⟩

theorem Joins.ends (p : Joins P Q j x y) : Endpoint P Q x ∧ Endpoint P Q y := by
  rcases p with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · exact ⟨⟨j,.inl rfl⟩,⟨j,.inr rfl⟩⟩
  exact ⟨⟨j,.inr rfl⟩,⟨j,.inl rfl⟩⟩

theorem three_only {u v w : Z} (m : Mixed g P Q)
    (a : u ≠ v) (b : u ≠ w) (c : v ≠ w)
    (h : ∀ x, Endpoint P Q x → g x = u ∨ g x = v ∨ g x = w) :
    ThreeOnly g P Q := by
  intro i x y h₁ h₂ l
  by_contra n
  let T : Finset Z := {u,v,w}
  let S : Finset Z := {g x,g y,g (P i),g (Q i)}
  have k {z} (q : Endpoint P Q z) : g z ∈ T := by
    simp only [T,Finset.mem_insert,Finset.mem_singleton]
    exact h _ q
  have r : S ⊆ T := by
    intro z q
    simp only [S,Finset.mem_insert,Finset.mem_singleton] at q
    rcases q with rfl|rfl|rfl|rfl
    · exact k h₁
    · exact k h₂
    · exact k ⟨i,.inl rfl⟩
    exact k ⟨i,.inr rfl⟩
  have d : S.card = 4 := Finset.card_eq_four.mpr
    ⟨_,_,_,_,l,fun e => n (.inl e),fun e => n (.inr (.inl e)),
      fun e => n (.inr (.inr (.inl e))),fun e => n (.inr (.inr (.inr e))),m i,rfl⟩
  have e : T.card = 3 := Finset.card_eq_three.mpr ⟨u,v,w,a,b,c,rfl⟩
  have t := Finset.card_le_card r
  rw [d,e] at t
  exact (by decide : ¬4 ≤ 3) t

theorem triangle_uncut {u v w : Z} {i : I}
    (a : HasEdge g P Q i u v) (b : HasEdge g P Q j u w) (c : HasEdge g P Q k v w) :
    ∀ U : Set Z, ∃ t, g (P t) ∈ U ↔ g (Q t) ∈ U := by
  intro U
  by_contra n
  have q {x y t} (p : HasEdge g P Q t x y) : x ∈ U ↔ y ∉ U := by
    obtain ⟨l,r,rfl,rfl,s⟩ := p
    have d : ¬(g l ∈ U ↔ g r ∈ U) := by
      rcases s with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
      · exact not_exists.mp n t
      exact fun h => n ⟨t,h.symm⟩
    exact ⟨fun m p => d (iff_of_true m p),fun m => by_contra fun e => d (iff_of_false e m)⟩
  have f := (q b).trans (q c).symm
  have r := f.symm.trans (q a)
  exact (fun z => z (r.mpr z)) (fun t => r.mp t t)

theorem triangle_cover {u v w : Z} {i : I} (m : Mixed g P Q)
    (a : HasEdge g P Q i u v) (b : HasEdge g P Q j u w) (c : HasEdge g P Q k v w)
    (h : ∀ x, Endpoint P Q x → g x = u ∨ g x = v ∨ g x = w)
    (p : TwiceAt g P Q u) (q : TwiceAt g P Q v) (r : TwiceAt g P Q w)
    (t : NoTransversal g P Q) : Covers g P Q := by
  have diff {x y l} (k : HasEdge g P Q l x y) : x ≠ y := by
    obtain ⟨_,_,rfl,rfl,d⟩ := k
    exact d.mixed m
  refine (three_cover m (three_only m (diff a) (diff b) (diff c) h)).mpr
    ⟨triangle_uncut a b c,fun x e => ?_,t⟩
  rcases h _ e with rfl|rfl|rfl
  · exact p.another
  · exact q.another
  exact r.another

#print axioms TwiceAt.another
#print axioms Joins.ends
#print axioms three_only
#print axioms triangle_uncut
#print axioms triangle_cover

end Collections

end Tests

end Statements

end GaloisForLFunctions.HTGeometry.Distinctions
