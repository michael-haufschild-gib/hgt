import GaloisForLFunctions.HTGeometry.Distinctions.SelectionOfConfusions

/-!
# Two disjoint confusions or three different answers

In a family without a common endpoint, pick one mixed
pair. If no disjoint pair exists, avoiding each endpoint
in turn forces the other two sides of a triangle.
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

def Matching (g : X → Z) := ∃ a b c d, g a ≠ g b ∧ g c ≠ g d ∧
    a ≠ c ∧ a ≠ d ∧ b ≠ c ∧ b ≠ d

def Rainbow (g : X → Z) := ∃ a b c, g a ≠ g b ∧ g a ≠ g c ∧ g b ≠ g c

theorem three_indices {i : I} (h : i ≠ j) (p : i ≠ k) (t : j ≠ k) :
    AtLeast 3 I := by
  rcases finite_or_infinite I with l|l
  · letI := Fintype.ofFinite I
    have a : ({i,j,k} : Finset I).card = 3 :=
      Finset.card_eq_three.mpr ⟨i,j,k,h,p,t,rfl⟩
    exact AtLeast.finite.mpr (a ▸ Finset.card_le_univ ({i,j,k} : Finset I))
  exact AtLeast.infinite

theorem meet_second (t : ¬ Matching g) (u : g a ≠ g b) (l : g x ≠ g y)
    (p : a ≠ x) (q : a ≠ y) :
    (b = x ∨ b = y) ∧ ∃ c, a ≠ c ∧ g b ≠ g c := by
  by_cases r : b = x
  · exact ⟨.inl r,y,q,r.symm ▸ l⟩
  have z : b = y := by_contra fun m => t ⟨a,b,x,y,u,l,p,q,r,m⟩
  exact ⟨.inr z,x,p,z.symm ▸ l.symm⟩

theorem NoCentre.alternatives [Nonempty I] (h : NoCentre P Q) (m : Mixed g P Q) :
    Matching g ∨ AtLeast 3 I ∧ Rainbow g := by
  by_cases t : Matching g
  · exact .inl t
  obtain ⟨i⟩ := (inferInstance : Nonempty I)
  obtain ⟨j,aj,bj⟩ := h (P i)
  obtain ⟨k,ak,bk⟩ := h (Q i)
  obtain ⟨u,c,p,v⟩ := meet_second t (m i) (m j) aj bj
  obtain ⟨_,d,q,w⟩ := meet_second t (m i).symm (m k) ak bk
  have l : c = d := by_contra fun r =>
    t ⟨P i,d,Q i,c,w,v,ne_of_apply_ne g (m i),p,q.symm,Ne.symm r⟩
  subst d
  have ij : i ≠ j := fun e => aj (congrArg P e)
  have ik : i ≠ k := fun e => bk (congrArg Q e)
  have jk : j ≠ k := by
    rintro rfl
    exact u.elim ak bk
  exact .inr ⟨three_indices ij ik jk,P i,Q i,c,m i,w,v⟩

theorem Breaks.alternatives [Nonempty I] (h : Breaks 1 F g) :
    (AtLeast 2 I ∧ Matching g) ∨ (AtLeast 3 I ∧ Rainbow g) := by
  obtain ⟨P,Q,m,e⟩ := h.select
  exact ((no_centre h.1 m e).alternatives m).imp_left fun k => ⟨AtLeast.two.mpr h.two,k⟩

#print axioms three_indices
#print axioms meet_second
#print axioms NoCentre.alternatives
#print axioms Breaks.alternatives

end Collections

end Tests

end Statements

end GaloisForLFunctions.HTGeometry.Distinctions
