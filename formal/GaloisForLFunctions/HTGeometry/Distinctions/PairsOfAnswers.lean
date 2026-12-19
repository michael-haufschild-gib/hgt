import GaloisForLFunctions.HTGeometry.Distinctions.AtLeastFour

/-!
# The three possible pairs of answers

A mixed pair may be read either way. Each of the three
unordered pairs of answers must occur when there are
four readings.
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

def Joins (P Q : I → X) (i : I) (x y : X) :=
  (P i = x ∧ Q i = y) ∨ (P i = y ∧ Q i = x)

def HasEdge (g : X → Z) (P Q : I → X) (i : I) (r s : Z) :=
  ∃ x y, g x = r ∧ g y = s ∧ Joins P Q i x y

theorem Joins.reverse (h : Joins P Q j a b) : Joins P Q j b a := h.symm

theorem Joins.safe (h : Joins P Q j a b) (p : Safe g A (P j) (Q j)) :
    Safe g A a b := by
  rcases h with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · exact p
  exact p.flip

theorem HasEdge.reverse {u v : Z} (h : HasEdge g P Q j u v) :
    HasEdge g P Q j v u := by
  obtain ⟨x,y,p,q,r⟩ := h
  exact ⟨y,x,q,p,r.reverse⟩

theorem HasEdge.uses {u v : Z} (h : HasEdge g P Q j u v) :
    g (P j) = u ∨ g (Q j) = u := by
  obtain ⟨x,y,p,_,⟨rfl,rfl⟩|⟨rfl,rfl⟩⟩ := h
  · exact .inl p
  exact .inr p

theorem edge_options [Fintype I] {u v w : Z}
    (m : Mixed g P Q) (h : Finset.univ.biUnion (colours g P Q) = {u,v,w}) (i : I) :
    HasEdge g P Q i u v ∨ HasEdge g P Q i u w ∨ HasEdge g P Q i v w := by
  have t := Finset.subset_biUnion_of_mem (colours g P Q) (Finset.mem_univ i)
  rw [h] at t
  have p := t (colour.mpr (.inl rfl))
  have q := t (colour.mpr (.inr rfl))
  simp only [Finset.mem_insert,Finset.mem_singleton] at p q
  have f : Joins P Q i (P i) (Q i) := .inl ⟨rfl,rfl⟩
  rcases p with rfl|rfl|rfl <;> rcases q with q|q|q
  · exact (m i q.symm).elim
  · exact .inl ⟨_,_,rfl,q,f⟩
  · exact .inr (.inl ⟨_,_,rfl,q,f⟩)
  · exact .inl ⟨_,_,q,rfl,f.reverse⟩
  · exact (m i q.symm).elim
  · exact .inr (.inr ⟨_,_,rfl,q,f⟩)
  · exact .inr (.inl ⟨_,_,q,rfl,f.reverse⟩)
  · exact .inr (.inr ⟨_,_,q,rfl,f.reverse⟩)
  exact (m i q.symm).elim

#print axioms Joins.reverse
#print axioms Joins.safe
#print axioms HasEdge.reverse
#print axioms HasEdge.uses
#print axioms edge_options

end Collections

end Tests

end Statements

end GaloisForLFunctions.HTGeometry.Distinctions
