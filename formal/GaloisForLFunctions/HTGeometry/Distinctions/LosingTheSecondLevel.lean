import GaloisForLFunctions.HTGeometry.Distinctions.AtLeastFour

/-!
# Exact size test for losing recovery on sets of sets

With two readings only two disjoint confusions work. A
triangle allows a third reading to take the place of the
fourth input.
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

theorem one_small {P Q : Fin n → X} (l : n < 4) (m : Mixed g P Q) (t : NoCentre P Q) :
    Occurs 1 g (Fin n) := by
  apply one_construction m t
  intro k
  have q := AtLeast.finite.mp k.four
  rw [Fintype.card_fin] at q
  exact l.not_ge q

theorem Matching.occurs (h : Matching g) : Occurs 1 g (Fin 2) := by
  obtain ⟨a,b,c,d,m,l,p,q,r,s⟩ := h
  refine one_small (P := ![a,c]) (Q := ![b,d]) (by decide)
    (Fin.forall_fin_two.mpr ⟨m,l⟩) fun x => Fin.exists_fin_two.mpr ?_
  by_cases t : x = a
  · subst x
    exact .inr ⟨p,q⟩
  by_cases u : x = b
  · subst x
    exact .inr ⟨r,s⟩
  exact .inl ⟨t,u⟩

theorem Rainbow.occurs (h : Rainbow g) : Occurs 1 g (Fin 3) := by
  obtain ⟨a,b,c,m,l,n⟩ := h
  have p := ne_of_apply_ne g m
  have q := ne_of_apply_ne g l
  have r := ne_of_apply_ne g n
  refine one_small (P := ![a,b,a]) (Q := ![b,c,c]) (by decide)
    (Fin.forall_fin_succ.mpr ⟨m,Fin.forall_fin_two.mpr ⟨n,l⟩⟩) fun x => ?_
  by_cases t : x = a
  · subst x
    exact ⟨1,p,q⟩
  by_cases u : x = b
  · subst x
    exact ⟨2,p.symm,r⟩
  exact ⟨0,t,u⟩

theorem one_break [Nonempty I] :
    Occurs 1 g I ↔ (AtLeast 2 I ∧ Matching g) ∨ (AtLeast 3 I ∧ Rainbow g) :=
  ⟨fun ⟨_,h⟩ => h.alternatives,fun t =>
    t.elim (fun ⟨k,m⟩ => m.occurs.raise (by decide) k)
      fun ⟨k,m⟩ => m.occurs.raise (by decide) k⟩

#print axioms one_small
#print axioms Matching.occurs
#print axioms Rainbow.occurs
#print axioms one_break

end Collections

end Tests

end Statements

end GaloisForLFunctions.HTGeometry.Distinctions
