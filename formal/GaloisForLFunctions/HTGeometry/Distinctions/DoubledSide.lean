import GaloisForLFunctions.HTGeometry.Distinctions.PairsOfAnswers

/-!
# The shape of every four-reading cover

The answer pairs form a triangle with one side repeated,
up to renaming answers and turning individual pairs over.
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

def FourSides (g : X → Z) (P Q : I → X) :=
  ∃ u v w, u ≠ v ∧ u ≠ w ∧ v ≠ w ∧ ∃ i j k l,
    HasEdge g P Q i u v ∧ HasEdge g P Q j u v ∧
    HasEdge g P Q k u w ∧ HasEdge g P Q l v w ∧
    ∀ t, t = i ∨ t = j ∨ t = k ∨ t = l

variable [Fintype I]

theorem remaining {i : I} (l : Fintype.card I = 4)
    (a : i ≠ j) (b : i ≠ k) (c : j ≠ k) :
    ∃ r, ∀ t, t = i ∨ t = j ∨ t = k ∨ t = r := by
  have m : ({i,j,k} : Finset I)ᶜ.card = 1 := by
    have z : ({i,j,k} : Finset I).card = 3 := Finset.card_eq_three.mpr ⟨i,j,k,a,b,c,rfl⟩
    rw [Finset.card_compl,l,z]
  obtain ⟨r,e⟩ := Finset.card_eq_one.mp m
  refine ⟨r,fun t => ?_⟩
  by_cases h : t ∈ ({i,j,k} : Finset I)
  · simp only [Finset.mem_insert,Finset.mem_singleton] at h
    exact h.imp_right fun d => d.imp_right Or.inl
  exact .inr (.inr (.inr (Finset.mem_singleton.mp (e ▸ Finset.mem_compl.mpr h))))

theorem Covers.sides (h : Covers g P Q) (t : Fintype.card I ≤ 4) : FourSides g P Q := by
  obtain ⟨n,p⟩ := h.small t
  obtain ⟨u,v,w,a,b,c,e⟩ := Finset.card_eq_three.mp p
  have f := edge_options h.1 e
  obtain ⟨i,pi,qi⟩ := h.omits w
  obtain ⟨j,pj,qj⟩ := h.omits v
  obtain ⟨k,pk,qk⟩ := h.omits u
  have r := (f i).resolve_right (fun d =>
    d.elim (fun m => m.reverse.uses.elim pi qi) fun m => m.reverse.uses.elim pi qi)
  have s := ((f j).resolve_left (fun m => m.reverse.uses.elim pj qj)).resolve_right
    (fun m => m.uses.elim pj qj)
  have z := ((f k).resolve_left (fun m => m.uses.elim pk qk)).resolve_left
    (fun m => m.uses.elim pk qk)
  have ij : i ≠ j := by rintro rfl; exact r.reverse.uses.elim pj qj
  have ik : i ≠ k := by rintro rfl; exact r.uses.elim pk qk
  have jk : j ≠ k := by rintro rfl; exact s.uses.elim pk qk
  obtain ⟨l,q⟩ := remaining n ij ik jk
  rcases f l with d|d|d
  · exact ⟨u,v,w,a,b,c,i,l,j,k,r,d,s,z,fun m => (q m).elim Or.inl fun v =>
      v.elim (fun t => .inr (.inr (.inl t))) fun x =>
        x.elim (fun t => .inr (.inr (.inr t))) fun t => .inr (.inl t)⟩
  · refine ⟨u,w,v,b,a,c.symm,j,l,i,k,s,d,r,z.reverse,fun m => ?_⟩
    rcases q m with y|y|y|y
    · exact .inr (.inr (.inl y))
    · exact .inl y
    · exact .inr (.inr (.inr y))
    exact .inr (.inl y)
  refine ⟨v,w,u,c,a.symm,b.symm,k,l,i,j,z,d,r.reverse,s.reverse,fun m => ?_⟩
  rcases q m with y|y|y|y
  · exact .inr (.inr (.inl y))
  · exact .inr (.inr (.inr y))
  · exact .inl y
  exact .inr (.inl y)

#print axioms remaining
#print axioms Covers.sides

end Collections

end Tests

end Statements

end GaloisForLFunctions.HTGeometry.Distinctions
