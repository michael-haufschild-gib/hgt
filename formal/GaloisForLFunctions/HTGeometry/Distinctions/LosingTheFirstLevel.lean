import GaloisForLFunctions.HTGeometry.Distinctions.NumberOfReadings

/-!
# When sets lose a distinction between individual inputs

At one input every reading must confuse the target. Two
different confusions there suffice to exhibit this failure.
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

def Fork (g : X → Z) := ∃ x y z, g x ≠ g y ∧ g x ≠ g z ∧ y ≠ z

theorem hidden_at (h : ¬Fixes f g x) : ∃ y, g x ≠ g y ∧ f x = f y :=
  by_contra fun k => h fun y e => by_contra fun t => k ⟨y,t,e⟩

theorem Breaks.fork [Nonempty I] (h : Breaks 0 F g) : Fork g := by
  obtain ⟨x,m⟩ := not_forall.mp (mt first.mpr h.2)
  obtain ⟨i⟩ := (inferInstance : Nonempty I)
  obtain ⟨y,t,p⟩ := hidden_at (not_exists.mp m i)
  obtain ⟨j,b⟩ := not_forall.mp (show ¬∀ j, F j x = F j y from
    fun e => t (base.mp h.1 _ _ e))
  obtain ⟨z,u,q⟩ := hidden_at (not_exists.mp m j)
  exact ⟨x,y,z,t,u,fun a => b (a.symm ▸ q)⟩

theorem blur_merges (x y : X) : blur {x,y} x = blur {x,y} y :=
  blur_eq.mpr (.inr ⟨.inl rfl,.inr rfl⟩)

theorem outside_pair (a : z ≠ x) (b : z ≠ y) : Fixes (blur {x,y}) g z := by
  intro w e
  rcases blur_eq.mp e with rfl|⟨m,_⟩
  · rfl
  exact (m.elim a b).elim

theorem Fork.occurs (h : Fork g) : Occurs 0 g (Fin 2) := by
  obtain ⟨x,y,z,t,p,n⟩ := h
  let W := ![blur {x,y},blur {x,z}]
  refine ⟨W,base.mpr ?_,mt first.mp ?_⟩
  · intro a b e
    have q {a} (u : a ∈ ({x,y} : Set X)) (v : a ∈ ({x,z} : Set X)) : a = x := by
      rcases u with l|l
      · exact l
      rcases v with s|s
      · exact s
      exact (n ((Set.mem_singleton_iff.mp l).symm.trans (Set.mem_singleton_iff.mp s))).elim
    rcases blur_eq.mp (show blur {x,y} a = blur {x,y} b from e 0) with rfl|⟨m,r⟩
    · rfl
    rcases blur_eq.mp (show blur {x,z} a = blur {x,z} b from e 1) with rfl|⟨k,o⟩
    · rfl
    exact congrArg g ((q m k).trans (q r o).symm)
  intro l
  rcases Fin.exists_fin_two.mp (l x) with a|a
  · exact t (a y (blur_merges _ _))
  exact p (a z (blur_merges _ _))

theorem zero_break [Nonempty I] : Occurs 0 g I ↔ AtLeast 2 I ∧ Fork g :=
  ⟨fun ⟨_,h⟩ => ⟨AtLeast.two.mpr h.two,h.fork⟩,fun ⟨n,t⟩ => t.occurs.raise (by decide) n⟩

#print axioms hidden_at
#print axioms Breaks.fork
#print axioms blur_merges
#print axioms outside_pair
#print axioms Fork.occurs
#print axioms zero_break

end Collections

end Tests

end Statements

end GaloisForLFunctions.HTGeometry.Distinctions
