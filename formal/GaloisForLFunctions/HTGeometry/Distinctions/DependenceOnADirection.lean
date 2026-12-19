import GaloisForLFunctions.HTGeometry.Distinctions.OneErasureOfAnExtremizer

/-!
# Changing a coordinate anywhere forces it everywhere

The first detector is a full cube. Each further reading
either ignores a direction or distinguishes every edge
in it. A reading varying in two directions would force
a nonzero weight to be its own negative.
-/

open scoped Classical
noncomputable section

namespace GaloisForLFunctions.HTGeometry.Distinctions

namespace Contrast

open Records Laws Observations

variable {I X R : Type*} [Fintype X] [AddCommGroup R]
  {F : I → Setoid X} {w : X → R} {A B : Set I} {o x y z v : X}
  {i j k : I} {D E : Set A} {C U : Set X}


def Varies (F : I → Setoid X) (w : X → R) (A : Set I) (i k : I) :=
  ∃ x y, across F w A i x y ∧ ¬ F k x y

namespace Tight

variable (t : Tight F w A)
include t

theorem moves (u : A) (e : across F w A u.val x y) : ¬ F u.val x y :=
  fun k => e.2.2.2 (t.separated e.1 e.2.1 (full_of_missing u e.2.2.1 k))

theorem replacement (u : A) : Varies F w A u.val k ↔ Detects F w (substitute A u.val k) := by
  constructor
  · rintro ⟨x,y,e,n⟩
    exact (t.substitute_at u e n).1.1
  intro d
  have f := t.1.finite
  have b := Set.ncard_insert_le k (A \ {u.val})
  have g : 0 < A.ncard := Set.ncard_pos f |>.mpr ⟨_,u.property⟩
  rw [Set.ncard_sdiff_singleton_of_mem u.property] at b
  have r := t.change d (f.sdiff.insert k) (by unfold substitute; omega)
  obtain ⟨x,a⟩ := t.nonempty
  obtain ⟨y,e,_⟩ := t.neighbor a u
  exact ⟨x,y,e,fun n => e.2.2.2 (r.separated a e.2.1 (by
    rintro i (rfl|p)
    · exact n
    exact e.2.2.1 i p))⟩

theorem substitutes (u : A) (v : Varies F w A u.val k) :
    Tight F w (substitute A u.val k) := by
  obtain ⟨x,y,e,n⟩ := v
  exact t.substitute_at u e n

theorem uniform_change (u : A) (v : Varies F w A u.val k)
    (e : across F w A u.val x y) : ¬ F k x y := by
  intro n
  apply e.2.2.2
  apply (t.substitutes u v).separated e.1 e.2.1
  rintro i (rfl|p)
  · exact n
  exact e.2.2.1 i p

theorem any_change_binary (u : A) (v : Varies F w A u.val k) :
    Narrow (Setoid.comap (Subtype.val : occupied w → X) (F k)) :=
  (t.substitutes u v).binary ⟨k,.inl rfl⟩

theorem two_changes (u b : A) (n : u ≠ b) (p : Varies F w A u.val k)
    (q : Varies F w A b.val k) (a : x ∈ occupied w) : -w x = w x := by
  obtain ⟨y,e,_⟩ := t.neighbor a b
  have r := t.substitutes u p
  have bn : b.val ≠ u.val := fun l => n (Subtype.ext l.symm)
  let c : substitute A u.val k := ⟨b,.inr ⟨b.property,bn⟩⟩
  obtain ⟨z,g,_⟩ := r.neighbor a c
  have r₁ := t.moves b e
  have r₂ : ¬F b.val x z := r.moves c g
  have m : F b.val y z := by
    rcases t.binary b ⟨_,a⟩ ⟨_,e.2.1⟩ ⟨_,g.2.1⟩ with b|b|b
    · exact (r₁ b).elim
    · exact b
    exact (r₂ b).elim
  have d : y ≠ z := by
    have v : k ≠ b.val := by
      intro v
      obtain ⟨o,l,_⟩ := t.neighbor a u
      exact t.uniform_change u p l (by rw [v]; exact l.2.2.1 _ ⟨b.property,bn⟩)
    intro l
    exact t.uniform_change b q e (l.symm ▸ g.2.2.1 _ ⟨.inl rfl,v⟩)
  have yz : across F w A u.val y z := by
    refine ⟨e.2.1,g.2.1,fun i l => ?_,d⟩
    by_cases h : i = b.val
    · subst i
      exact m
    exact (F i).trans ((F i).symm (e.2.2.1 _ ⟨l.1,h⟩)) (g.2.2.1 _ ⟨.inr l,h⟩)
  have h := t.opposite u yz
  rw [r.opposite c g,t.opposite b e,neg_neg] at h
  exact h

end Tight


#print axioms Tight.moves
#print axioms Tight.replacement
#print axioms Tight.substitutes
#print axioms Tight.uniform_change
#print axioms Tight.any_change_binary
#print axioms Tight.two_changes

end Contrast

end GaloisForLFunctions.HTGeometry.Distinctions
