import GaloisForLFunctions.HTGeometry.Distinctions.CostOfTwoPredictions

/-!
# Agreement of the signs for all minimum detectors

Travel parallel to any chosen difference on the odd
support. Each answer either changes on every one of
these translations or on none. A disagreement about
the parity of the difference would force half the cube
to receive inconsistent signs.
-/

open scoped Classical
noncomputable section

namespace GaloisForLFunctions.HTGeometry.Distinctions

namespace Contrast

open Records Laws Observations

namespace Gap

variable {I X R : Type*} {F : I → Setoid X} {x y o : X} {i j : I}
  {A B : Set I} {C U V P Q : Set X} {d : ℕ}


variable [Fintype X] {z v : X → ℤ} {r : X → ZMod 2}

open Finset


theorem comparison (t : Tight F r A) (a : o ∈ occupied r) (b : x ∈ occupied r)
    (c : y ∈ occupied r) (z : X → ℤ) :
    (predict F z A o x ↔ predict F z A o y) ↔ Even (pattern F A x y).ncard := by
  haveI : Finite A := t.1.finite
  rw [t.add a b c,toggle_even (Set.toFinite _) (Set.toFinite _),predict,predict]
  tauto

theorem parallel (t : Tight F r A) (B : Set I)
    (a : o ∈ occupied r) (b : x ∈ occupied r) (c : y ∈ occupied r) :
    pattern F B o (t.translate (pattern F A x y) o) = pattern F B x y := by
  obtain ⟨d,l⟩ := t.translated a (pattern F A x y)
  apply Set.ext
  intro j
  apply not_congr
  rw [t.parity_reading a d,t.parity_reading b c,l]

theorem same_parity (t : Tight F (residue z) A) (w : Tight F (residue z) B)
    (h : Quiet F z A.ncard) (s : small z A.ncard)
    (b : x ∈ occupied (residue z)) (c : y ∈ occupied (residue z)) :
    Even (pattern F A x y).ncard ↔ Even (pattern F B x y).ncard := by
  by_contra n
  let D := pattern F A x y
  let e : Equiv.Perm X := ⟨_,_,t.translate_twice D,t.translate_twice D⟩
  have l (u) (a : u ∈ occupied (residue z)) : e u ∈ occupied (residue z) :=
    (t.translated a D).1
  apply cannot_reverse_one t w b h s e l
  intro u a p q
  have k := comparison t b a (l u a) z
  have m := comparison w b a (l u a) z
  have v : pattern F A u (e u) = pattern F A x y := (t.translated a D).2
  have g : pattern F B u (e u) = pattern F B x y := parallel t B a b c
  rw [v] at k
  rw [g] at m
  exact n (k.symm.trans ((iff_congr p q).trans m))

theorem edge_difference (t : Tight F r A) (u : A) (e : across F r A u.val x y) :
    pattern F A x y = {u} := by
  apply Set.ext
  intro j
  refine ⟨fun n => by_contra fun m => n (e.2.2.1 _ ⟨j.property,?_⟩),?_⟩
  · exact fun a => m (Subtype.ext a)
  rintro (h : j = u)
  subst j
  exact t.moves _ e

theorem two_after_replacement (t : Tight F r A) {k : I} (u v : A) (n : u ≠ v)
    (m : Varies F r A u.val k) (l : Varies F r A v.val k)
    (e : across F r A v.val x y) :
    (pattern F (substitute A u.val k) x y).ncard = 2 := by
  let j : substitute A u.val k := ⟨k,.inl rfl⟩
  let i : substitute A u.val k := ⟨v,.inr ⟨v.property,fun q => n (Subtype.ext q.symm)⟩⟩
  have d : j ≠ i := by
    obtain ⟨a,b,g,w⟩ := m
    intro p
    have q : k = v.val := congrArg Subtype.val p
    exact w (by rw [q]; exact g.2.2.1 _ ⟨v.property,fun s => n (Subtype.ext s.symm)⟩)
  apply Set.ncard_eq_two.mpr
  refine ⟨j,i,d,Set.ext fun p => ?_⟩
  constructor
  · intro q
    rcases p.property with a|a
    · exact .inl (Subtype.ext a)
    exact .inr (show p = i from Subtype.ext (by_contra fun f => q (e.2.2.1 _ ⟨a.1,f⟩)))
  rintro (rfl|rfl)
  · exact t.uniform_change v l e
  exact t.moves v e


#print axioms comparison
#print axioms parallel
#print axioms same_parity
#print axioms edge_difference
#print axioms two_after_replacement

end Gap

end Contrast

end GaloisForLFunctions.HTGeometry.Distinctions
