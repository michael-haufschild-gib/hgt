import GaloisForLFunctions.HTGeometry.Distinctions.ParityOfEveryDetector

/-!
# Integer signs exclude every multiple dependence on the odd support

In characteristic two a reading could give parity on
several directions. Such a reading would convert one
step to two in another minimal detector. The bound on
total variation rules this out.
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


theorem no_two (t : Tight F (residue z) A) (h : Quiet F z A.ncard) (s : small z A.ncard)
    (u v : A) (n : u ≠ v) (m : Varies F (residue z) A u.val i)
    (l : Varies F (residue z) A v.val i) : False := by
  obtain ⟨x,a⟩ := t.nonempty
  obtain ⟨y,e,_⟩ := t.neighbor a v
  have b := same_parity t (t.substitutes u m) h s a e.2.1
  rw [edge_difference t v e,Set.ncard_singleton,two_after_replacement t u v n m l e] at b
  exact Nat.not_even_one (b.mpr ⟨1,rfl⟩)

theorem straight (t : Tight F (residue z) A) (h : Quiet F z A.ncard) (s : small z A.ncard) :
    Copies F (residue z) A := by
  intro k
  by_cases m : directions F (residue z) A k = ∅
  · exact .inl (t.silent.mpr m)
  obtain ⟨u,l⟩ := Set.nonempty_iff_ne_empty.mpr m
  refine .inr ⟨u,(t.repeats u).mpr (Set.ext fun v => ?_)⟩
  exact ⟨fun p => by_contra fun n => no_two t h s v u n p l,fun e => (show v = u from e).symm ▸ l⟩

def signedUnit (p : X → Prop) (x : X) : ℤ := if p x then 1 else -1

def liftOdd (z : X → ℤ) (p : X → Prop) := mask (signedUnit p) (occupied (residue z))

omit [Fintype X] in
theorem lifted_support (z : X → ℤ) (p : X → Prop) :
    occupied (liftOdd z p) = occupied (residue z) := by
  rw [liftOdd,mask_support]
  apply Set.Subset.antisymm Set.inter_subset_right
  intro x h
  refine ⟨?_,h⟩
  change signedUnit p x ≠ 0
  unfold signedUnit
  split <;> decide

theorem lifted_size (z : X → ℤ) (p : X → Prop) :
    volume (liftOdd z p) = (occupied (residue z)).ncard := by
  rw [count,volume]
  apply sum_congr rfl
  intro x _
  unfold liftOdd mask signedUnit
  split_ifs <;> rfl

theorem lifted_sign (t : Tight F (residue z) A) (b : o ∈ occupied (residue z))
    (u : A) (a : x ∈ occupied (residue z)) :
    liftOdd z (predict F z A o) (t.translate {u} x) = -liftOdd z (predict F z A o) x := by
  obtain ⟨c,e⟩ := t.translated a {u}
  have k := comparison t b a c z
  rw [e,Set.ncard_singleton] at k
  have q := mt k.mp Nat.not_even_one
  unfold liftOdd mask
  rw [if_pos c,if_pos a]
  unfold signedUnit
  by_cases r : predict F z A o x
  · rw [if_pos r,if_neg (fun p => q (iff_of_true r p))]
  rw [if_neg r,if_pos (show predict F z A o (t.translate {u} x) from
    by_contra fun p => q (iff_of_false r p)),neg_neg]


#print axioms no_two
#print axioms straight
#print axioms lifted_support
#print axioms lifted_size
#print axioms lifted_sign

end Gap

end Contrast

end GaloisForLFunctions.HTGeometry.Distinctions
