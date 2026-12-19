import GaloisForLFunctions.HTGeometry.Distinctions.OtherFirstMovements

/-!
# A test for all first movements to be transpositions

The criterion involves only possible profiles, including
in infinite systems. It permits irreversible functions and
does not assume any algebra on the items.
-/

open scoped Classical
noncomputable section

namespace GaloisForLFunctions.HTGeometry.Distinctions

namespace Statements.Experiments

open Readings.Incidence.Changes

variable {X Y : Type*} {H : Set (Set X)} {D E : Set X} {f g k : X → X} {x y : X}
  {M : Set (X → X)}

namespace Rows

variable {Q : Type*} {a : Q → Set X} {i j l m p q : Q} {s t : Q → Q} {U V W : Set Q}

open Equiv

theorem restrict_code (d : Reduced a) (h : Symmetric a) (k : NoCoincidence a)
    (n : i ≠ j) (c : Code a f s) (l : moved f ⊆ split a i j) (p : Q) :
    s p = p ∨ (p = i ∧ s p = j) ∨ (p = j ∧ s p = i) := by
  rcases eq_or_ne p (s p) with e|e
  · exact .inl e.symm
  right
  rcases endpoints d h e n ((c.inside p).trans l) with t|t|⟨b,v⟩
  · exact .inl t
  · exact .inr t
  exact (k _ _ _ _ b v).elim

theorem first_support (d : Reduced a) (h : Symmetric a)
    (m : FirstMove (Set.range a) f) (c : Code a f s) (n : i ≠ s i) :
    moved f = split a i (s i) := by
  obtain ⟨g,t⟩ := valid.mp (h i (s i))
  have l := (t.swap_motion d).le.trans (c.inside i)
  exact Set.Subset.antisymm
    ((m.2.2 _ t.admissible (mt (t.trivial d).mp (swap_ne n)) l).trans (t.swap_motion d).le)
    (c.inside i)

theorem must_swap (d : Reduced a) (h : Symmetric a) (k : NoCoincidence a)
    (z : NoCopy a) (m : FirstMove (Set.range a) f) : Elementary a f := by
  obtain ⟨s,c⟩ := admissible_iff.mp m.1
  obtain ⟨i,n⟩ := Function.ne_iff.mp (mt (c.trivial d).mpr m.2.1)
  have b : i ≠ s i := Ne.symm n
  have p := restrict_code d h k b c (first_support d h m c b).le
  have l (q) (u : q ≠ i) (v : q ≠ s i) : s q = q :=
    (p q).resolve_right fun t => t.elim (fun a => u a.1) (fun a => v a.1)
  have r : s (s i) = i := by
    rcases p (s i) with t|⟨t,_⟩|⟨_,t⟩
    · have e : s = send i (s i) := by
        funext q
        rw [send]
        split
        · rename_i r
          rw [r]
        rename_i u
        rcases eq_or_ne q (s i) with v|v
        · rw [v]; exact t
        exact l _ u v
      exact (z i _ b (e ▸ c.valid)).elim
    · exact (b t.symm).elim
    exact t
  have e : s = swap i (s i) := by
    funext q
    rw [swap_apply_def]
    split_ifs with u v
    · rw [u]
    · rw [v]; exact r
    exact l q u v
  exact ⟨_,_,b,by rw [← e]; exact c⟩

theorem pure (d : Reduced a) :
    Pure a ↔ Symmetric a ∧ NoCopy a ∧ NoCoincidence a := by
  refine ⟨fun h => ⟨h.1,h.no_copy d,h.no_coincidence d⟩,?_⟩
  rintro ⟨h,k,l⟩
  exact ⟨h,fun _ => ⟨must_swap d h l k,fun ⟨_,_,n,t⟩ => h.first d n t⟩⟩

theorem Pure.involutive (d : Reduced a) (h : Pure a) (m : FirstMove (Set.range a) f) :
    Function.Involutive f := by
  obtain ⟨_,_,_,k⟩ := (h.2 _).mp m
  exact k.twice d

theorem Pure.all_pairs (d : Reduced a) (h : Pure a) (n : i ≠ j) :
    ∃! f, FirstMove (Set.range a) f ∧ Code a f (swap i j) := by
  obtain ⟨_,t⟩ := valid.mp (h.1 i j)
  exact ⟨_,⟨h.1.first d n t,t⟩,fun _ b => b.2.unique d t⟩

#print axioms restrict_code
#print axioms first_support
#print axioms must_swap
#print axioms pure
#print axioms Pure.involutive
#print axioms Pure.all_pairs

end Rows

end Statements.Experiments

end GaloisForLFunctions.HTGeometry.Distinctions
