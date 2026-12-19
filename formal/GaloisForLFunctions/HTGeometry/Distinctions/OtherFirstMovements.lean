import GaloisForLFunctions.HTGeometry.Distinctions.MinimalDisagreements

/-!
# The sharp obstructions to a two-question law

Once all transpositions preserve profiles, every one is a
first movement. A copy has the same support. When two
disjoint pairs give the same disagreement set, performing
both swaps at once is also a first movement.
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

def NoCoincidence (a : Q → Set X) :=
  ∀ i j p q, Separate i j p q → split a i j ≠ split a p q

theorem Separate.four (k : Separate i j p q) :
    let s := (swap p q : Q → Q) ∘ swap i j
    s i = j ∧ s j = i ∧ s p = q ∧ s q = p := by
  obtain ⟨_,_,m,n,s,t⟩ := k
  simp only [Function.comp_apply,swap_apply_left,swap_apply_right,
    swap_apply_of_ne_of_ne s t,swap_apply_of_ne_of_ne m n,
    swap_apply_of_ne_of_ne m.symm s.symm,swap_apply_of_ne_of_ne n.symm t.symm,and_self]

theorem Symmetric.first (d : Reduced a) (h : Symmetric a) (n : i ≠ j)
    (k : Code a f (swap i j)) : FirstMove (Set.range a) f := by
  refine ⟨k.admissible,mt (k.trivial d).mp (swap_ne n),?_⟩
  intro g m l b
  obtain ⟨s,t⟩ := admissible_iff.mp m
  obtain ⟨p,r⟩ := Function.ne_iff.mp (mt (t.trivial d).mpr l)
  have c : p ≠ s p := Ne.symm r
  rw [k.swap_motion d] at b ⊢
  have z := (t.inside p).trans b
  rcases endpoints d h c n z with ⟨e,u⟩|⟨e,u⟩|⟨_,e⟩
  · rw [← e,← u]
    exact t.inside p
  · rw [← e,← u,flip]
    exact t.inside p
  rw [← e]
  exact t.inside p

theorem Pure.no_coincidence (d : Reduced a) (h : Pure a) : NoCoincidence a := by
  intro i j p q r e
  obtain ⟨f,k⟩ := valid.mp (h.1 i j)
  obtain ⟨g,l⟩ := valid.mp (h.1 p q)
  have t := k.comp l
  have y := r.four
  have b : moved (f ∘ g) = split a i j := by
    apply Set.Subset.antisymm
    · intro x m
      by_contra n
      have k₁ : f x = x := by_contra fun u => n ((k.swap_motion d).le u)
      have k₂ : g x = x := by_contra fun u => n (e.ge ((l.swap_motion d).le u))
      exact m ((congrArg f k₂).trans k₁)
    have c := t.inside i
    rwa [y.1] at c
  have w := identical (h.1.first d r.1 k) t.admissible ((k.swap_motion d).trans b.symm)
  obtain ⟨u,v,_,a⟩ := (h.2 _).mp w
  have z := t.faithful d a
  change (swap p q ∘ swap i j) i = j ∧ (swap p q ∘ swap i j) j = i ∧
    (swap p q ∘ swap i j) p = q ∧ (swap p q ∘ swap i j) q = p at y
  rw [z] at y
  obtain ⟨ij,pq,ip,_,jp,_⟩ := r
  have points (x : Q) (t : swap u v x ≠ x) : x = u ∨ x = v :=
    by_contra fun b => t (swap_apply_of_ne_of_ne (fun n => b (.inl n)) (fun n => b (.inr n)))
  have v₁ := points i (fun n => ij (n.symm.trans y.1))
  have v₂ := points j (fun n => ij (y.2.1.symm.trans n))
  have v₃ := points p (fun n => pq (n.symm.trans y.2.2.1))
  grind only

#print axioms Separate.four
#print axioms Symmetric.first
#print axioms Pure.no_coincidence

end Rows

end Statements.Experiments

end GaloisForLFunctions.HTGeometry.Distinctions
