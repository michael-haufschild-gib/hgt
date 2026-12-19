import GaloisForLFunctions.HTGeometry.Distinctions.PrimeOrFlat

/-!
# Lifting unavoidable blocks through a factorization

Every admissible group projects to a group in the outer
operation. When the fibres are strong, pulling back any strong
block also gives a strong block. Maximality of the fibres then
forces the outer operation to be prime or flat.
-/

open scoped Classical
noncomputable section

namespace GaloisForLFunctions.HTGeometry.Distinctions

namespace Dynamics

open Records Laws Contrast Observations

namespace Synthesis

universe u

variable {I J : Type u} {T : Good I} {V : Good J} {π : J → I} {U : Local π}
  {A B : Set I} {X Y : Set J} {i j : I} {x y : J}

def MaxStrong (T : Good I) (A : Set I) :=
  Strong T A ∧ A ⊂ Set.univ ∧ ∀ B, Strong T B → A ⊆ B → B ⊂ Set.univ → B ⊆ A

theorem MaxStrong.eq (a : MaxStrong T A) (b : MaxStrong T B) (m : (A ∩ B).Nonempty) : A = B := by
  rcases ((a.1.fits b.1.1.2).chain m) with l|l
  · exact Set.Subset.antisymm l (a.2.2 _ b.1 l b.2.1)
  exact Set.Subset.antisymm (b.2.2 _ a.1 l a.2.1) l

theorem group_image (s : Function.Surjective π) (t : Block (substitute T U) X) :
    Block T (π '' X) := by
  rintro _ ⟨a,p,rfl⟩ _ ⟨b,q,rfl⟩ k n
  obtain ⟨c,rfl⟩ := s k
  have e : c ∉ X := fun y => n ⟨c,y,rfl⟩
  have l : π a ≠ π c := fun u => n ⟨a,p,u⟩
  have r : π b ≠ π c := fun u => n ⟨b,q,u⟩
  exact (view_across T U l).symm.trans ((t _ p _ q _ e).trans (view_across T U r))

theorem group_preimage (b : Block T A) (U : Local π) : Block (substitute T U) (π ⁻¹' A) := by
  intro x a y v z n
  have l : π x ≠ π z := fun e => n (show π z ∈ A from e ▸ (show π x ∈ A from a))
  have r : π y ≠ π z := fun e => n (show π z ∈ A from e ▸ (show π y ∈ A from v))
  exact (view_across T U l).trans ((b _ a _ v _ n).trans (view_across T U r).symm)

theorem strong_preimage (s : Function.Surjective π)
    (m : ∀ i, Strong (substitute T U) {x | π x = i}) (t : Strong T A) :
    Strong (substitute T U) (π ⁻¹' A) := by
  obtain ⟨i,p⟩ := t.1.1
  obtain ⟨u,rfl⟩ := s i
  refine ⟨⟨⟨u,p⟩,group_preimage t.1.2 U⟩,fun X a => ?_⟩
  by_contra e
  obtain ⟨⟨x,d,n⟩,⟨y,b,y'⟩,⟨z,q,f⟩⟩ := cross_iff.mpr e
  have k := (t.fits (group_image s a)).chain ⟨π y,b,y,y',rfl⟩
  obtain ⟨w,v,h⟩ := k.resolve_right (fun l => f (l ⟨z,q,rfl⟩)) d
  have l := ((m (π x)).fits a).chain ⟨w,h,v⟩
  rcases l with c|c
  · exact n (c rfl)
  have g : π z = π x := c q
  exact f (show π z ∈ A from g.symm ▸ (show π x ∈ A from d))

theorem reduced_outer (s : Function.Surjective π)
    (m : ∀ i, MaxStrong (substitute T U) {x | π x = i}) : Reduced T := by
  intro A t l i p j q
  have k := strong_preimage s (fun i => (m i).1) t
  have a : π ⁻¹' A ⊂ Set.univ := by
    refine ⟨Set.subset_univ _,fun e => l.2 fun b _ => ?_⟩
    obtain ⟨x,rfl⟩ := s b
    exact e (Set.mem_univ x)
  have u : {x | π x = i} ⊆ π ⁻¹' A := fun x n =>
    show π x ∈ A from (show π x = i from n).symm ▸ p
  have b := (m i).2.2 _ k u a
  obtain ⟨y,rfl⟩ := s j
  exact (show π y = i from b q).symm

#print axioms MaxStrong.eq
#print axioms group_image
#print axioms group_preimage
#print axioms strong_preimage
#print axioms reduced_outer

end Synthesis

end Dynamics

end GaloisForLFunctions.HTGeometry.Distinctions
