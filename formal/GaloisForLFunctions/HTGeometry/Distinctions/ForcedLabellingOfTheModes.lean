import GaloisForLFunctions.HTGeometry.Distinctions.EveryModePermutationAtNoExtraRank

/-!
# The unique transport of modes at minimum binary rank

A minimum joint response contains the same modes on every copy. Once their order on one reference copy is fixed, all further identifications are forced by restriction.
-/

open scoped Classical
noncomputable section

namespace GaloisForLFunctions.HTGeometry.Distinctions

namespace Pool

variable {X Y : Type*} {M : Set (Set X)} {x y : X} {S T U V : Set X}
  {F G H : Set X → Set X} {A B : Set (Set X)} {p q : X → X}

namespace BinaryRank

open Finset

variable {X Y I J : Type*} {x : X} {S T U : Set X} {M N A B : Set (Set X)}
  {P Q : Finset (Set (Set X))} {f : I → Set (Set X)} {R : Finset I}
  {i j : I} {w v : I → ZMod 2}

variable {Z : Set (Set Y)} {a : X → Y} {D : Finset (Set (Set Y))}
  {K L : Set (Set (I × X))} {C : Finset (Set (Set (I × X)))}
  {E F' : I → Equiv.Perm (↥P)} {e g : Equiv.Perm (↥P)}

/-- Fixing one population as reference gives a canonical simultaneous labelling. -/
theorem Optimal.labelling (t : Optimal M K) (h : Spectrum M P) (i : I) :
    ∃ E : I → Equiv.Perm (↥P), E i = Equiv.refl _ ∧ Aligned K E := by
  obtain ⟨j,z,b⟩ := (optimal_iff i).mp t
  obtain ⟨C,u,_⟩ := spectrum_iff.mpr z
  have isos (l : I) : ∃ r : ↥C ≃ ↥P, ∀ B, (r B).val = pull (port l) B.val :=
    (u.restriction_equiv h (j l) b.le).exists
  choose r q using isos
  refine ⟨fun l => (r i).symm.trans (r l),Equiv.symm_trans_self _,fun A => ((r i).symm A).val,
    fun A => u.1 _ ((r i).symm A).property,fun A l => (q l _).symm,fun U => ?_⟩
  exact (u.2 U).trans (((Finset.sum_coe_sort C (fun B => bit B U)).symm).trans
    (Equiv.sum_comp (r i).symm (fun B => bit B.val U)).symm)

/-- Joint modes with given one-copy restrictions are identifiable inside
the joint bit, even when the number of populations is infinite. -/
theorem match_modes {f g : ↥P → Set (Set (I × X))}
    (s : Spectrum K (univ.image f)) (t : Spectrum K (univ.image g))
    (a : ∀ A j, pull (port j) (f A) = (E j A).val)
    (b : ∀ A j, pull (port j) (g A) = (F' j A).val) (i : I) :
    ∀ A, f A = g ((F' i).symm (E i A)) := by
  intro A
  have v : f A ∈ univ.image g := by rw [← s.unique t]; exact mem_image_of_mem _ (mem_univ _)
  obtain ⟨B,_,m⟩ := mem_image.mp v
  have w : E i A = F' i B := Subtype.ext (by rw [← a,← b,m])
  rw [w,Equiv.symm_apply_apply,m]

/-- All ambiguity in the labels is a common permutation of the source. -/
theorem Aligned.compare (t : Aligned K E) (s : Aligned K F') (i j : I) (A : ↥P) :
    E j A = F' j ((F' i).symm (E i A)) := by
  obtain ⟨f,p,a,r⟩ := t
  obtain ⟨g,q,b,w⟩ := s
  have l := match_modes (aligned_spectrum p a r i) (aligned_spectrum q b w i) a b i A
  exact Subtype.ext (by rw [← a,← b,l])

theorem Aligned.unique (t : Aligned K E) (s : Aligned K F') (v : E i = F' i) :
    E = F' := by
  funext j
  apply Equiv.ext
  intro A
  simpa only [v,Equiv.symm_apply_apply] using t.compare s i j A

theorem classification (h : Spectrum M P) (i : I) :
    Optimal M K ↔ ∃! E : I → Equiv.Perm (↥P), E i = Equiv.refl _ ∧ Aligned K E := by
  constructor
  · intro t
    obtain ⟨E,q,u⟩ := t.labelling h i
    exact ⟨E,⟨q,u⟩,fun _ v => v.2.unique u (v.1.trans q.symm)⟩
  rintro ⟨_,⟨_,u⟩,_⟩
  exact u.optimal h i

theorem all_minimum_bits (M : Set (Set X)) (K : Set (Set (I × X))) (i : I) :
    Optimal M K ↔ ∃ P, Spectrum M P ∧
      ∃! E : I → Equiv.Perm (↥P), E i = Equiv.refl _ ∧ Aligned K E := by
  constructor
  · intro t
    obtain ⟨P,h,_⟩ := spectrum_iff.mpr (restriction_cost (t.1 i) t.2.1).1
    exact ⟨P,h,(classification h i).mp t⟩
  rintro ⟨_,h,u⟩
  exact (classification h i).mpr u

#print axioms Optimal.labelling
#print axioms match_modes
#print axioms Aligned.compare
#print axioms Aligned.unique
#print axioms classification
#print axioms all_minimum_bits

end BinaryRank

end Pool

end GaloisForLFunctions.HTGeometry.Distinctions
