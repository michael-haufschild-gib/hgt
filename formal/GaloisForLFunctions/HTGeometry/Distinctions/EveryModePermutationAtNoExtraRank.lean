import GaloisForLFunctions.HTGeometry.Distinctions.TransportAtMinimumBinaryRank

/-!
# All permutations occur at minimum binary rank

Every assignment of the same modes to the populations, in arbitrary order on each of them, gives at least one joint bit with the minimum possible number of independent rows.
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

/-- The explicit simultaneous choice of joint modes, one per input mode. -/
def copies (E : I → Equiv.Perm (↥P)) := univ.image (box E)

def mixture (E : I → Equiv.Perm (↥P)) := mark (copies E)

theorem copies_spectrum (h : Proper P) (E : I → Equiv.Perm (↥P)) :
    Spectrum (mixture E) (copies E) := by
  apply marked
  rintro A m
  obtain ⟨B,_,rfl⟩ := mem_image.mp m
  exact proper_box h E B

/-- The modes can in principle accept fewer infinite samples than the
full box does. On each separate copy the marginals are exact. -/
def Aligned (K : Set (Set (I × X))) (E : I → Equiv.Perm (↥P)) :=
  ∃ f : ↥P → Set (Set (I × X)), (∀ A, Mode (f A)) ∧
    (∀ A i, pull (port i) (f A) = (E i A).val) ∧
    ∀ U, bit K U = ∑ A, bit (f A) U

theorem mixture_formula (h : Proper P) (E : I → Equiv.Perm (↥P)) (i : I) (U : Set (I × X)) :
    bit (mixture E) U = ∑ A, bit (box E A) U := by
  rw [mixture,bit_mark,sumBits,copies,Finset.sum_image (box_injective h E i).injOn]

theorem mixture_aligned (h : Proper P) (E : I → Equiv.Perm (↥P)) (i : I) :
    Aligned (mixture E) E :=
  ⟨box E,proper_box h E,pull_box h E,mixture_formula h E i⟩

theorem Aligned.joint (t : Aligned K E) (h : Spectrum M P) : Joint M K := by
  obtain ⟨f,_,a,r⟩ := t
  intro i S
  change S ∈ pull (port i) K ↔ S ∈ M
  apply bit_eq.mp
  change bit K (port i '' S) = bit M S
  rw [r,h.2,sumBits,← Finset.sum_coe_sort P (fun A => bit A S),
    ← Equiv.sum_comp (E i) (fun A => bit A.val S)]
  apply Finset.sum_congr rfl
  intro A _
  rw [← a A i]
  rfl

theorem aligned_injective {f : ↥P → Set (Set (I × X))}
    (a : ∀ A i, pull (port i) (f A) = (E i A).val) (i : I) : Function.Injective f := by
  intro A B r
  exact (E i).injective (Subtype.ext (by rw [← a,← a B,r]))

theorem aligned_spectrum {f : ↥P → Set (Set (I × X))} (h : ∀ A, Mode (f A))
    (a : ∀ A i, pull (port i) (f A) = (E i A).val)
    (t : ∀ U, bit K U = ∑ A, bit (f A) U) (i : I) :
    Spectrum K (univ.image f) := by
  constructor
  · intro B b
    obtain ⟨A,_,rfl⟩ := mem_image.mp b
    exact h A
  intro U
  rw [t,sumBits,Finset.sum_image (aligned_injective a i).injOn]

theorem Aligned.rank (t : Aligned K E) (h : Spectrum M P) (i : I) :
    Few K ∧ cost K = cost M := by
  obtain ⟨f,l,a,r⟩ := t
  have u := aligned_spectrum l a r i
  exact ⟨u.few,by rw [u.rank,h.rank,card_image_of_injective _ (aligned_injective a i),
    card_univ,Fintype.card_coe]⟩

/-- The lower bound given by a single population is always attainable.
For unrestricted cardinalities finiteness is tested on the joint bit itself. -/
theorem optimal_iff (i : I) : Optimal M K ↔ Joint M K ∧ Few K ∧ cost K = cost M := by
  refine ⟨fun t => ⟨t.1,t.2.1,?_⟩,fun ⟨j,l,b⟩ => ⟨j,l,fun L u m => ?_⟩⟩
  · obtain ⟨g,v⟩ := restriction_cost (t.1 i) t.2.1
    obtain ⟨P,h,_⟩ := spectrum_iff.mpr g
    have a := mixture_aligned h.1 (fun _ : I => Equiv.refl ↥P) i
    obtain ⟨r,s⟩ := a.rank h i
    exact le_antisymm ((t.2.2 _ (a.joint h) r).trans s.le) v
  rw [b]
  exact (restriction_cost (u i) m).2

theorem Aligned.optimal (t : Aligned K E) (h : Spectrum M P) (i : I) : Optimal M K :=
  (optimal_iff i).mpr ⟨t.joint h,t.rank h i⟩

theorem mixture_optimal (h : Spectrum M P) (E : I → Equiv.Perm (↥P)) (i : I) :
    Optimal M (mixture E) := (mixture_aligned h.1 E i).optimal h i

theorem optimal_exists (M : Set (Set X)) (i : I) :
    (∃ K : Set (Set (I × X)), Optimal M K) ↔ Few M := by
  constructor
  · rintro ⟨K,t⟩
    exact (restriction_cost (t.1 i) t.2.1).1
  intro l
  obtain ⟨P,h,_⟩ := spectrum_iff.mpr l
  exact ⟨_,mixture_optimal h (fun _ : I => Equiv.refl ↥P) i⟩

#print axioms copies_spectrum
#print axioms mixture_formula
#print axioms mixture_aligned
#print axioms Aligned.joint
#print axioms aligned_injective
#print axioms aligned_spectrum
#print axioms Aligned.rank
#print axioms optimal_iff
#print axioms Aligned.optimal
#print axioms mixture_optimal
#print axioms optimal_exists

end BinaryRank

end Pool

end GaloisForLFunctions.HTGeometry.Distinctions
