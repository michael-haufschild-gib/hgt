import GaloisForLFunctions.HTGeometry.Distinctions.BitCostOfAnEntireTable

/-!
# Joint modes restrict bijectively at equal rank

When a subpopulation presents a given record, restricting the joint modes can only lower rank. At equality the restriction itself supplies a bijection. Conversely a permutation at every population yields a box of modes.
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

/-- The restriction of a mark or of a mode along a map of populations. -/
def pull (a : X → Y) (Z : Set (Set Y)) := {S | a '' S ∈ Z}

theorem Mode.pull (h : Mode Z) (a : X → Y) : Mode (BinaryRank.pull a Z) := by
  constructor
  · change a '' ∅ ∈ Z
    rw [Set.image_empty]
    exact h.1
  intro S T
  change a '' (S ∪ T) ∈ Z ↔ _
  rw [Set.image_union]
  exact h.2 _ _

theorem Spectrum.restrict (h : Spectrum Z D) (a : X → Y) :
    Spectrum (pull a Z) (survives D (pull a)) := by
  refine support_of_list (fun A b => (h.1 A b).pull a) (fun S => ?_)
  exact h.2 (a '' S)

theorem Spectrum.restriction (h : Spectrum Z D) (p : Presents M Z a) :
    Spectrum M (survives D (pull a)) := by
  rw [← show pull a Z = M from Set.ext p]
  exact h.restrict a

theorem restriction_cost (p : Presents M Z a) (k : Few Z) : Few M ∧ cost M ≤ cost Z := by
  obtain ⟨D,h,_⟩ := spectrum_iff.mpr k
  have b := h.restriction p
  exact ⟨b.few,by rw [b.rank,h.rank]; exact survives_card D _⟩

/-- When rank is conserved, no two modes can merge and no mode disappears. -/
theorem Spectrum.restriction_bijective (h : Spectrum Z D) (u : Spectrum M P)
    (p : Presents M Z a) (b : cost Z ≤ cost M) :
    D.image (pull a) = P ∧ Set.InjOn (pull a) D := by
  rw [h.rank,u.rank] at b
  exact u.list_equality (fun A w => (h.1 A w).pull a)
    (fun S => (bit_eq.mpr (show S ∈ M ↔ S ∈ pull a Z from (p S).symm)).trans (h.2 (a '' S))) b

theorem Spectrum.restriction_equiv (h : Spectrum Z D) (u : Spectrum M P)
    (p : Presents M Z a) (b : cost Z ≤ cost M) :
    ∃! r : ↥D ≃ ↥P, ∀ B, (r B).val = pull a B.val := by
  obtain ⟨w,l⟩ := h.restriction_bijective u p b
  let r : ↥D → ↥P := fun B =>
    ⟨pull a B.val,w ▸ (show pull a B.val ∈ D.image (pull a) from mem_image_of_mem _ B.property)⟩
  have inj : Function.Injective r :=
    fun B A t => Subtype.ext (l B.property A.property (congrArg Subtype.val t))
  have hit : Function.Surjective r := by
    intro A
    have q : A.val ∈ D.image (pull a) := by rw [w]; exact A.property
    obtain ⟨B,m,t⟩ := mem_image.mp q
    exact ⟨⟨B,m⟩,Subtype.ext t⟩
  exact ⟨Equiv.ofBijective r ⟨inj,hit⟩,fun _ => rfl,
    fun _ y => Equiv.ext fun B => Subtype.ext (y B)⟩

/-- Minimize the dimension of the binary row space among joint bits
admitting a finite-dimensional representation. -/
def Optimal (M : Set (Set X)) (K : Set (Set (I × X))) :=
  Joint M K ∧ Few K ∧ ∀ L : Set (Set (I × X)), Joint M L → Few L → cost K ≤ cost L

/-- Every permutation of the one-copy modes has a candidate joint mode. -/
def box (E : I → Equiv.Perm (↥P)) (A : ↥P) : Set (Set (I × X)) :=
  {U | ∀ i, slice U i ∈ (E i A).val}

theorem proper_box (h : Proper P) (E : I → Equiv.Perm (↥P)) (A : ↥P) :
    Mode (box E A) := by
  have b (i : I) := h _ (E i A).property
  constructor
  · exact fun i => (b i).1
  intro U V
  have t (i : I) : slice (U ∪ V) i ∈ (E i A).val ↔
      slice U i ∈ (E i A).val ∧ slice V i ∈ (E i A).val := by
    rw [slice_union,(b i).2]
  simp only [box,Set.mem_setOf_eq,t,forall_and]

theorem pull_box (h : Proper P) (E : I → Equiv.Perm (↥P)) (A : ↥P) (i : I) :
    pull (port i) (box E A) = (E i A).val := by
  apply Set.ext
  intro S
  change (∀ j, slice (port i '' S) j ∈ (E j A).val) ↔ _
  refine ⟨fun l => by simpa only [slice_here] using l i,fun t j => ?_⟩
  by_cases b : i = j
  · subst j
    rwa [slice_here]
  rw [slice_other b]
  exact (h _ (E j A).property).1

theorem box_injective (h : Proper P) (E : I → Equiv.Perm (↥P)) (i : I) :
    Function.Injective (box E) := by
  intro A B m
  exact (E i).injective (Subtype.ext (by rw [← pull_box h,← pull_box h E B,m]))

#print axioms Mode.pull
#print axioms Spectrum.restrict
#print axioms Spectrum.restriction
#print axioms restriction_cost
#print axioms Spectrum.restriction_bijective
#print axioms Spectrum.restriction_equiv
#print axioms proper_box
#print axioms pull_box
#print axioms box_injective

end BinaryRank

end Pool

end GaloisForLFunctions.HTGeometry.Distinctions
