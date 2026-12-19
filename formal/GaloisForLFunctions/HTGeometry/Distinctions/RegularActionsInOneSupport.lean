import GaloisForLFunctions.HTGeometry.Distinctions.ExactEncodingOfFirstMoves

/-!
# An arbitrary group at a first support

Left multiplication by a nonidentity element of a right
cancellative monoid moves every element. Encode this action.
All movements of this support, including their multiplication,
are recovered. No restriction to finite groups is needed.
-/

open scoped Classical
noncomputable section

namespace GaloisForLFunctions.HTGeometry.Distinctions

namespace Statements.Experiments

open Readings.Incidence.Changes

variable {X Y : Type*} {H : Set (Set X)} {D E : Set X} {f g k : X → X} {x y : X}
  {M : Set (X → X)}

variable {G : Type*} [Monoid G] {a b : G}

def translations (G : Type*) [Monoid G] :=
  Set.range (fun a : G => fun x => a * x)

def regular (a : G) := action fun x => a * x

def regularTable (G : Type*) [Monoid G] := table (translations G)

def activePart (G : Type*) : Set (Carrier G) := Set.range Sum.inl

theorem mult_closed (G : Type*) [Monoid G] : Closed (translations G) := by
  refine ⟨⟨1,funext one_mul⟩,?_⟩
  rintro _ ⟨a,rfl⟩ _ ⟨b,rfl⟩
  exact ⟨a * b,funext (mul_assoc a b)⟩

theorem regular_faithful : Function.Injective (regular (G := G)) := by
  intro a b h
  have e : a * 1 = b * 1 := congrFun (action_injective h) 1
  rwa [mul_one,mul_one] at e

theorem regular_one : regular (1 : G) = id :=
  (congrArg action (show (fun x : G => 1 * x) = id from funext one_mul)).trans action_id

theorem regular_mul (a b : G) : regular (a * b) = regular a ∘ regular b :=
  (congrArg action (funext (mul_assoc a b))).trans (action_comp _ _)

theorem regular_allowed (a : G) : Admissible (regularTable G) (regular a) :=
  action_admissible (mult_closed G) ⟨a,rfl⟩

theorem local_classification {F : Carrier G → Carrier G} :
    Admissible (regularTable G) F ∧ moved F ⊆ activePart G ↔ ∃! a, F = regular a := by
  constructor
  · rintro ⟨h,s⟩
    have m : Anchored F := by
      intro j
      by_contra n
      obtain ⟨_,e⟩ := s n
      contradiction
    obtain ⟨_,⟨⟨a,rfl⟩,rfl⟩,_⟩ := (realize (mult_closed G)).mp ⟨h,m⟩
    exact ⟨a,rfl,fun _ t => regular_faithful t.symm⟩
  rintro ⟨a,rfl,_⟩
  refine ⟨regular_allowed _,?_⟩
  rintro (p|j) t
  · exact ⟨_,rfl⟩
  exact (t rfl).elim

theorem regular_product (a b : G) {F : Carrier G → Carrier G} :
    After (regularTable G) (regular a) (regular b) F ↔ F = regular (a * b) := by
  rw [regularTable,outcome (table_separates (mult_closed G)),regular_mul]

theorem regular_compatibility (a b : G) :
    (∃ F, After (regularTable G) (regular a) (regular b) F ∧
      After (regularTable G) (regular b) (regular a) F) ↔ a * b = b * a := by
  simp only [regular_product]
  exact ⟨fun ⟨_,p,q⟩ => regular_faithful (p.symm.trans q),
    fun k => ⟨_,rfl,congrArg regular k⟩⟩

variable [IsRightCancelMul G]

theorem regular_support (n : a ≠ 1) : moved (regular a) = activePart G := by
  apply Set.Subset.antisymm (local_classification.mpr
    ⟨a,rfl,fun _ e => regular_faithful e.symm⟩).2
  rintro _ ⟨⟨x,y⟩,rfl⟩ t
  have e : a * y = y := congrArg Prod.snd (Sum.inl.inj t)
  exact n (mul_right_cancel (e.trans (one_mul _).symm))

theorem regular_first : FirstMove (regularTable G) (regular a) ↔ a ≠ 1 := by
  refine ⟨fun h e => h.2.1 ((congrArg regular e).trans regular_one),fun n =>
    ⟨regular_allowed _,fun e => n (regular_faithful (e.trans regular_one.symm)),?_⟩⟩
  intro F h d l
  obtain ⟨b,rfl,_⟩ := local_classification.mp
    ⟨h,l.trans (regular_support n).le⟩
  have t : b ≠ 1 := fun e => d ((congrArg regular e).trans regular_one)
  rw [regular_support n,regular_support t]

#print axioms mult_closed
#print axioms regular_faithful
#print axioms regular_one
#print axioms regular_mul
#print axioms regular_allowed
#print axioms local_classification
#print axioms regular_product
#print axioms regular_compatibility
#print axioms regular_support
#print axioms regular_first

end Statements.Experiments

end GaloisForLFunctions.HTGeometry.Distinctions
