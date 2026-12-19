import GaloisForLFunctions.HTGeometry.Distinctions.RecoveringAnImage

/-!
# What one closure says about individual readings

Declare x explained by A when each answer at x is
already present somewhere in A. A reading respects this
closure if it never supplies a new answer there. The
closure is also recoverable from a single anonymous
recording of sets.
-/

open scoped Classical
noncomputable section

namespace GaloisForLFunctions.HTGeometry.Distinctions

namespace Samples

open Statements.Tests Statements.Tests.Collections

variable {X Y Z I J W : Type*} {x y : X} {a b c d : Z}
  {i j : I} {F : I → X → Z} {f g : X → Z}

def hull (F : I → X → Z) (A : Set X) := {x | ∀ i, F i x ∈ reportSet (F i) A}

def recording (F : I → X → Z) (A : Set X) (i : I) := reportSet (F i) A

def unseen (r : Set X → W) (A : Set X) := {x | r (insert x A) = r A}

def Respects (L : Set X → Set X) (f : X → Y) := ∀ A, ∀ x ∈ L A, f x ∈ reportSet f A

def Preserves (L : Set X → Set X) (K : Set Y → Set Y) (p : X → Y) :=
  ∀ A, ∀ x ∈ L A, p x ∈ K (p '' A)

variable {A B : Set X} {L : Set X → Set X} {p : X → Y} {G : J → Y → Z}

theorem above (F : I → X → Z) (A : Set X) : A ⊆ hull F A :=
  fun _ h _ => ⟨_,h,rfl⟩

theorem hull_mono (F : I → X → Z) : Monotone (hull F) :=
  fun _ _ h _ l i => Set.image_mono h (l i)

theorem hull_flat (F : I → X → Z) (A : Set X) : hull F (hull F A) = hull F A := by
  refine Set.Subset.antisymm ?_ (above _ _)
  intro x l i
  obtain ⟨y,t,e⟩ := l i
  rw [← e]
  exact t i

theorem unseen_eq (F : I → X → Z) : unseen (recording F) = hull F := by
  funext A
  exact Set.ext fun _ => ⟨fun k i => add_item.mp (congrFun k i),
    fun m => funext fun i => add_item.mpr (m i)⟩

theorem inclusion :
    A ⊆ hull F B ↔ ∀ i, reportSet (F i) A ⊆ reportSet (F i) B := by
  refine ⟨fun h i => ?_,fun t _ l i => t i ⟨_,l,rfl⟩⟩
  rintro _ ⟨x,m,rfl⟩
  exact h m i

theorem same_record :
    recording F A = recording F B ↔ hull F A = hull F B := by
  have k {A B} (h : A ⊆ hull F B) : hull F A ⊆ hull F B :=
    (hull_mono F h).trans (hull_flat _ _).le
  refine ⟨fun e => Set.Subset.antisymm
    (k (inclusion.mpr fun i => (congrFun e i).le))
    (k (inclusion.mpr fun i => (congrFun e i).ge)),fun e => funext fun i => ?_⟩
  exact Set.Subset.antisymm (inclusion.mp ((above _ _).trans e.le) i)
    (inclusion.mp ((above _ _).trans e.ge) i)

theorem local_test : Respects (hull F) p ↔ Local F p := by
  refine ⟨fun t x => by_contra fun h => ?_,fun t A x m => ?_⟩
  · have k : x ∈ hull F {y | p x ≠ p y} := fun i =>
      add_item.mp (witness.mpr (not_exists.mp h i))
    obtain ⟨y,a,e⟩ := t _ _ k
    exact a e.symm
  obtain ⟨i,l⟩ := t x
  obtain ⟨y,t,e⟩ := m i
  exact ⟨y,t,(l y e.symm).symm⟩

theorem test_record :
    Respects (hull F) p ↔ ∀ A B, recording F A = recording F B → p '' A = p '' B := by
  rw [local_test,← on_sets]
  exact ⟨fun t A B e => t A B (congrFun e),fun t A B e => t A B (funext e)⟩

theorem preserves :
    Preserves L (hull G) p ↔ ∀ j, Respects L (G j ∘ p) := by
  constructor
  · intro h j A x m
    obtain ⟨_,⟨y,l,rfl⟩,e⟩ := h A x m j
    exact ⟨y,l,e⟩
  intro h A x m j
  obtain ⟨y,l,e⟩ := h j A x m
  exact ⟨p y,⟨_,l,rfl⟩,e⟩

theorem preserve_record :
    Preserves (hull F) (hull G) p ↔
    ∀ A B, recording F A = recording F B → recording G (p '' A) = recording G (p '' B) := by
  rw [preserves]
  simp only [test_record]
  have e (A) (j) : recording G (p '' A) j = (G j ∘ p) '' A := Set.image_image _ _ _
  exact ⟨fun h A B m => funext fun j => (e A j).trans ((h j A B m).trans (e B j).symm),
    fun h j A B m => (e A j).symm.trans ((congrFun (h A B m) j).trans (e B j))⟩

#print axioms above
#print axioms hull_mono
#print axioms hull_flat
#print axioms unseen_eq
#print axioms inclusion
#print axioms same_record
#print axioms local_test
#print axioms test_record
#print axioms preserves
#print axioms preserve_record

end Samples

end GaloisForLFunctions.HTGeometry.Distinctions
