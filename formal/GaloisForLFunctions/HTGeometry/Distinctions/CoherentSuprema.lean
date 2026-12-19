import GaloisForLFunctions.HTGeometry.Distinctions.CompatibilityOfPartialAssignments

/-!
# Coherence and pointwise suprema

Coherence of a family is a condition on every two of its
members, including repetitions. If every collection of upper
answers has a least bound, those bounds already form a loss.
-/

open scoped Classical
noncomputable section

namespace GaloisForLFunctions.HTGeometry.Distinctions

namespace Statements

open Loss

variable {B : Type*} [BooleanAlgebra B] {x y z b c d r s : B} {u v w : Loss B}

variable {C : Type*} [BooleanAlgebra C]

namespace Readings

open Feasible

variable {S T : Set (Loss B)} {F : Set (Loss C)} {a p q m : B}

variable {i j k : Item B} {e : Item B ≃ Item C} {f : B ≃o C}

namespace Incidence

variable {g : Equiv.Perm (Item B)} {l : B ≃o B} {t : Item B ≃ family B}

variable {f₁ f₂ : B ≃o B} {t' : Item B ≃ family B}

namespace Unions

variable {f : B → B}

def Coherent (S : Set (Loss B)) := ∀ u ∈ S, ∀ v ∈ S, Cross u v

def Hull (S : Set (Loss B)) (f : B → B) :=
  ∀ x y, f x ≤ y ↔ x ≤ y ∧ ∀ u ∈ S, u.may x ≤ y

theorem Coherent.binary (k : Coherent S) (m : u ∈ S) : u.Binary :=
  Loss.binary.mp (monotone_two.mpr (k u m u m))

theorem Hull.extensive (h : Hull S f) (x : B) : x ≤ f x := ((h x _).mp le_rfl).1

theorem Hull.upper (h : Hull S f) (m : u ∈ S) (x : B) : u.may x ≤ f x :=
  ((h x _).mp le_rfl).2 u m

theorem Hull.monotone (h : Hull S f) : Monotone f := fun _ _ t =>
  (h _ _).mpr ⟨t.trans (h.extensive _),fun u m => (u.mono t).trans (h.upper m _)⟩

theorem Hull.fixed (h : Hull S f) : f x = x ↔ ∀ u ∈ S, u.Keeps x := by
  refine ⟨fun p u m => Loss.fixed.mpr ((h.upper m _).trans p.le),fun k =>
    le_antisymm ((h x _).mpr ⟨le_rfl,fun u m => (k u m).eq.le⟩) (h.extensive _)⟩

theorem Hull.idempotent (h : Hull S f) (k : Coherent S) (x : B) : f (f x) = f x := by
  apply h.fixed.mpr
  intro u m
  apply Loss.fixed.mpr
  rw [adjoint,h]
  refine ⟨(u.adjoint _ _).mp (h.upper m x),fun v n => (u.adjoint _ _).mp ?_⟩
  rw [(k u m v n).both]
  exact sup_le (h.upper m x) (h.upper n x)

def Hull.loss (h : Hull S f) (k : Coherent S) : Loss B :=
  ⟨f,h.extensive,h.monotone,h.idempotent k,fun _ l => h.fixed.mpr fun u m =>
    (h.fixed.mp l u m).neg⟩

theorem Hull.inf (h : Hull S f) :
    f x ⊓ y ≤ z ↔ x ⊓ y ≤ z ∧ ∀ u ∈ S, u.may x ⊓ y ≤ z := by
  have g (w : B) : w ⊓ y ≤ z ↔ w ≤ yᶜ ⊔ z := by
    rw [with_alternative,compl_compl]
  simp only [g,h x]

theorem Hull.binary (h : Hull S f) (k : Coherent S) : (h.loss k).Binary := by
  rw [← Loss.binary,monotone_two]
  intro x y d
  change f x ⊓ f y ≤ x ⊔ y
  rw [h.inf]
  refine ⟨le_sup_of_le_left inf_le_left,fun u m => ?_⟩
  rw [inf_comm,h.inf]
  exact ⟨le_sup_of_le_right inf_le_left,fun v n => by rw [inf_comm]; exact k u m v n x y d⟩

theorem Hull.least (h : Hull S f) (k : Coherent S) : IsLUB S (h.loss k) := by
  refine ⟨fun u m => order.mpr (h.upper m),fun v m => order.mpr fun x => ?_⟩
  exact (h x _).mpr ⟨v.above x,fun u a => order.mp (m a) x⟩

#print axioms Coherent.binary
#print axioms Hull.fixed
#print axioms Hull.idempotent
#print axioms Hull.loss
#print axioms Hull.binary
#print axioms Hull.least

end Unions

end Incidence

end Readings

end Statements

end GaloisForLFunctions.HTGeometry.Distinctions
