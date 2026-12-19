import GaloisForLFunctions.HTGeometry.Distinctions.CommutingAssignments

/-!
# Changes tested only by unary predicates

An arbitrary function acts by pulling predicates back. The
only locality requirement is that tests constant on a given
predicate retain their answers. No inverse is provided.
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

namespace Changes

variable {X : Type*} {H : Set (Set X)} {P D : Set X} {φ ψ : X → X}

variable {A : Set (Item B)} {σ τ : Item B → Item B}

def ConstantOn (P D : Set X) := P ⊆ D ∨ Disjoint P D

def Admissible (H : Set (Set X)) (φ : X → X) := ∀ D ∈ H, φ ⁻¹' D ∈ H

def Local (H : Set (Set X)) (P : Set X) (φ : X → X) :=
  Admissible H φ ∧ ∀ D ∈ H, ConstantOn P D → φ ⁻¹' D = D

theorem idle (H : Set (Set X)) (P : Set X) : Local H P id :=
  ⟨fun _ h => h,fun _ _ _ => rfl⟩

theorem Local.comp (a : Local H P φ) (b : Local H P ψ) : Local H P (φ ∘ ψ) :=
  ⟨fun _ h => b.1 _ (a.1 _ h),fun D h k => by rw [Set.preimage_comp,a.2 D h k,b.2 D h k]⟩

theorem Local.inside (a : Local H P φ) (p : P ∈ H) {x : X} (t : x ∈ P) : φ x ∈ P := by
  change x ∈ φ ⁻¹' P
  rw [a.2 _ p (.inl le_rfl)]
  exact t

theorem constant_pair {x y : X} : ConstantOn {x,y} D ↔ (x ∈ D ↔ y ∈ D) := by
  unfold ConstantOn
  rw [Set.pair_subset_iff,Set.disjoint_left]
  constructor
  · rintro (k|k)
    · exact iff_of_true k.1 k.2
    exact iff_of_false (k (.inl rfl)) (k (.inr rfl))
  intro k
  by_cases a : x ∈ D
  · exact .inl ⟨a,k.mp a⟩
  right
  rintro z (rfl|rfl)
  · exact a
  exact mt k.mpr a

theorem constant (h : Ample B) (a : IsAtom u) :
    ConstantOn (yes u) (row i) ↔ u.Keeps i.val := by
  obtain ⟨x,y,p,q,n,rfl⟩ := Loss.minimal.mp a
  rw [reading_pair h p q n,constant_pair,missing_member,missing_member,pair_keeps p q]

theorem Admissible.represent (m : Admissible (family B) σ) (i : Item B) :
    ∃ j, σ ⁻¹' row i = row j := by
  have t := m _ (row_mem i)
  rw [← rows] at t
  obtain ⟨j,r⟩ := t
  exact ⟨j,r.symm⟩

def pull (m : Admissible (family B) σ) (i : Item B) := (m.represent i).choose

theorem preimage (m : Admissible (family B) σ) (i : Item B) :
    σ ⁻¹' row i = row (pull m i) := (m.represent i).choose_spec

theorem inside_pull (m : Admissible (family B) σ) : σ i ∈ row j ↔ i ∈ row (pull m j) := by
  rw [← preimage]
  rfl

theorem increasing (m : Admissible (family B) σ) : Monotone (pull m) := by
  intro x y l
  rw [← row_subset,← preimage,← preimage]
  exact Set.preimage_mono ((row_subset x y).mpr l)

theorem Local.fixed (m : Local (family B) (yes u) σ) (a : IsAtom u) (k : u.Keeps i.val) :
    pull m.1 i = i := by
  apply unique_row
  rw [← preimage]
  exact m.2 _ (row_mem i) ((constant ⟨_,i.property⟩ a).mpr k)

theorem identity_of_pull (m : Admissible (family B) σ) (a : ∀ i, pull m i = i) :
    σ = id := by
  funext i
  apply unique_row
  ext j
  rw [transpose,inside_pull m,a,transpose]
  rfl

#print axioms Local.comp
#print axioms Local.inside
#print axioms constant
#print axioms Admissible.represent
#print axioms increasing
#print axioms Local.fixed
#print axioms identity_of_pull

end Changes

end Incidence

end Readings

end Statements

end GaloisForLFunctions.HTGeometry.Distinctions
