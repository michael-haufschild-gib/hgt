import GaloisForLFunctions.HTGeometry.Distinctions.LawsOfFirstMoves

/-!
# The motion specified by the collective test

The only required data are maximal profiles moved in common.
On first changes the resulting triple rule computes conjugation.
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

variable {Y : Type*} {K : Set (Set Y)} {α : Item B → Item C} {β : Item C → Item B}

open Elementary

variable {a₁ a₂ a₃ : Step B} {χ : Item B → Item B}

def Joint (H : Set (Set X)) (A : Set (X → X)) :=
  ¬ ∃ x, ∀ f ∈ A, x ∈ ends H f

theorem joint (h : Ample B) (S : Set (Step B)) :
    Joint (family B) (motion '' S) ↔ Adequate S := by
  rw [← family_test h,Joint,Clear]
  apply not_congr
  refine exists_congr fun i => ⟨?_,?_⟩
  · rintro r _ ⟨a,k,rfl⟩
    rw [step_diagonal h,← motion_ends]
    exact r _ ⟨_,k,rfl⟩
  rintro r _ ⟨a,k,rfl⟩
  rw [motion_ends,← step_diagonal h]
  exact r _ ⟨_,k,rfl⟩

theorem joint_two (h : Ample B) :
    Joint (family B) {motion a₁, motion a₂} ↔ Adequate {a₁,a₂} := by
  simpa only [Set.image_pair] using joint h {a₁,a₂}

theorem joint_three (h : Ample B) :
    Joint (family B) {motion a₁, motion a₂, motion a₃} ↔ Adequate {a₁,a₂,a₃} := by
  simpa only [Set.image_insert_eq,Set.image_singleton] using joint h {a₁,a₂,a₃}

def Third (H : Set (Set X)) (φ ψ ξ : X → X) :=
  if φ = ψ ∨ Joint H {φ,ψ} then ξ = ψ
  else Joint H {φ,ψ,ξ} ∧ ¬Joint H {φ,ξ} ∧ ¬Joint H {ψ,ξ}

theorem third (h : Ample B) :
    Third (family B) (motion a₁) (motion a₂) (motion a₃) ↔ Result a₁ a₂ a₃ := by
  simp only [Third,Result,(motion_injective h).eq_iff,joint_two h,joint_three h]

theorem acts (a : Step B) (i : Item B) : (motion a i).val = a.val.turn i.val :=
  ((step_acts a).on_item i).symm

theorem transported (a b : Step B) :
    motion (reflect a b) = motion a ∘ motion b ∘ motion a := by
  funext i
  apply Subtype.ext
  rw [Function.comp_apply,Function.comp_apply,acts,acts,acts,acts,conjugate]

theorem result (p : FirstMove (family B) σ) (q : FirstMove (family B) τ)
    (r : FirstMove (family B) χ) :
    Third (family B) σ τ χ ↔ χ = σ ∘ τ ∘ σ := by
  have h := ample_of_move p.2.1
  obtain ⟨a,rfl,_⟩ := p.present
  obtain ⟨b,rfl,_⟩ := q.present
  obtain ⟨c,rfl,_⟩ := r.present
  rw [third h,result_iff,← transported,(motion_injective h).eq_iff]

theorem closed (p : FirstMove (family B) σ) (q : FirstMove (family B) τ) :
    FirstMove (family B) (σ ∘ τ ∘ σ) := by
  have h := ample_of_move p.2.1
  obtain ⟨a,rfl,_⟩ := p.present
  obtain ⟨b,rfl,_⟩ := q.present
  rw [← transported]
  exact motion_first h _

theorem forced_third (p : FirstMove (family B) σ) (q : FirstMove (family B) τ) :
    ∃! χ, FirstMove (family B) χ ∧ Third (family B) σ τ χ :=
  ⟨_,⟨closed p q,(result p q (closed p q)).mpr rfl⟩,fun _ r => (result p q r.1).mp r.2⟩

#print axioms joint
#print axioms third
#print axioms transported
#print axioms result
#print axioms closed
#print axioms forced_third

end Changes

end Incidence

end Readings

end Statements

end GaloisForLFunctions.HTGeometry.Distinctions
