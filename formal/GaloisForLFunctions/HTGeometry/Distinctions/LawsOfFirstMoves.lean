import GaloisForLFunctions.HTGeometry.Distinctions.FirstChangesBelow
import GaloisForLFunctions.HTGeometry.Distinctions.ProductFromRecovery

/-!
# Reconstruction of the law of elementary changes

A successive answer operation, when it exists, is unique by
separation. It always exists in a regional table. For first
changes the two possible orderings agree precisely for equal
or disjoint maximal remnants.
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

/-- Describe the outcome using only the answers to the original tests. -/
def After (H : Set (Set X)) (φ ψ χ : X → X) :=
  ∀ D ∈ H, χ ⁻¹' D = ψ ⁻¹' (φ ⁻¹' D)

theorem sequential {χ : Item B → Item B} :
    After (family B) σ τ χ ↔ χ = σ ∘ τ := by
  refine ⟨fun k => ?_,by rintro rfl _ _; rfl⟩
  funext i
  apply unique_row
  ext j
  rw [transpose,transpose j ((σ ∘ τ) i)]
  exact Set.ext_iff.mp (k (row j) (row_mem j)) i

theorem unique_law (a : Admissible (family B) σ) (b : Admissible (family B) τ) :
    ∃! χ, Admissible (family B) χ ∧ After (family B) σ τ χ :=
  ⟨σ ∘ τ,⟨fun _ k => b _ (a _ k),sequential.mpr rfl⟩,fun _ t => sequential.mp t.2⟩

open Elementary

def motion (a : Step B) : Item B → Item B := perm (stepAssignment a)

theorem motion_eq (a : Step B) :
    motion a = rename (elementary_binary a.property).orderIso := by
  rw [motion,stepAssignment,perm_assign]

theorem motion_first (h : Ample B) (a : Step B) : FirstMove (family B) (motion a) :=
  (first_move h).mpr ⟨a.val,elementary_binary a.property,a.property,motion_eq a⟩

theorem motion_ends (a : Step B) : ends (family B) (motion a) = yes a.val := by
  rw [motion_eq,ends_eq a.property]

theorem motion_injective (h : Ample B) : Function.Injective (motion (B := B)) := by
  intro a b e
  exact Subtype.ext (Readings.injective h (by rw [← motion_ends,← motion_ends,e]))

theorem FirstMove.present (m : FirstMove (family B) σ) : ∃! a, σ = motion a := by
  have h := ample_of_move m.2.1
  obtain ⟨u,b,p,rfl⟩ := (first_move h).mp m
  let a : Step B := ⟨u,p⟩
  exact ⟨a,(motion_eq a).symm,fun v e => motion_injective h (e.symm.trans (motion_eq a).symm)⟩

theorem motions_commute (a b : Step B) (h : Ample B) :
    Function.Commute (motion a) (motion b) ↔
      motion a = motion b ∨ Disjoint (ends (family B) (motion a)) (ends (family B) (motion b)) := by
  rw [motion_ends,motion_ends,(motion_injective h).eq_iff]
  have k : Function.Injective (stepAssignment (B := B)) :=
    fun _ _ n => motion_injective h (congrArg (fun t => (perm t : Item B → Item B)) n)
  rw [← k.eq_iff,← step_diagonal h,← step_diagonal h]
  exact commute_iff (step_primitive h a) (step_primitive h b)

theorem compatible (m : FirstMove (family B) σ) (n : FirstMove (family B) τ) :
    Function.Commute σ τ ↔ σ = τ ∨ Disjoint (ends (family B) σ) (ends (family B) τ) := by
  have h := ample_of_move m.2.1
  obtain ⟨a,rfl,_⟩ := m.present
  obtain ⟨b,rfl,_⟩ := n.present
  exact motions_commute a b h

theorem order_free (m : FirstMove (family B) σ) (n : FirstMove (family B) τ) (d : σ ≠ τ) :
    (∃ χ, After (family B) σ τ χ ∧ After (family B) τ σ χ) ↔
      Disjoint (ends (family B) σ) (ends (family B) τ) := by
  rw [← (compatible m n).trans (or_iff_right d)]
  constructor
  · rintro ⟨χ,p,q⟩ i
    exact congrFun ((sequential.mp p).symm.trans (sequential.mp q)) i
  exact fun k => ⟨σ ∘ τ,sequential.mpr rfl,sequential.mpr (funext k)⟩

#print axioms sequential
#print axioms unique_law
#print axioms motion_first
#print axioms motion_injective
#print axioms FirstMove.present
#print axioms compatible
#print axioms order_free

end Changes

end Incidence

end Readings

end Statements

end GaloisForLFunctions.HTGeometry.Distinctions
