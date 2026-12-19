import GaloisForLFunctions.HTGeometry.Distinctions.AllPredicateMaps
import GaloisForLFunctions.HTGeometry.Distinctions.ForcedLocalMotion

/-!
# Comparing changes with no designated locality

A motion can be compared by the items it moves or the
predicates whose answers change. Inclusion gives the same
comparison, even though these are originally different sets.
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

def moved (φ : X → X) := {x | φ x ≠ x}

def changed (H : Set (Set X)) (φ : X → X) := {D ∈ H | φ ⁻¹' D ≠ D}

def FirstMove (H : Set (Set X)) (φ : X → X) :=
  Admissible H φ ∧ φ ≠ id ∧
    ∀ ψ, Admissible H ψ → ψ ≠ id → moved ψ ⊆ moved φ → moved φ ⊆ moved ψ

theorem fewer : moved φ ⊆ moved ψ ↔ ∀ x, ψ x = x → φ x = x :=
  ⟨fun t x k => by_contra fun n => t (show x ∈ moved φ from n) k,
   fun t x n k => n (t x k)⟩

theorem rename_ok (l : B ≃o B) : Admissible (family B) (rename l) :=
  (dual_rename l).preserves

theorem realize (h : Ample B) (m : Admissible (family B) σ) :
    ∃ l : B ≃o B, σ = rename l := by
  obtain ⟨l,p,_⟩ := (restore_function h).mp
    (show Preserves (family B) (family B) σ from m)
  exact ⟨_,funext fun i => Subtype.ext (p i).symm⟩

theorem change_at (m : Admissible (family B) σ) (i : Item B) :
    row i ∈ changed (family B) σ ↔ i ∈ moved σ := by
  obtain ⟨l,rfl⟩ := realize ⟨_,i.property⟩ m
  have t : rename l ⁻¹' row i = row (rename l.symm i) :=
    Set.ext fun j => dual_rename l j i
  change (_ ∧ _ ≠ _) ↔ _ ≠ _
  rw [and_iff_right (row_mem i),t,Ne,Ne,unique_row.eq_iff,Subtype.ext_iff,Subtype.ext_iff]
  change (¬ l.symm i.val = i.val) ↔ ¬l i.val = i.val
  rw [l.symm_apply_eq,eq_comm]

theorem either_test (a : Admissible (family B) σ) (b : Admissible (family B) τ) :
    moved σ ⊆ moved τ ↔ changed (family B) σ ⊆ changed (family B) τ := by
  constructor
  · intro t D r
    have k := r.1
    rw [← rows] at k
    obtain ⟨i,rfl⟩ := k
    exact (change_at b i).mpr (t ((change_at a i).mp r))
  exact fun k i t => (change_at b i).mp (k ((change_at a i).mpr t))

theorem comparison (h : Ample B) :
    moved (rename f₁) ⊆ moved (rename f₂) ↔ ∀ x, f₂ x = x → f₁ x = x := by
  rw [fewer]
  refine ⟨fun k => ?_,fun t i e => Subtype.ext (t _ (congrArg Subtype.val e))⟩
  have p (x : B) (w : Wide x) (r : f₂ x = x) : f₁ x = x := by
    by_cases t : x = ⊤
    · rw [t,f₁.map_top]
    exact congrArg Subtype.val (k ⟨x,w,t⟩ (Subtype.ext r))
  intro x e
  by_cases n : x = ⊥
  · rw [n,f₁.map_bot]
  by_cases a : IsAtom x
  · have r := p _ (h.other a) (by rw [map_not,e])
    rwa [map_not,compl_inj_iff] at r
  exact p x ⟨n,a⟩ e

theorem renamed_identity (h : Ample B) : (rename l : Item B → Item B) = id ↔
    ∀ x, l x = x := by
  constructor
  · intro e x
    have p := unique (e := Equiv.refl (Item B)) h (f := l) (g := OrderIso.refl B)
      (fun i => congrArg Subtype.val (congrFun e i)) (fun _ => rfl)
    exact congrArg (fun u : B ≃o B => u x) p
  exact fun k => funext fun i => Subtype.ext (k _)

theorem trivial (h : Ample B) (a : u.Binary) :
    (rename a.orderIso : Item B → Item B) = id ↔ u = ⊥ := by
  rw [renamed_identity h,exact_iff]
  exact forall_congr' fun _ => stationary

theorem binary_comparison (h : Ample B) (a : u.Binary) (b : v.Binary) :
    moved (rename a.orderIso) ⊆ moved (rename b.orderIso) ↔ u ≤ v := by
  rw [comparison h,weaker]
  simp only [Binary.acts,stationary]

#print axioms fewer
#print axioms realize
#print axioms change_at
#print axioms either_test
#print axioms comparison
#print axioms renamed_identity
#print axioms trivial
#print axioms binary_comparison

end Changes

end Incidence

end Readings

end Statements

end GaloisForLFunctions.HTGeometry.Distinctions
