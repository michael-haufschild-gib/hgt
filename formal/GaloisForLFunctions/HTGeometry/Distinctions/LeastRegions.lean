import GaloisForLFunctions.HTGeometry.Distinctions.SingleBlock
import Mathlib.Data.Fintype.Card

/-!
# Which families of regions come from observations?

Test a family of regions directly. Negation must preserve it,
and each input must have a least containing region in it. On a
finite algebra closure under intersection, top and complement
suffices. This applies to the freely replaceable parts of every
family of statements.
-/

open scoped Classical
noncomputable section

namespace GaloisForLFunctions.HTGeometry.Distinctions

namespace Statements

open Loss

variable {B : Type*} [BooleanAlgebra B] {x y z b c d r s : B} {u v w : Loss B}

variable {C : Type*} [BooleanAlgebra C]

namespace Feasible

variable {D E : Set B} {a p q m : B}

variable {P Q : B → Prop}

def Least (P : B → Prop) (x m : B) :=
  IsLeast {r : B | P r ∧ x ≤ r} m

def Bounds (P : B → Prop) := ∀ x, ∃ r, Least P x r

theorem least_kept (u : Loss B) (x : B) : Least u.Keeps x (u.may x) :=
  ⟨⟨u.keeps_may x,u.above x⟩,fun _ a => a.1.le.mpr a.2⟩

theorem Least.image (a : Least u.Keeps x m) : u.may x = m :=
  IsLeast.unique (least_kept _ _) a

theorem bound_of_kept (u : Loss B) : Bounds u.Keeps := fun _ => ⟨_,least_kept _ _⟩

def operator (h : Bounds P) (x : B) := Classical.choose (h x)

theorem least (h : Bounds P) (x : B) : Least P x (operator h x) :=
  Classical.choose_spec (h x)

theorem fixes (h : Bounds P) : operator h x = x ↔ P x :=
  ⟨fun e => e ▸ (least h x).1.1,fun t =>
    le_antisymm ((least h x).2 ⟨t,le_rfl⟩) (least h x).1.2⟩

theorem admissible (h : Bounds P) (c : ∀ x, P x → P xᶜ) : Language (operator h) := by
  refine ⟨fun x => (least h x).1.2,?_,fun x => (fixes h).mpr (least h x).1.1,?_⟩
  · exact fun x y l => (least h x).2 ⟨(least h y).1.1,l.trans (least h y).1.2⟩
  exact fun x t => (fixes h).mpr (c x ((fixes h).mp t))

theorem keeps_injective : Function.Injective (Loss.Keeps (B := B)) :=
  fun _ _ e => le_antisymm (weaker.mpr (by rw [e]; exact fun _ t => t))
    (weaker.mpr (by rw [e]; exact fun _ t => t))

theorem languages : (∃! u : Loss B, u.Keeps = P) ↔ Bounds P ∧ ∀ x, P x → P xᶜ := by
  constructor
  · rintro ⟨u,rfl,_⟩
    exact ⟨bound_of_kept u,fun _ t => t.neg⟩
  rintro ⟨h,c⟩
  let v : Loss B := ⟨operator h,admissible h c⟩
  have t : v.Keeps = P := funext fun _ => propext (fixes h)
  exact ⟨v,t,fun _ b => keeps_injective (b.trans t.symm)⟩

theorem finite_bounds [Finite B] (a : P ⊤) (c : ∀ x y, P x → P y → P (x ⊓ y)) :
    Bounds P := by
  intro x
  obtain ⟨m,⟨t,l⟩,g⟩ := wellFounded_lt.has_min {m : B | P m ∧ x ≤ m} ⟨⊤,a,le_top⟩
  refine ⟨m,⟨t,l⟩,?_⟩
  rintro y ⟨r,b⟩
  exact by_contra fun n => g _ ⟨c _ _ t r,le_inf l b⟩ (inf_lt_left.mpr n)

theorem free_bounds [Finite B] (D : Set B) : Bounds (Free D) :=
  finite_bounds (free_top D) fun _ _ => Free.meet

theorem presentation (D : Set B) :
    (∃! u : Loss B, u.Keeps = Free D) ↔ Bounds (Free D) :=
  languages.trans (and_iff_left (fun _ => Free.neg))

theorem finite_presentation [Finite B] (D : Set B) :
    ∃! u : Loss B, u.Keeps = Free D :=
  (presentation D).mpr (free_bounds D)

#print axioms least_kept
#print axioms admissible
#print axioms keeps_injective
#print axioms languages
#print axioms finite_bounds
#print axioms presentation
#print axioms finite_presentation

end Feasible

end Statements

end GaloisForLFunctions.HTGeometry.Distinctions
