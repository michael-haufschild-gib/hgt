import GaloisForLFunctions.HTGeometry.Distinctions.RecoveryFromDiagonals
import GaloisForLFunctions.HTGeometry.Distinctions.RecoveryOnSteps

/-!
# Recovering every elementary exchange

The least nonempty diagonals, the elementary losses and the
minimal predicates in the original table give the same objects.
The construction works in the presence of an atomless part.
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

open Elementary

/-- Minimality among the predicates that were given. -/
def First {X : Type*} (H : Set (Set X)) (D : Set X) :=
  D ∈ H ∧ ∀ E ∈ H, E ⊆ D → D ⊆ E

variable {P : Set (Item B)}

theorem first_reading (h : Ample B) :
    First (family B) P ↔ ∃ u, IsAtom u ∧ P = yes u := by
  constructor
  · rintro ⟨m,k⟩
    rw [← rows] at m
    obtain ⟨i,rfl⟩ := m
    have r : Small i.val := by
      refine ⟨wide.mpr i.property.1,fun x l => by_contra fun n => ?_⟩
      let j : Item B := ⟨_,wide.mp n,fun e => l.not_ge (le_top.trans e.ge)⟩
      exact l.not_ge ((row_subset i j).mp (k _ (row_mem j) ((row_subset j i).mpr l.le)))
    exact ⟨forget i.val,r.minimal,rfl⟩
  rintro ⟨u,a,rfl⟩
  refine ⟨?_,fun E m t => ?_⟩
  · obtain ⟨r,e,_⟩ := unique_region a
    have b := wide.mp (show forget r ≠ ⊥ by rw [e]; exact a.1)
    subst u
    have p : r ≠ ⊤ := by
      rintro rfl
      obtain ⟨i,w,n⟩ := h
      exact (wide.mpr w) ((minimal_small a).2 _ (lt_top_iff_ne_top.mpr n))
    exact (visible h).mpr ⟨⟨_,rfl⟩,a.1,fun g => p (b.identity h.wide_top g)⟩
  rw [← rows] at m
  obtain ⟨i,rfl⟩ := m
  have g := (Readings.minimal h).mp a
  have e := g.2 (forget i.val) t (mt (all_false h).mp (wide.mpr i.property.1))
  exact (congrArg yes e).ge

def stepAssignment (a : Step B) := assign (elementary_binary a.property).orderIso

theorem step_acts (a : Step B) : Acts (stepAssignment a) a.val :=
  ⟨elementary_binary a.property,rfl⟩

theorem step_primitive (h : Ample B) (a : Step B) : Primitive (stepAssignment a) :=
  (elementary h).mpr ⟨_,a.property,step_acts a⟩

theorem step_diagonal (h : Ample B) (a : Step B) :
    diagonal (stepAssignment a) = yes a.val :=
  (step_acts a).elementary h a.property

theorem step_unique (a : Step B) (k : Acts t a.val) : t = stepAssignment a := by
  obtain ⟨b,e⟩ := k
  exact e

def steps (h : Ample B) : Step B ≃ {t : Item B ≃ family B // Primitive t} :=
  Equiv.ofBijective (fun a => ⟨_,step_primitive h a⟩)
    ⟨by
      intro a b e
      have l : stepAssignment a = stepAssignment b := congrArg Subtype.val e
      exact Subtype.ext ((step_acts a).unique h (l.symm ▸ step_acts b)),by
      rintro ⟨s,k⟩
      obtain ⟨u,a,m⟩ := (elementary h).mp k
      exact ⟨⟨u,a⟩,Subtype.ext (step_unique ⟨u,a⟩ m).symm⟩⟩

theorem first_diagonal (h : Ample B) :
    First (family B) P ↔ ∃! t : Item B ≃ family B, Primitive t ∧ diagonal t = P := by
  rw [first_reading h]
  constructor
  · rintro ⟨u,a,rfl⟩
    let z : Step B := ⟨u,a⟩
    refine ⟨_,⟨step_primitive h z,step_diagonal h z⟩,?_⟩
    rintro s ⟨k,r⟩
    obtain ⟨v,b,m⟩ := (elementary h).mp k
    have g := Readings.injective h ((m.elementary h b).symm.trans r)
    subst v
    exact step_unique z m
  rintro ⟨s,⟨k,rfl⟩,_⟩
  obtain ⟨u,a,m⟩ := (elementary h).mp k
  exact ⟨_,a,m.elementary h a⟩

#print axioms first_reading
#print axioms step_diagonal
#print axioms steps
#print axioms first_diagonal

end Incidence

end Readings

end Statements

end GaloisForLFunctions.HTGeometry.Distinctions
