import GaloisForLFunctions.HTGeometry.Distinctions.LeastRegions

/-!
# Recognition of individual blocks and of truth classes

Given an arbitrary collection of statements, test its freely
replaceable regions. A block is the preimage of its greatest
member under the least-bound operation. At truth this becomes
the requirement to meet every nonzero free region.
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

def Realized (D : Set B) (m : B) := ∃ u : Loss B, u.Keeps m ∧ D = fiber u m

def Fits (D : Set B) (m : B) :=
  Free D m ∧ ∀ x, x ∈ D ↔ Least (Free D) x m

theorem recognition : Realized D m ↔ Bounds (Free D) ∧ Fits D m := by
  constructor
  · rintro ⟨u,k,rfl⟩
    have g : Free (fiber u m) = (u.restrict m).Keeps :=
      funext fun _ => propext (local_free k)
    refine ⟨g.symm ▸ bound_of_kept _,(freedom k).mpr (by rw [inf_idem]; exact k),fun x => ?_⟩
    rw [g,← local_fiber k,mem]
    exact ⟨fun l => by have j := least_kept (u.restrict m) x; rwa [l] at j,Least.image⟩
  rintro ⟨b,f,k⟩
  obtain ⟨u,a,_⟩ := (presentation D).mpr b
  refine ⟨u,a.symm ▸ f,Set.ext fun x => ?_⟩
  rw [k,← a,mem]
  exact ⟨Least.image,fun l => l ▸ least_kept _ _⟩

theorem finite_test [Finite B] : Realized D m ↔ Fits D m :=
  recognition.trans (and_iff_right (free_bounds D))

def Hits (D : Set B) (x : B) :=
  ∀ r, Free D r → r ≠ ⊥ → ¬Disjoint x r

theorem touches : Least (Free D) x ⊤ ↔ Hits D x := by
  constructor
  · intro h r t n d
    exact n (compl_eq_top.mp (top_unique (h.2 ⟨t.neg,d.le_compl_right⟩)))
  intro h
  refine ⟨⟨free_top _,le_top⟩,?_⟩
  rintro r ⟨t,l⟩
  have e : rᶜ = ⊥ := by_contra fun n => h _ t.neg n
    (Disjoint.mono l le_rfl disjoint_compl_right)
  exact (compl_eq_bot.mp e).ge

theorem truth_class : (∃! u : Loss B, D = full u) ↔
    Bounds (Free D) ∧ D = {x | Hits D x} := by
  have t : (∃! u : Loss B, D = full u) ↔ Realized D ⊤ := by
    refine ⟨?_,?_⟩
    · rintro ⟨u,k,_⟩
      exact ⟨u,u.keeps_top,k⟩
    rintro ⟨u,_,k⟩
    have j : D = full u := k
    exact ⟨u,j,fun v l => faithful (l.symm.trans j)⟩
  rw [t,recognition,Fits,and_iff_right (free_top D)]
  exact and_congr_right fun _ => ⟨fun h => Set.ext fun _ => (h _).trans touches,
    fun h x => (show x ∈ D ↔ x ∈ {y | Hits D y} by rw [← h]).trans touches.symm⟩

theorem finite_truth [Finite B] : (∃! u : Loss B, D = full u) ↔ D = {x | Hits D x} :=
  truth_class.trans (and_iff_right (free_bounds D))

#print axioms recognition
#print axioms finite_test
#print axioms touches
#print axioms truth_class
#print axioms finite_truth

end Feasible

end Statements

end GaloisForLFunctions.HTGeometry.Distinctions
