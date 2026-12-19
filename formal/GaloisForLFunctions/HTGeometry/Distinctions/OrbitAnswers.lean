import GaloisForLFunctions.HTGeometry.Distinctions.ReversedAnswers

/-!
# Assembling the answers across all orbits

On each orbit choose one base state. A consistent reversal set
prescribes all answers from any one answer on each orbit. Different
routes to a point differ by a loop so give the same answer.
-/

open scoped Classical
noncomputable section

namespace GaloisForLFunctions.HTGeometry.Distinctions

namespace Dynamics

open Records Laws Contrast Observations

variable {X I : Type*} {F : I → X → X} {A B D E : Set I} {i j : I}
  {f g : X → X} {P Q : Set X} {x y z : X}

def orbit (F : I → X → X) (A : Set I) (x : X) := {y | ∃ D ∈ parts A, move F D x = y}

def orbits (F : I → X → X) (A : Set I) := Set.range (orbit F A)

def region (F : I → X → X) (A : Set I) (x : X) : orbits F A := ⟨_,x,rfl⟩

def origin (u : orbits F A) := u.property.choose

theorem region_origin (u : orbits F A) : region F A (origin u) = u :=
  Subtype.ext u.property.choose_spec

theorem self (F : I → X → X) (A : Set I) (x : X) : x ∈ orbit F A x :=
  ⟨∅,(parts_linear _).1,by rw [move_zero]; rfl⟩

theorem from_origin (F : I → X → X) (A : Set I) (x : X) :
    ∃ D ∈ parts A, move F D (origin (region F A x)) = x := by
  change x ∈ orbit F A (origin (region F A x))
  have t : orbit F A (origin (region F A x)) = orbit F A x :=
    congrArg Subtype.val (region_origin (region F A x))
  rw [t]; exact self _ _ _

def address (F : I → X → X) (A : Set I) (x : X) := (from_origin F A x).choose

theorem address_spec (F : I → X → X) (A : Set I) (x : X) :
    address F A x ∈ parts A ∧ move F (address F A x) (origin (region F A x)) = x :=
  (from_origin F A x).choose_spec

theorem CommutingInvolutions.within (h : CommutingInvolutions F A)
    (d : D ∈ parts A) (x : X) : region F A (move F D x) = region F A x := by
  apply Subtype.ext
  ext y
  change y ∈ orbit F A (move F D x) ↔ y ∈ orbit F A x
  constructor
  · rintro ⟨E,e,rfl⟩
    exact ⟨_,(parts_linear _).2 e d,by rw [h.combine e d]; rfl⟩
  rintro ⟨E,e,rfl⟩
  exact ⟨_,(parts_linear _).2 e d,by rw [h.combine e d,Function.comp_apply,h.square d]⟩

theorem CommutingInvolutions.same_region (h : CommutingInvolutions F A) :
    y ∈ orbit F A x ↔ region F A y = region F A x := by
  constructor
  · rintro ⟨D,d,rfl⟩
    exact h.within d x
  intro t
  have e : orbit F A y = orbit F A x := congrArg Subtype.val t
  rw [← e]; exact self _ _ _

def assign (F : I → X → X) (A S : Set I) (U : Set (orbits F A)) :=
  {x | address F A x ∈ vanishes S ↔ region F A x ∈ U}

variable {S : Set I} {U : Set (orbits F A)}

theorem route (h : CommutingInvolutions F A) (s : S ∈ allowed F A)
    (d : D ∈ parts A) (x : X) :
    (address F A (move F D x) ∈ vanishes S ↔ address F A x ∈ vanishes S) ↔
      D ∈ vanishes S := by
  obtain ⟨a,k⟩ := address_spec F A x
  obtain ⟨b,l⟩ := address_spec F A (move F D x)
  rw [h.within d] at l
  have w : move F (address F A (move F D x)) (origin (region F A x)) =
      move F (toggle D (address F A x)) (origin (region F A x)) := by
    rw [h.combine d a,Function.comp_apply,k,l]
  have r := (h.equal b ((parts_linear _).2 d a) _).mp w
  have u := s.2 (show _ ∈ localLoops F A from ⟨r.1,_,r.2⟩)
  rw [mask_sum _ b.1 (toggle_finite d.1 a.1),mask_sum _ d.1 a.1] at u
  tauto

theorem assign_move (h : CommutingInvolutions F A) (s : S ∈ allowed F A)
    (U : Set (orbits F A)) (d : D ∈ parts A) (x : X) :
    (move F D x ∈ assign F A S U ↔ x ∈ assign F A S U) ↔ D ∈ vanishes S := by
  simp only [assign,Set.mem_setOf_eq,h.within d]
  have k := route h s d x
  tauto

theorem assign_predicts (h : CommutingInvolutions F A) (s : S ∈ allowed F A)
    (U : Set (orbits F A)) : assign F A S U ∈ questions F A := by
  intro i a
  refine ⟨fun t => (t ↔ i ∉ S),fun x => ?_⟩
  have m := assign_move h s U (part_one a) x
  rw [move_one,mask_one] at m
  exact iff_assoc.mp m

#print axioms region_origin
#print axioms address_spec
#print axioms CommutingInvolutions.within
#print axioms CommutingInvolutions.same_region
#print axioms route
#print axioms assign_move
#print axioms assign_predicts

end Dynamics

end GaloisForLFunctions.HTGeometry.Distinctions
