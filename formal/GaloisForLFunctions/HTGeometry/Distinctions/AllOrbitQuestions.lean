import GaloisForLFunctions.HTGeometry.Distinctions.OrbitAnswers

/-!
# Every question and every invisible displacement

Choose any admissible reversal set and the answer at one state
of each orbit. These parameters classify all predictions. Exactly
the span of the loops, taken over all orbits at once, disappears
from the observable quotient.
-/

open scoped Classical
noncomputable section

namespace GaloisForLFunctions.HTGeometry.Distinctions

namespace Dynamics

open Records Laws Contrast Observations

variable {X I : Type*} {F : I → X → X} {A B D E : Set I} {i j : I}
  {f g : X → X} {P Q : Set X} {x y z : X}

variable {S : Set I} {U : Set (orbits F A)}

def initials (F : I → X → X) (A : Set I) (P : Set X) :=
  {u : orbits F A | origin u ∈ P}

theorem assign_initials (s : S ∈ allowed F A) (U : Set (orbits F A)) :
    initials F A (assign F A S U) = U := by
  ext u
  obtain ⟨t,k⟩ := address_spec F A (origin u)
  rw [region_origin] at k
  have a : address F A (origin u) ∈ vanishes S := s.2 ⟨t,_,k⟩
  change (address F A (origin u) ∈ vanishes S ↔ region F A (origin u) ∈ U) ↔ u ∈ U
  rw [region_origin]
  exact ⟨fun t => t.mp a,fun b => iff_of_true a b⟩

theorem assign_flips [Nonempty X] (h : CommutingInvolutions F A) (s : S ∈ allowed F A)
    (U : Set (orbits F A)) : flips F A (assign F A S U) = S := by
  obtain ⟨x⟩ := (inferInstance : Nonempty X)
  ext i
  by_cases a : i ∈ A
  · have k := assign_move h s U (part_one a) x
    rw [move_one,mask_one] at k
    exact not_iff_not.mp ((flip_test h.onto (assign_predicts h s U) a x).trans k)
  exact iff_of_false (fun t => a t.1) (fun m => a (s.1 m))

theorem rebuild (r : Surjections F A) (p : P ∈ questions F A) :
    assign F A (flips F A P) (initials F A P) = P := by
  ext x
  obtain ⟨a,t⟩ := address_spec F A x
  have k := move_sign r p a (origin (region F A x))
  rw [t] at k
  change (address F A x ∈ vanishes (flips F A P) ↔ origin (region F A x) ∈ P) ↔ x ∈ P
  rw [← k]
  tauto

def all_questions [Nonempty X] (h : CommutingInvolutions F A) :
    questions F A ≃ allowed F A × Set (orbits F A) where
  toFun P := (⟨_,flips_allowed h.onto P.property⟩,initials F A P.val)
  invFun v := ⟨_,assign_predicts h v.1.property v.2⟩
  left_inv P := Subtype.ext (rebuild h.onto P.property)
  right_inv v := Prod.ext (Subtype.ext (assign_flips h v.1.property v.2))
    (assign_initials v.1.property v.2)

theorem crop (S : Set I) (d : D ⊆ A) : D ∈ vanishes (S ∩ A) ↔ D ∈ vanishes S := by
  have k : S ∩ A ∩ D = S ∩ D := Set.ext fun i =>
    ⟨fun m => ⟨m.1.1,m.2⟩,fun m => ⟨⟨m.1,d m.2⟩,m.2⟩⟩
  simp only [vanishes,Set.mem_setOf_eq,k]

theorem invisible_iff (h : CommutingInvolutions F A) (d : D ∈ parts A) (x : X) :
    lost F A (move F D x) x ↔ D ∈ hull (localLoops F A) := by
  refine ⟨fun l => ?_,fun v => inertia h.onto v x⟩
  apply (tested_hull (M := localLoops F A) (fun _ p => p.1.1) d.1).mpr
  intro S s
  have a : S ∩ A ∈ allowed F A :=
    ⟨Set.inter_subset_right,fun _ k => (crop _ k.1.2).mpr (s k)⟩
  exact (crop _ d.2).mp ((assign_move h a ∅ d x).mp (unavoidable (assign_predicts h a ∅) l))

theorem all_lost (h : CommutingInvolutions F A) : lost F A y x ↔
    ∃ D ∈ hull (localLoops F A), move F D x = y := by
  constructor
  · intro l
    have p : {z | region F A z = region F A x} ∈ questions F A := by
      intro i a
      refine ⟨id,fun z => ?_⟩
      have q := h.within (part_one a) z
      rw [move_one] at q
      change (region F A (F i z) = _) ↔ region F A z = _
      rw [q]
    obtain ⟨D,d,rfl⟩ := h.same_region.mpr ((unavoidable p l).mpr rfl)
    exact ⟨D,(invisible_iff h d x).mp l,rfl⟩
  rintro ⟨D,k,rfl⟩
  exact inertia h.onto k _

#print axioms assign_initials
#print axioms assign_flips
#print axioms rebuild
#print axioms all_questions
#print axioms invisible_iff
#print axioms all_lost

end Dynamics

end GaloisForLFunctions.HTGeometry.Distinctions
