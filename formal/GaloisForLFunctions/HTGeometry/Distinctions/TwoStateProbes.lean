import GaloisForLFunctions.HTGeometry.Distinctions.FirstErasure

/-!
# Two-state tests detect the complete occurrence data

On two states a reset detects occurrence and a reversal detects
parity. Replacing a selected letter by a constant tests the whole
prefix ending just before its first occurrence. These probes
separate all natural observable laws.
-/

open scoped Classical
noncomputable section

namespace GaloisForLFunctions.HTGeometry.Distinctions

namespace Dynamics

open Records Laws Contrast Observations

namespace Synthesis

universe u

variable {I X Y : Type u} {F : I → X → X} {G : I → Y → Y}
  {f g : X → X} {q : X → Y} {x : X} {v w : List I} {i j : I}
variable {P : Scope I} {T : Rule P}

theorem two_eq (a b : Two.{u}) : (a = L ↔ b = L) ↔ a = b := by
  rcases two_options a with rfl|rfl <;> rcases two_options b with rfl|rfl <;>
    simp [different.symm]

theorem two_visible (F : I → Two.{u} → Two.{u}) : visible I _ F := by
  apply observable_iff.mpr
  intro x y e
  apply (two_eq x y).mp
  apply e {L}
  intro i _
  exact predicts_iff.mpr fun a b u => by rw [(two_eq a b).mp u]

def reset (F : I → X → X) (i : I) (x : X) (j : I) := if j = i then fun _ => x else F j

theorem run_reset (a : i ∈ w) (F : I → X → X) (x y : X) :
    run (reset F i x) w y = run F (prior i w) x := by
  induction w with
  | nil => contradiction
  | cons j w h =>
    by_cases e : j = i
    · rw [run,Function.comp_apply,reset,if_pos e,prior,if_pos e]; rfl
    rw [run,Function.comp_apply,reset,if_neg e,prior,if_neg e,run,
      h ((List.mem_cons.mp a).resolve_left (Ne.symm e))]
    rfl

def reverseSide (a : Two.{u}) := if a = L then R else L

theorem reversed (a : Two.{u}) : reverseSide a = L ↔ ¬ a = L := by
  unfold reverseSide
  split <;> simp_all [different.symm]

theorem seen (i : I) (w : List I) :
    run (solo i (fun _ : Two.{u} => L)) w R = L ↔ i ∈ letters w := by
  induction w with
  | nil => rw [letters_nil]; exact iff_of_false different.symm (Set.notMem_empty i)
  | cons j w h =>
    by_cases e : j = i
    · exact iff_of_true (by rw [run,Function.comp_apply,solo,if_pos e])
        (List.mem_cons.mpr (Or.inl e.symm))
    rw [run,Function.comp_apply,solo,if_neg e,id_eq,h,letters_cons,
      Set.mem_insert_iff,or_iff_right (Ne.symm e)]

theorem odd (i : I) (w : List I) :
    run (solo i reverseSide.{u}) w R = L ↔ i ∈ parity w := by
  induction w with
  | nil => exact iff_of_false different.symm (Set.notMem_empty i)
  | cons j w h =>
    rw [parity,mem_toggle,Set.mem_singleton_iff,run,Function.comp_apply,solo]
    by_cases e : j = i
    · rw [if_pos e,reversed,h]; simp [e]
    rw [if_neg e,id_eq,h]
    simp [Ne.symm e]

def Tested (w v : List I) := ∀ F : I → Two.{u} → Two.{u}, run F w = run F v

theorem Tested.letters_eq (t : Tested w v) : letters w = letters v := by
  ext i
  rw [← seen,← seen,t]

theorem Tested.parity_eq (t : Tested w v) : parity w = parity v := by
  ext i
  rw [← odd,← odd,t]

theorem Tested.before (t : Tested w v) (i : I) : Tested (prior i w) (prior i v) := by
  by_cases m : i ∈ w
  · have a : i ∈ v := t.letters_eq.le m
    intro F
    funext x
    rw [← run_reset m F x x,← run_reset a F x x,t]
  have n : i ∉ v := fun e => m (t.letters_eq.ge e)
  rw [prior_absent m,prior_absent n]
  exact t

theorem criterion : word (visible I) w = word (visible I) v ↔ Same w v := by
  refine ⟨fun e => ?_,Same.sufficient⟩
  have t : Tested w v := fun F =>
    congrArg (fun T : Rule (visible I) => T _ F (two_visible F)) e
  exact ⟨t.letters_eq,funext fun i => (t.before i).letters_eq,t.parity_eq,
    funext fun i => (t.before i).parity_eq⟩

#print axioms two_visible
#print axioms run_reset
#print axioms seen
#print axioms odd
#print axioms Tested.before
#print axioms criterion

end Synthesis

end Dynamics

end GaloisForLFunctions.HTGeometry.Distinctions
