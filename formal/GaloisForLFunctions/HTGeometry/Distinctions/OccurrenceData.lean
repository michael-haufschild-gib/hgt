import GaloisForLFunctions.HTGeometry.Distinctions.CompositionDirection
import GaloisForLFunctions.HTGeometry.Distinctions.ReversedAnswers

/-!
# First occurrence and parity of an execution

Outputs are read from the outside of a composite. The first
constant answer stops the computation of that question. Until
then only the parity of the preceding letters matters.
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

def letters (w : List I) := {i | i ∈ w}

def parity : List I → Set I
  | [] => ∅
  | i :: w => toggle {i} (parity w)

def prior (i : I) : List I → List I
  | [] => []
  | j :: w => if j = i then [] else j :: prior i w

def earlier (w : List I) (i : I) := letters (prior i w)

def signs (w : List I) (i : I) := parity (prior i w)

/-- The data controlling every possible sequence of erasures. -/
def Same (w v : List I) := letters w = letters v ∧ earlier w = earlier v ∧
    parity w = parity v ∧ signs w = signs v

theorem run_join (F : I → X → X) (w v : List I) :
    run F (w ++ v) = run F w ∘ run F v := by
  induction w with
  | nil => rfl
  | cons _ _ h => rw [List.cons_append,run,run,h,Function.comp_assoc]

theorem letters_join (w v : List I) : letters (w ++ v) = letters w ∪ letters v :=
  Set.ext fun _ => List.mem_append

theorem letters_cons (i : I) (w : List I) : letters (i :: w) = insert i (letters w) :=
  Set.ext fun _ => List.mem_cons

theorem letters_single (i : I) : letters [i] = {i} := Set.ext fun _ => List.mem_singleton

theorem letters_nil : letters ([] : List I) = ∅ := Set.ext fun i => List.mem_nil_iff i

theorem parity_join (w v : List I) : parity (w ++ v) = toggle (parity w) (parity v) := by
  induction w with
  | nil => exact (zero_toggle _).symm
  | cons _ _ h => rw [List.cons_append,parity,parity,h,toggle_assoc]

theorem parity_below (w : List I) : parity w ⊆ letters w := by
  induction w with
  | nil => exact Set.empty_subset _
  | cons i w h =>
    intro x a
    rw [parity] at a
    exact List.mem_cons.mpr ((toggle_subset _ _ a).imp_right fun t => h t)

theorem parity_finite (w : List I) : (parity w).Finite :=
  w.finite_toSet.subset (parity_below w)

theorem parity_once (t : w.Nodup) : parity w = letters w := by
  induction w with
  | nil => exact letters_nil.symm
  | cons i w h =>
    have l := List.nodup_cons.mp t
    rw [parity,h l.2,letters_cons,insert_toggle (show i ∉ letters w from l.1)]

theorem prior_absent (a : i ∉ w) : prior i w = w := by
  induction w with
  | nil => rfl
  | cons j w h =>
    have n : j ≠ i := fun e => a (List.mem_cons.mpr (Or.inl e.symm))
    rw [prior,if_neg n,h (fun l => a (List.mem_cons.mpr (Or.inr l)))]

theorem prior_avoids (i : I) (w : List I) : i ∉ prior i w := by
  induction w with
  | nil => simp [prior]
  | cons j w h =>
    rw [prior]
    by_cases e : j = i
    · simp [e]
    rw [if_neg e]
    exact fun a => h ((List.mem_cons.mp a).resolve_left (Ne.symm e))

theorem prior_join (i : I) (w v : List I) :
    prior i (w ++ v) = if i ∈ w then prior i w else w ++ prior i v := by
  induction w with
  | nil => simp
  | cons j w h =>
    by_cases e : j = i
    · simp [e,prior]
    simp only [List.cons_append,prior,if_neg e,h,List.mem_cons,or_iff_right (Ne.symm e)]
    split <;> rfl

theorem split_prior (t : i ∈ w) : ∃ v, w = prior i w ++ i :: v := by
  induction w with
  | nil => contradiction
  | cons j w h =>
    by_cases e : j = i
    · subst j; exact ⟨w,by simp [prior]⟩
    obtain ⟨v,a⟩ := h ((List.mem_cons.mp t).resolve_left (Ne.symm e))
    exact ⟨v,by rw [prior,if_neg e,List.cons_append,← a]⟩

theorem earlier_below (i : I) (w : List I) : earlier w i ⊆ letters w := by
  by_cases p : i ∈ w
  · obtain ⟨v,h⟩ := split_prior p
    exact fun _ a => h.symm ▸ (List.mem_append.mpr (Or.inl a) : _ ∈ prior i w ++ i :: v)
  rw [earlier,prior_absent p]

#print axioms run_join
#print axioms parity_join
#print axioms parity_below
#print axioms parity_once
#print axioms prior_avoids
#print axioms prior_join
#print axioms split_prior
#print axioms earlier_below

end Synthesis

end Dynamics

end GaloisForLFunctions.HTGeometry.Distinctions
