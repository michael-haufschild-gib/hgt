import GaloisForLFunctions.HTGeometry.Distinctions.ComparingTwoMinimalities
import GaloisForLFunctions.HTGeometry.Distinctions.TwoShapesAtEquality
import GaloisForLFunctions.HTGeometry.Distinctions.InfiniteImages

/-!
# The obstructions on three and four questions

On three questions repeat one column everywhere. On four
questions divide into two nonempty classes, each with one
representative. These actions disturb just two questions.
-/

open scoped Classical
noncomputable section

namespace GaloisForLFunctions.HTGeometry.Distinctions

namespace Statements.Experiments

open Readings.Incidence.Changes

variable {X Y : Type*} {H : Set (Set X)} {D E : Set X} {f g k : X → X} {x y : X}
  {M : Set (X → X)}

namespace Rows

variable {Q : Type*} {a : Q → Set X} {i j l m p q : Q} {s t : Q → Q} {U V W : Set Q}

open Equiv

def Cut (a : Q → Set X) :=
  ∃ U : Set Q, U.Nonempty ∧ Uᶜ.Nonempty ∧ Pattern a U ∧ Pattern a Uᶜ

def Collision (a : Q → Set X) :=
  Extremes a ∧ (Nat.card Q = 3 ∨ (Nat.card Q = 4 ∧ Cut a))

theorem three [Nonempty Q] [Finite Q] (p : Extremes a) (t : Nat.card Q = 3) :
    ¬ TwoRigid a := by
  obtain ⟨z⟩ := ‹Nonempty Q›
  let s : Q → Q := fun _ => z
  have e : moved s = ({z} : Set Q)ᶜ := Set.ext fun x => ne_comm
  have k : (moved s).ncard = 2 := by rw [e,Set.ncard_compl,Set.ncard_singleton,t]
  obtain ⟨i,j,n,b⟩ := Set.ncard_eq_two.mp k
  intro l
  exact n (l s (p.fixed z) _ _ n b rfl)

theorem cut_valid (y : Extremes a) (t : Pattern a U) (w : Pattern a Uᶜ) (p q : Q) :
    Valid a (fun z => if z ∈ U then p else q) := by
  intro V _
  by_cases v : p ∈ V <;> by_cases u : q ∈ V
  · have e : (fun z => if z ∈ U then p else q) ⁻¹' V = Set.univ := by
      apply Set.eq_univ_of_forall
      intro z
      rw [Set.mem_preimage]
      split <;> assumption
    rw [e]; exact y.2
  · have e : (fun z => if z ∈ U then p else q) ⁻¹' V = U := by
      ext z
      rw [Set.mem_preimage]
      split <;> grind only
    rw [e]; exact t
  · have e : (fun z => if z ∈ U then p else q) ⁻¹' V = Uᶜ := by
      ext z
      rw [Set.mem_preimage,Set.mem_compl_iff]
      split <;> grind only
    rw [e]; exact w
  have e : (fun z => if z ∈ U then p else q) ⁻¹' V = ∅ := by
    apply Set.eq_empty_iff_forall_notMem.mpr
    intro z
    rw [Set.mem_preimage]
    split <;> assumption
  rw [e]; exact y.1

theorem four [Finite Q] (y : Extremes a) (t : Nat.card Q = 4) (k : Cut a) :
    ¬ TwoRigid a := by
  obtain ⟨U,⟨p,b⟩,⟨q,c⟩,u,v⟩ := k
  have m : q ∉ U := c
  have d : p ≠ q := fun e => m (e ▸ b)
  let s : Q → Q := fun z => if z ∈ U then p else q
  have f : s p = p := if_pos b
  have g : s q = q := if_neg m
  have r (z : Q) : s z = p ∨ s z = q := by unfold s; split <;> simp only [true_or,or_true]
  have e : moved s = ({p,q} : Set Q)ᶜ := by
    ext z
    change s z ≠ z ↔ _
    rw [Set.mem_compl_iff,Set.mem_insert_iff,Set.mem_singleton_iff]
    have := r z
    grind only
  have l : (moved s).ncard = 2 := by rw [e,Set.ncard_compl,Set.ncard_pair d,t]
  obtain ⟨i,j,n,o⟩ := Set.ncard_eq_two.mp l
  intro w
  have z := w s (cut_valid y u v p q) _ _ n o
  have x : s i ≠ i := o.ge (.inl rfl)
  apply x
  apply z
  rcases r i with h|h
  · rw [h,f]
  rw [h,g]

theorem Collision.fails [Nonempty Q] (m : Collision a) : ¬ TwoRigid a := by
  rcases finite_or_infinite Q with l|l
  · rcases m.2 with t|⟨t,k⟩
    · exact three m.1 t
    exact four m.1 t k
  have t := Nat.card_eq_zero_of_infinite (α := Q)
  rcases m.2 with y|⟨y,_⟩ <;> omega

#print axioms three
#print axioms cut_valid
#print axioms four
#print axioms Collision.fails

end Rows

end Statements.Experiments

end GaloisForLFunctions.HTGeometry.Distinctions
