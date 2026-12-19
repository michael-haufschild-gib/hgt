import GaloisForLFunctions.HTGeometry.Distinctions.SingleUse
import GaloisForLFunctions.HTGeometry.Distinctions.MapsOfOrbits

/-!
# All natural laws on observable surjections

Without any law on the inputs, natural operations on families
of observable surjections form the finite subsets of the input
labels. Substitution of operations yields symmetric difference.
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

abbrev Cube (I : Type u) := ↥(parts (Set.univ : Set I))

def start (I : Type u) : Cube I := ⟨∅,(parts_linear _).1⟩

def shift (i : I) (D : Cube I) : Cube I :=
  ⟨_,(parts_linear _).2 (part_one (Set.mem_univ i)) D.property⟩

theorem shift_twice (i : I) (D : Cube I) : shift i (shift i D) = D :=
  Subtype.ext (toggle_twice _ _)

theorem shift_question (i : I) : {D : Cube I | i ∈ D.val} ∈ questions shift Set.univ := by
  intro j _
  exact ⟨fun a => ¬(i ∈ ({j} : Set I) ↔ a),fun _ => Iff.rfl⟩

theorem shifts (I : Type u) : reversible I (Cube I) shift :=
  ⟨observable_iff.mpr fun D E t => Subtype.ext (Set.ext fun i =>
    (show i ∈ D.val ↔ i ∈ E.val from t _ (shift_question i))),
    fun i _ D => ⟨_,shift_twice i D⟩⟩

theorem shifted {D : Set I} (t : D.Finite) (E : Cube I) :
    (move shift D E).val = toggle D E.val := by
  generalize m : move shift D = f
  have p := listed (@shift I) t
  rw [m] at p
  clear m t
  induction p with
  | nil => exact (zero_toggle _).symm
  | @add i D f n _ ih =>
    change toggle {i} (f E).val = _
    rw [ih,insert_toggle n,toggle_assoc]

def action (F : I → X → X) (x : X) (D : Cube I) := move F D.val x

theorem interpreter (t : reversible I X F) (x : X) :
    Respects shift F Set.univ (action F x) := by
  intro i a D
  change move F (toggle {i} D.val) x = F i (move F D.val x)
  rw [(t.1.involutions t.2).combine (part_one a) D.property,move_one]
  rfl

def fromCube (D : Cube I) : Rule (reversible I) := fun _ F _ => move F D.val

def onCube (T : Rule (reversible I)) := T _ _ (shifts I) (start I)

theorem natural_cube (D : Cube I) : Natural (fromCube D) :=
  fun _ _ _ _ _ t _ r => r.at_move (t.1.involutions t.2) D.property

theorem on_from (D : Cube I) : onCube (fromCube D) = D :=
  Subtype.ext ((shifted D.property.1 (start I)).trans (toggle_zero _))

theorem from_on {T : Rule (reversible I)} (h : Natural T) : fromCube (onCube T) = T := by
  funext X F p x
  have k := h _ _ _ _ (shifts I) p _ (interpreter p x) (start I)
  have a : action F x (start I) = x := congrFun (move_zero F) x
  rw [a] at k
  exact k

def reversible_laws (I : Type u) : Cube I ≃ {T : Rule (reversible I) // Natural T} where
  toFun D := ⟨_,natural_cube D⟩
  invFun t := onCube t.val
  left_inv := on_from
  right_inv t := Subtype.ext (from_on t.property)

def after (S T : Rule P) : Rule P := fun X F p => S X F p ∘ T X F p

theorem law_of_composition {S T : Rule (reversible I)} (s : Natural S) (t : Natural T) :
    (onCube (after S T)).val = toggle (onCube S).val (onCube T).val := by
  have k (D E : Cube I) :
      (onCube (after (fromCube D) (fromCube E))).val = toggle D.val E.val := by
    change (move shift D.val (onCube (fromCube E))).val = _
    rw [on_from,shifted D.property.1]
  exact (congrArg (fun V => (onCube V).val)
    (congrArg₂ (after (P := reversible I)) (from_on s) (from_on t))).symm.trans (k _ _)

#print axioms shifts
#print axioms shifted
#print axioms interpreter
#print axioms natural_cube
#print axioms on_from
#print axioms from_on
#print axioms reversible_laws
#print axioms law_of_composition

end Synthesis

end Dynamics

end GaloisForLFunctions.HTGeometry.Distinctions
