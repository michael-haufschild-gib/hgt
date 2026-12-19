import GaloisForLFunctions.HTGeometry.Distinctions.ObservableQuotient
import GaloisForLFunctions.HTGeometry.Distinctions.Displacements
import Mathlib.Data.List.Nodup

/-!
# All natural ways to combine changes

A law accepts an indexed family of unary operations and returns
a unary operation. Require only that every map intertwining
the inputs also intertwines the output. On all sources the laws
are in bijection with finite words. On observable sources the
states of the universal observable quotient classify the laws.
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

abbrev Scope (I : Type u) := ∀ X : Type u, (I → X → X) → Prop

abbrev Rule {I : Type u} (P : Scope I) := ∀ (X : Type u) (F : I → X → X), P X F → X → X

def unrestricted (I : Type u) : Scope I := fun _ _ => True
def visible (I : Type u) : Scope I := fun _ F => Observable F Set.univ
def reversible (I : Type u) : Scope I :=
  fun _ F => Observable F Set.univ ∧ Surjections F Set.univ

variable {P : Scope I} {T : Rule P}

def Natural (T : Rule P) :=
  ∀ (X Y : Type u) (F : I → X → X) (G : I → Y → Y) (s : P X F) (t : P Y G)
    (q : X → Y), Respects F G Set.univ q → ∀ x, q (T X F s x) = T Y G t (q x)

def solo (i : I) (f : X → X) (j : I) := if j = i then f else id

/-- Switching off all other inputs must leave the remaining one intact. -/
def Unital (T : Rule P) :=
  ∀ (X : Type u) (i : I) (f : X → X) (s : P X (solo i f)), T X (solo i f) s = f

def run (F : I → X → X) : List I → X → X
  | [] => id
  | i :: w => F i ∘ run F w

def word (P : Scope I) (w : List I) : Rule P := fun _ F _ => run F w

theorem natural_word (P : Scope I) (w : List I) : Natural (word P w) := by
  intro X Y F G s t q e x
  change q (run F w x) = run G w (q x)
  induction w with
  | nil => rfl
  | cons i w h => rw [run,run,Function.comp_apply,Function.comp_apply,e _ (Set.mem_univ _),h]

def prepend (I : Type u) : I → List I → List I := List.cons

theorem free_run (w : List I) : run (prepend I) w [] = w := by
  induction w with
  | nil => rfl
  | cons i w t => exact congrArg (List.cons i) t

theorem interpreted (F : I → X → X) (x : X) :
    Respects (prepend I) F Set.univ (fun w => run F w x) :=
  fun _ _ _ => rfl

theorem word_of_natural {T : Rule (unrestricted I)} (h : Natural T) :
    word (unrestricted I) (T (List I) (prepend I) trivial []) = T := by
  funext X F k x
  exact h _ _ _ _ _ k _ (interpreted F x) []

def all_laws (I : Type u) : List I ≃ {T : Rule (unrestricted I) // Natural T} where
  toFun w := ⟨_,natural_word _ w⟩
  invFun t := t.val _ (prepend I) trivial []
  left_inv w := free_run w
  right_inv t := Subtype.ext (word_of_natural t.property)

abbrev free (I : Type u) := patterns (prepend I) Set.univ
abbrev push (I : Type u) := changeOn (prepend I) Set.univ
abbrev inject (I : Type u) := record (prepend I) Set.univ

def value (T : Rule (visible I)) :=
  T _ (push I) (patterns_observable _ _) (inject I [])

theorem value_word (w : List I) : value (word (visible I) w) = inject I w := by
  have e := natural_word (unrestricted I) w _ _ _ _ trivial trivial _
    (records_changes (prepend I) Set.univ) []
  change inject I (run (prepend I) w []) = value (word (visible I) w) at e
  rwa [free_run,eq_comm] at e

theorem recovered {T : Rule (visible I)} (t : Natural T) (e : inject I w = value T) :
    word (visible I) w = T := by
  funext X F s x
  obtain ⟨g,⟨r,k⟩,_⟩ := universal (interpreted F x) s
  have h := t _ _ _ _ (patterns_observable _ _) s _ r (inject I [])
  have a : g (inject I []) = x := congrFun k []
  change g (value T) = T X F s (g (inject I [])) at h
  rw [← e,a] at h
  exact (congrFun k w).symm.trans h

def visible_laws (I : Type u) : {T : Rule (visible I) // Natural T} ≃ free I where
  toFun t := value t.val
  invFun v := ⟨_,natural_word _ v.property.choose⟩
  left_inv t := Subtype.ext (recovered t.property (Subtype.ext (value t.val).property.choose_spec))
  right_inv v := (value_word _).trans (Subtype.ext v.property.choose_spec)

theorem same_rule : word (visible I) w = word (visible I) v ↔ inject I w = inject I v :=
  ⟨fun t => (value_word w).symm.trans ((congrArg value t).trans (value_word v)),
    fun t => recovered (natural_word _ _) (t.trans (value_word v).symm)⟩

#print axioms natural_word
#print axioms word_of_natural
#print axioms all_laws
#print axioms recovered
#print axioms visible_laws
#print axioms same_rule

end Synthesis

end Dynamics

end GaloisForLFunctions.HTGeometry.Distinctions
