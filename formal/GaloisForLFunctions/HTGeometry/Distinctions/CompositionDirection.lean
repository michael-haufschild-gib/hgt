import GaloisForLFunctions.HTGeometry.Distinctions.SingleUse

/-!
# Composition up to direction

Two inputs admit precisely the usual composition and its
opposite. Associativity is a consequence. The result of testing
two distinct constants decides which direction is used.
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

abbrev L : Two.{u} := ⟨false⟩
abbrev R : Two.{u} := ⟨true⟩

theorem different : L.{u} ≠ R.{u} := fun e => Bool.false_ne_true (congrArg ULift.down e)

theorem two_options (i : Two.{u}) : i = L ∨ i = R := by
  rcases i with ⟨_|_⟩
  · exact Or.inl rfl
  exact Or.inr rfl

def inputs (f g : X → X) (i : Two.{u}) := if i.down then g else f

theorem inputs_full (F : Two.{u} → X → X) : inputs (F L) (F R) = F := by
  funext i
  rcases two_options i with rfl|rfl <;> rfl

theorem once_two {w : List Two.{u}} : Once w ↔ w = [L,R] ∨ w = [R,L] := by
  constructor
  · intro t
    have e : List.Perm w [L,R] :=
      (List.perm_ext_iff_of_nodup t.1 (List.nodup_cons.mpr
        ⟨fun m => different (List.mem_singleton.mp m),List.nodup_singleton _⟩)).mpr
        fun i => iff_of_true (t.2 _) (List.mem_cons.mpr
          ((two_options i).imp_right List.mem_singleton.mpr))
    have h := e.length_eq
    match w with
    | [] => contradiction
    | [_] => simp at h
    | [i,j] =>
      have k : i ≠ j := fun p => (List.nodup_cons.mp t.1).1 (List.mem_singleton.mpr p)
      rcases two_options i with rfl|rfl <;> rcases two_options j with rfl|rfl
      · exact (k rfl).elim
      · exact Or.inl rfl
      · exact Or.inr rfl
      exact (k rfl).elim
    | _ :: _ :: _ :: _ =>
      simp only [List.length_cons,List.length_nil] at h
      omega
  rintro (rfl|rfl) <;> apply once_iff.mpr <;> intro i <;>
    rcases two_options i with rfl|rfl <;> simp [different.symm]

abbrev Binary := Rule (unrestricted Two.{u})

def act (T : Binary.{u}) (f g : X → X) := T X (inputs f g) trivial

theorem binary {T : Binary.{u}} :
    Natural T ∧ Unital T ↔ T = word _ [L,R] ∨ T = word _ [R,L] := by
  constructor
  · intro h
    obtain ⟨w,⟨k,rfl⟩,_⟩ := single_use.mp h
    rcases once_two.mp k with rfl|rfl
    · exact Or.inl rfl
    exact Or.inr rfl
  rintro (rfl|rfl)
  · exact ⟨natural_word _ _,unital_iff.mpr (once_two.mpr (Or.inl rfl))⟩
  exact ⟨natural_word _ _,unital_iff.mpr (once_two.mpr (Or.inr rfl))⟩

theorem composition {T : Binary.{u}} (h : Natural T) (a : Unital T) :
    (∀ (X : Type u) (f g : X → X), act T f g = f ∘ g) ∨
    (∀ (X : Type u) (f g : X → X), act T f g = g ∘ f) := by
  rcases binary.mp ⟨h,a⟩ with rfl|rfl
  · exact Or.inl fun _ _ _ => rfl
  exact Or.inr fun _ _ _ => rfl

theorem associative {T : Binary.{u}} (h : Natural T) (a : Unital T) (f g k : X → X) :
    act T (act T f g) k = act T f (act T g k) := by
  rcases binary.mp ⟨h,a⟩ with rfl|rfl <;> rfl

theorem directed {T : Binary.{u}} (h : Natural T) (a : Unital T)
    (d : act T (fun _ : Two.{u} => L) (fun _ => R) L = L) (f g : X → X) :
    act T f g = f ∘ g := by
  rcases binary.mp ⟨h,a⟩ with rfl|rfl
  · rfl
  exact (different d.symm).elim

theorem commute_iff (f g : X → X) :
    (∀ T : Binary.{u}, Natural T → Unital T → act T f g = act T g f) ↔
      ∀ x, f (g x) = g (f x) := by
  constructor
  · intro h
    have k := (binary (T := word _ [L.{u},R])).mpr (Or.inl rfl)
    exact congrFun (h _ k.1 k.2)
  intro e T h a
  rcases binary.mp ⟨h,a⟩ with rfl|rfl
  · exact funext e
  exact (funext e).symm

#print axioms once_two
#print axioms binary
#print axioms composition
#print axioms associative
#print axioms directed
#print axioms commute_iff

end Synthesis

end Dynamics

end GaloisForLFunctions.HTGeometry.Distinctions
