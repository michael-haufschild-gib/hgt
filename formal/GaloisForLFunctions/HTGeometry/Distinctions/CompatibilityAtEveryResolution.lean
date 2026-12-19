import GaloisForLFunctions.HTGeometry.Distinctions.ReadingAndExchange
import GaloisForLFunctions.HTGeometry.Distinctions.ExchangeIdentity
import GaloisForLFunctions.HTGeometry.Distinctions.UnionCompatibility

/-!
# When do the two notions of compatibility agree?

Visible supports give one notion by joint realizability.
Recovery from erased answers gives another. They agree
within a component, and agree everywhere precisely when
there are at most two attained answers.
-/

open scoped Classical
noncomputable section

namespace GaloisForLFunctions.HTGeometry.Distinctions

namespace Statements

namespace Tests

open Loss Observations Records

variable {X Y Z I : Type*} {x y z : X} {s t r : Setoid X} {A D H : Set X}
  {u v w : Loss (Set X)} {f : X → Y} {g : X → Z}

variable {a b : Move f}

open UniformObservations.Exclusion

variable {U W : Set (Move f)}

theorem lost_information :
    Recovers {erase a,erase b} ↔ Disjoint a.val b.val :=
  recovery.trans erase_apart

theorem common_answers (p : a.palette = b.palette) :
    (¬ Touch (joint f) a b) ↔ Recovers {erase a,erase b} := by
  rw [touch_iff,and_iff_right p,lost_information,Set.disjoint_left]
  exact ⟨fun h _ l r => h ⟨_,l,r⟩,fun h ⟨_,l,r⟩ => h l r⟩

theorem within_components :
    U ∈ joint f ↔ ∀ a ∈ U, ∀ b ∈ U, a ≠ b → a.palette = b.palette →
      Recovers {erase a,erase b} := by
  rw [flag f U]
  refine ⟨fun h _ i _ j n p => (common_answers p).mp fun t => n (h i j t),
    fun h a i b j t => by_contra fun n => ?_⟩
  have p := (touch_iff.mp t).1
  exact (common_answers p).mpr (h a i b j n p) t

theorem one_component (h : First f) :
    (¬ Touch (joint f) a b) ↔ Recovers {erase a,erase b} :=
  common_answers (joined_iff.mp ((first_connected.mp h).2 a b))

theorem agreement_threshold :
    (∀ a b : Move f, (¬ Touch (joint f) a b) ↔ Recovers {erase a,erase b}) ↔
      Silent f ∨ First f := by
  constructor
  · intro k
    by_cases t : Silent f
    · exact .inl t
    obtain ⟨x,y,n⟩ := detected.mp t
    refine .inr (first_iff.mpr ⟨x,y,n,fun z => ?_⟩)
    by_cases b : f z = f x
    · exact .inl b
    let a := Move.make n
    have e₀ : f x ≠ f z := Ne.symm b
    let c := Move.make e₀
    have u : x ∈ a.val := .inl rfl
    have v : x ∈ c.val := .inl rfl
    have d : Touch (joint f) a c := by_contra fun h =>
      Set.disjoint_left.mp (lost_information.mp ((k _ _).mp h)) u v
    have e := (Move.same_at u v).mp (touch_iff.mp d).1
    rw [show a = Move.make n from rfl,show c = Move.make e₀ from rfl,
      Move.turn_make,Move.turn_make,Equiv.swap_apply_left,Equiv.swap_apply_left] at e
    exact .inr e.symm
  rintro (h|h) a b
  · obtain ⟨x,y,l,_⟩ := a.exists_endpoints
    exact (l (silent_iff.mp h x y)).elim
  exact one_component h

#print axioms lost_information
#print axioms common_answers
#print axioms within_components
#print axioms one_component
#print axioms agreement_threshold

end Tests

end Statements

end GaloisForLFunctions.HTGeometry.Distinctions
