import GaloisForLFunctions.HTGeometry.UniformObservations.Signals
import GaloisForLFunctions.HTGeometry.UniformObservations.Twist

/-!
# Lossless but ambiguous

Take four bits. They encode a five-bit word up to complementation by
using the representative with last bit zero. Two words touch when
they agree, differ at one bit, or differ at all four bits. Each of the
other differences is the sum modulo two of precisely two distinct
allowed nonzero differences. This makes the pair transform lossless,
although three compatible inputs can activate several partners at once.
-/

namespace GaloisForLFunctions.HTGeometry.UniformObservations.Exclusion.Folded

open Activation

abbrev Word := Bool × Bool × Bool × Bool

def zero : Word := (false,false,false,false)
def a : Word := (true,false,false,false)
def b : Word := (false,true,false,false)
def c : Word := (false,false,true,false)
def d : Word := (false,false,false,true)
def all : Word := (true,true,true,true)

def add (x y : Word) : Word :=
  (x.1 ^^ y.1,x.2.1 ^^ y.2.1,x.2.2.1 ^^ y.2.2.1,x.2.2.2 ^^ y.2.2.2)

theorem add_comm (x y : Word) : add x y = add y x := by
  simp only [add,Bool.xor_comm]

theorem cancel (x y : Word) : add x (add x y) = y := by
  simp only [add,← Bool.xor_assoc,Bool.xor_self,Bool.false_xor]

theorem add_same (x : Word) : add x x = zero := by
  simp only [add,zero,Bool.xor_self]

theorem shift (x y z : Word) : add (add x y) (add x z) = add y z := by
  have e (i j k : Bool) : ((i ^^ j) ^^ (i ^^ k)) = (j ^^ k) := by cases i <;> cases j <;> cases k <;> rfl
  simp only [add,e]

def near (x : Word) : Prop := x = zero ∨ x = a ∨ x = b ∨ x = c ∨ x = d ∨ x = all

instance (x : Word) : Decidable (near x) := by unfold near; infer_instance

/-- Differences of weight three use the all-ones step. For a difference
of weight two choose the first active bit. -/
def part (x : Word) : Word :=
  if near (add all x) then all else if x.1 then a else if x.2.1 then b else c

/-- A finite truth table of differences, with the proposed two steps
specified explicitly. -/
theorem split_lemma : ∀ x : Word, ¬ near x → ∀ t : Word,
    (near (add (part x) t) ∧ near (add t (add x (part x)))) ↔ t = zero ∨ t = x := by
  decide

def family : Set (Set Word) := independent (fun x y => near (add x y))

theorem symmetric (x y : Word) (u : near (add x y)) : near (add y x) := by
  rwa [add_comm]

theorem touches (x y : Word) : Touch family x y ↔ near (add x y) :=
  touch_independent (r := fun x y => near (add x y))
    (fun x => .inl (add_same x)) (fun _ _ => symmetric _ _) _ _

theorem pairs : Pairs family := by
  apply pairs_of_partners
  intro x y n
  let w := add x y
  let v := part w
  have p : ¬ near w := mt (touches _ _).mpr n
  refine ⟨add x v,add x (add w v),?_,fun t => ?_⟩
  · rw [touches,shift,add_comm w v,cancel]
    exact p
  · have u : add x t = zero ↔ t = x := by
      rw [← add_same x]
      exact ⟨fun h => (cancel x t).symm.trans ((congrArg (add x) h).trans (cancel x x)),
        fun h => h ▸ rfl⟩
    have q : add x t = w ↔ t = y :=
      ⟨fun h => (cancel x t).symm.trans ((congrArg (add x) h).trans (cancel x y)),
        by rintro rfl; rfl⟩
    have e := split_lemma w p (add x t)
    rw [u,q] at e
    rw [touches,touches,← cancel x t,shift,shift]
    rw [cancel]
    exact e

theorem claw : ¬ NoClaw family := by
  intro h
  have t := h (o := zero) (x := a) (y := b) (z := c)
    ((touches _ _).mpr (by decide)) ((touches _ _).mpr (by decide))
    ((touches _ _).mpr (by decide))
  rw [touches,touches,touches] at t
  exact (by decide : ¬ (near (add a b) ∨ near (add b c) ∨ near (add a c))) t

theorem obstruction :
    Fintype.card Word = 16 ∧ Flag family ∧ Lossless family ∧ ¬ Triples family ∧
      ¬ ∃ m, Binary.Responds family m := by
  refine ⟨by decide,flag_independent (r := fun x y => near (add x y))
    (fun x => .inl (add_same x)) (fun _ _ => symmetric _ _),pairs.lossless,
    fun u => claw (pairs.noClaw u),?_⟩
  rintro ⟨_,h⟩
  exact claw h.roles.noClaw

#print axioms split_lemma
#print axioms pairs
#print axioms claw
#print axioms obstruction

end GaloisForLFunctions.HTGeometry.UniformObservations.Exclusion.Folded
