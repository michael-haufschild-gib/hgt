import GaloisForLFunctions.HTGeometry.UniformObservations.CompletionSize
import Mathlib.Data.PNat.Basic

/-!
# The product of two sizes as the least cost of undo

Take two families of mutually exclusive alternatives with one alternative
in common. Impose no exclusions between their two disjoint parts.
Ask for the smallest number of alternatives allowing the local undo
experiment while retaining every original pairwise distinction. The
answer defines an operation on positive sizes. It is multiplication.
-/

open scoped Classical
noncomputable section

namespace GaloisForLFunctions.HTGeometry.UniformObservations.Exclusion

open LocalTests

universe u

/-- The ambient source is free to add alternatives. No product or endpoint
types occur in this test of a possible size. -/
def sizesAllowingUndo {E : Type u} (N : Set (Set E)) : Set ℕ :=
  {n | ∃ (F : Type u) (_ : Fintype F) (M : Set (Set F)) (f : E → F) (T : Rule F),
    Fintype.card F = n ∧ Faithful N M f ∧ Admissible M T ∧ Returns T}

theorem Roles.minimum {E : Type u} [Fintype E] {N : Set (Set E)} (s : Roles N)
    (c : Connected N) :
    IsLeast (sizesAllowingUndo N) (Fintype.card s.L * Fintype.card s.R) := by
  constructor
  · obtain ⟨T,p,h⟩ := s.rectangular_law
    exact ⟨_,inferInstance,_,_,T,Fintype.card_prod _ _,s.marked,p,h.returns⟩
  · rintro n ⟨F,fin,M,f,T,rfl,h,p,r⟩
    exact s.lower_bound c h ⟨T,p,(return_iff p).mp r⟩

namespace Cross

variable {a b : ℕ}

/-- A wedge of two cliques. The shared alternative is the left copy of none. -/
def excluded : Points a b → Points a b → Prop
  | .inl _, .inl _ => True
  | .inr _, .inr _ => True
  | .inl x, .inr _ => x = none
  | .inr _, .inl y => y = none

def wedge (a b : ℕ) : Set (Set (Points a b)) :=
  {s | ∀ ⦃x⦄, x ∈ s → ∀ ⦃y⦄, y ∈ s → excluded x y → x = y}

theorem wedge_eq (a b : ℕ) : wedge a b = family a b := by
  have e (x y : Points a b) : excluded x y ↔ Touch (family a b) x y := by
    rw [(presents a b).touch]
    cases x <;> cases y <;>
      simp only [excluded,row,col,Sum.elim_inl,Sum.elim_inr,id_eq,or_true,true_or,
        reduceCtorEq,or_false,eq_comm]
  ext s
  rw [(presents a b).flag s]
  exact forall_congr' fun x => forall_congr' fun _ =>
    forall_congr' fun y => forall_congr' fun _ => imp_congr_left (e x y)

/-- Every pair of positive sizes has a source with only the sum minus one
alternatives, specified entirely by the excluded pairs. -/
theorem raw_size (a b : ℕ) :
    Fintype.card (Points a b) + 1 = (a+1)+(b+1) := by
  rw [Fintype.card_sum,Fintype.card_option,Fintype.card_fin,Fintype.card_fin,add_assoc]

theorem wedge_minimum (a b : ℕ) :
    IsLeast (sizesAllowingUndo (wedge a b)) ((a+1)*(b+1)) := by
  rw [wedge_eq]
  constructor
  · let X := Option (Fin a)
    let Y := Option (Fin b)
    let f : Points a b → X × Y := fun p => (row p,col p)
    have faith : Faithful (family a b) (Order.matchings X Y) f :=
      ⟨(presents a b).1,fun x y =>
        ((presents a b).touch x y).trans (Order.touches (f x) (f y)).symm⟩
    have showXY : Presents (Order.matchings X Y) Prod.fst Prod.snd :=
      ⟨fun _ _ h => h,fun _ => Iff.rfl⟩
    have full : Fills showXY.roles := fun x _ z _ _ => ⟨(x.1,z.2),rfl,rfl⟩
    refine ⟨X × Y,inferInstance,_,f,_,?_,faith,table_admissible _,full.associative.returns⟩
    simp only [X,Y,Fintype.card_prod,Fintype.card_option,Fintype.card_fin]
  · intro n hn
    exact le_trans (at_least a b) (((sides a b).minimum (connected a b)).2 hn)

theorem exact_names (a b : ℕ) :
    Fintype.card (sides a b).L * Fintype.card (sides a b).R = (a+1)*(b+1) := by
  have h := wedge_minimum a b
  rw [wedge_eq] at h
  exact ((sides a b).minimum (connected a b)).unique h

end Cross

/-- This definition only refers to the size of a feasible extension
of a specified table of exclusions. -/
def merge (a b : ℕ+) : ℕ :=
  sInf (sizesAllowingUndo (Cross.wedge (a.val-1) (b.val-1)))

theorem merge_eq (a b : ℕ+) : merge a b = (a*b).val := by
  rw [merge,(Cross.wedge_minimum _ _).csInf_eq, Nat.sub_add_cancel a.pos,
    Nat.sub_add_cancel b.pos,PNat.mul_coe]

theorem merge_pos (a b : ℕ+) : 0 < merge a b := (merge_eq a b).symm ▸ (a*b).pos

def joinSize (a b : ℕ+) : ℕ+ := ⟨merge a b,merge_pos a b⟩

theorem joinSize_eq (a b : ℕ+) : joinSize a b = a*b := PNat.coe_injective (merge_eq a b)

theorem joinSize_laws (a b c : ℕ+) :
    joinSize (joinSize a b) c = joinSize a (joinSize b c) ∧
    joinSize a b = joinSize b a ∧ joinSize 1 a = a := by
  simp only [joinSize_eq,mul_assoc,one_mul,true_and,and_true]
  exact mul_comm _ _

#print axioms Roles.minimum
#print axioms Cross.wedge_eq
#print axioms Cross.wedge_minimum
#print axioms merge_eq
#print axioms joinSize_laws

end GaloisForLFunctions.HTGeometry.UniformObservations.Exclusion
