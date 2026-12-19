import GaloisForLFunctions.HTGeometry.UniformObservations.UniversalCompletion
import Mathlib.Tactic.Linarith

/-!
# Sharp size of the smallest associative extension

In a connected source the first alternative introduces two names and
each later neighbour introduces at most one. Thus n observed alternatives
force at most floor((n+1)²/4) positions in the least associative extension.
One marked row and column of a balanced rectangle attain this at every
positive size.
-/

open Finset
open scoped Classical
noncomputable section

namespace GaloisForLFunctions.HTGeometry.UniformObservations.Exclusion

open LocalTests

variable {E : Type*} {N : Set (Set E)}

private theorem boundary [Fintype E] (c : Connected N) {p : Finset E}
    (hp : p.Nonempty) (proper : p ≠ univ) : ∃ a ∈ p, ∃ b ∉ p, Touch N a b := by
  by_contra missing
  obtain ⟨a,ha⟩ := hp
  apply proper
  apply eq_univ_of_forall
  intro b
  have path := c a b
  induction path with
  | refl => exact ha
  | @tail x y _ edge ih =>
    by_contra ne
    exact missing ⟨x,ih,y,ne,edge⟩

namespace Roles

variable [Fintype E] [Nonempty E] (s : Roles N)

theorem names_bound (c : Connected N) :
    Fintype.card s.L + Fintype.card s.R ≤ Fintype.card E + 1 := by
  have total (p : Finset E) (eq : p = univ)
      (a : (p.image s.row).card + (p.image s.col).card ≤ p.card + 1) :
      Fintype.card s.L + Fintype.card s.R ≤ Fintype.card E + 1 := by
    rwa [eq,image_univ_of_surjective s.row_onto,image_univ_of_surjective s.col_onto,
      card_univ,card_univ,card_univ] at a
  have aux (k : ℕ) (p : Finset E) (ne : p.Nonempty)
      (b : Fintype.card E ≤ p.card + k)
      (a : (p.image s.row).card + (p.image s.col).card ≤ p.card + 1) :
      Fintype.card s.L + Fintype.card s.R ≤ Fintype.card E + 1 := by
    induction k generalizing p with
    | zero =>
      apply total p _ a
      exact eq_of_subset_of_card_le (subset_univ _) (by rwa [card_univ, ← Nat.add_zero p.card])
    | succ k ih =>
      by_cases e : p = univ
      · exact total p e a
      obtain ⟨x,hx,y,hy,h⟩ := boundary c ne e
      refine ih (insert y p) (insert_nonempty _ _) ?_ ?_
      · rw [card_insert_of_notMem hy]
        omega
      rw [image_insert,image_insert,card_insert_of_notMem hy]
      rcases (s.touch x y).mp h with l|r
      · have m : s.row y ∈ p.image s.row := mem_image.mpr ⟨x,hx,l⟩
        rw [insert_eq_of_mem m]
        have q := card_insert_le (s.col y) (p.image s.col)
        omega
      · have m : s.col y ∈ p.image s.col := mem_image.mpr ⟨x,hx,r⟩
        rw [insert_eq_of_mem m]
        have q := card_insert_le (s.row y) (p.image s.row)
        omega
  let e := Classical.arbitrary E
  exact aux (Fintype.card E) {e} (singleton_nonempty _) (Nat.le_add_left _ _)
    (by rw [image_singleton,image_singleton,card_singleton,card_singleton,card_singleton])

theorem size_bound (c : Connected N) :
    Fintype.card (s.L × s.R) ≤ (Fintype.card E + 1)^2 / 4 := by
  rw [Fintype.card_prod, Nat.le_div_iff_mul_le (by decide : 0 < 4)]
  refine le_trans ?_ (Nat.pow_le_pow_left (s.names_bound c) 2)
  have sq (a b : ℕ) : a*b*4 ≤ (a+b)^2 := by
    have p : (a : ℤ)*b*4 ≤ ((a : ℤ)+b)^2 := by nlinarith only [sq_nonneg ((a : ℤ)-b)]
    exact_mod_cast p
  exact sq _ _

end Roles

/-- An actual target attaining the universal upper bound on the minimum. -/
theorem extension_bound {E : Type} [Fintype E] [Nonempty E] {N : Set (Set E)}
    (c : Connected N) (p : Consistent N) :
    ∃ (F : Type) (_ : Fintype F) (M : Set (Set F)) (f : E → F),
      Faithful N M f ∧ (∃ T, Admissible M T ∧ Associative T) ∧
      Fintype.card F ≤ (Fintype.card E + 1)^2 / 4 := by
  obtain ⟨s⟩ := (roles_iff _).mpr p
  exact ⟨_,inferInstance,_,_,s.marked,s.rectangular_law,s.size_bound c⟩

namespace Cross

abbrev Points (a b : ℕ) := Option (Fin a) ⊕ Fin b

variable {a b : ℕ}

def row : Points a b → Option (Fin a) := Sum.elim id (fun _ => none)
def col : Points a b → Option (Fin b) := Sum.elim (fun _ => none) some

def family (a b : ℕ) : Set (Set (Points a b)) :=
  {s | Set.InjOn row s ∧ Set.InjOn col s}

theorem presents (a b : ℕ) : Presents (family a b) row col := by
  refine ⟨?_,fun _ => Iff.rfl⟩
  rintro (x|x) (y|y) h <;> simp only [row, col, Sum.elim_inl, Sum.elim_inr, id_eq,
    Prod.mk.injEq, Option.some.injEq, and_false,
    true_and, and_true, Sum.inl.injEq, Sum.inr.injEq, reduceCtorEq] at h ⊢ <;> exact h

def sides (a b : ℕ) := (presents a b).roles

theorem connected (a b : ℕ) : Connected (family a b) := by
  let o : Points a b := .inl none
  have t (x : Points a b) : Touch (family a b) x o := by
    rw [(presents a b).touch]
    cases x with
    | inl => exact .inr rfl
    | inr => exact .inl rfl
  exact fun x y => (Relation.ReflTransGen.single (t x)).tail ((touch_symm _ _ _).mp (t y))

theorem at_least (a b : ℕ) :
    (a+1)*(b+1) ≤ Fintype.card (sides a b).L * Fintype.card (sides a b).R := by
  let p (x : Option (Fin a)) := (sides a b).row (.inl x)
  let q (y : Option (Fin b)) := (sides a b).col
    (match y with | none => .inl none | some i => .inr i)
  have hp : Function.Injective p := fun x y h => Quotient.exact h
  have hq : Function.Injective q := by
    rintro (x|x) (y|y) h <;> exact Quotient.exact h
  have u := Fintype.card_le_of_injective p hp
  have v := Fintype.card_le_of_injective q hq
  rw [Fintype.card_option,Fintype.card_fin] at u v
  exact Nat.mul_le_mul u v

private theorem balanced (n : ℕ) :
    (n+1+1)^2 / 4 = (n/2+1)*(n-n/2+1) := by
  let k := n/2
  have alt : n = 2*k ∨ n = 2*k+1 := by omega
  change _ = (k+1)*(n-k+1)
  rcases alt with e|e
  · have q : n-k=k := by omega
    rw [q,e]
    apply Nat.div_eq_of_lt_le <;> nlinarith only
  · have q : n-k=k+1 := by omega
    rw [q,e]
    apply Nat.div_eq_of_lt_le <;> nlinarith only

/-- At every positive size some family requires the full bound even when
the target law and all newly added alternatives are left free. -/
theorem sharp (n : ℕ) :
    ∃ (E : Type) (_ : Fintype E) (N : Set (Set E)), Fintype.card E = n+1 ∧
      Flag N ∧ Connected N ∧ Consistent N ∧
      ∀ (F : Type) [Fintype F] (M : Set (Set F)) (f : E → F), Faithful N M f →
        (∃ T, Admissible M T ∧ Associative T) → (n+1+1)^2 / 4 ≤ Fintype.card F := by
  let a := n/2
  let b := n-a
  refine ⟨Points a b,inferInstance,family a b,?_,(presents a b).flag,connected a b,
    (roles_iff _).mp ⟨sides a b⟩,?_⟩
  · rw [Fintype.card_sum,Fintype.card_option,Fintype.card_fin,Fintype.card_fin]
    omega
  · intro F _ M f h law
    rw [balanced]
    exact le_trans (at_least a b) ((sides a b).lower_bound (connected a b) h law)

end Cross

#print axioms Roles.names_bound
#print axioms Roles.size_bound
#print axioms extension_bound
#print axioms Cross.sharp

end GaloisForLFunctions.HTGeometry.UniformObservations.Exclusion
