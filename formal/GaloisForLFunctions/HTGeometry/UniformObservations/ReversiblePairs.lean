import GaloisForLFunctions.HTGeometry.UniformObservations.Swap
import Mathlib.Data.Fintype.EquivFin

/-!
# Reversible exchange before the triple test

Even when no consistent binary response exists, the pair test by
itself gives an involution on unordered pairs. Ordering each pair by
an arbitrary enumeration realizes the exchange on ordered pairs.
This extra choice serves only to reindex sums. It has no effect on
which pairs are activated by a set.
-/

open scoped Classical
noncomputable section

namespace GaloisForLFunctions.HTGeometry.UniformObservations.Exclusion.Activation

variable {E : Type*} {N : Set (Set E)} {x y a b : E}

theorem pairs_of_partners
    (p : ∀ ⦃x y⦄, ¬ Touch N x y → ∃ a b, Opposite N a b x y) : Pairs N := by
  intro x y ne
  obtain ⟨a,b,h⟩ := p ne
  refine ⟨a,b,h.lit (by simp) (by simp),fun u => ?_,fun v => ?_⟩
  · exact ne (.inl (Set.mem_singleton_iff.mp (u.2 y h.right.1 h.right.2)).symm)
  · exact ne (.inl (Set.mem_singleton_iff.mp (v.2 x h.left.1 h.left.2)))

theorem Opposite.gate (p : Opposite N a b x y) (S : Set E) :
    Gate N S a b ↔ x ∈ S ∧ y ∈ S := by
  rw [Gate,or_iff_right (fun g => p.1 g.1)]
  exact ⟨fun t => ⟨t.2 x p.left.1 p.left.2,t.2 y p.right.1 p.right.2⟩,
    fun t => p.lit t.1 t.2⟩

variable [Fintype E]

private def before (x y : E) := Fintype.equivFin E x < Fintype.equivFin E y

private theorem opposite_order (h : x ≠ y) : before x y ↔ ¬ before y x :=
  ⟨fun a => not_lt_of_ge (le_of_lt a),fun n =>
    lt_of_le_of_ne (le_of_not_gt n) (fun e => h ((Fintype.equivFin E).injective e))⟩

/-- Match the two smaller indices to each other only to obtain a bijection
of ordered pairs. The unordered correspondence needs no enumeration. -/
def Related (N : Set (Set E)) (p q : E × E) : Prop :=
  (Touch N p.1 p.2 ∧ p = q) ∨
  (¬ Touch N p.1 p.2 ∧ Opposite N q.1 q.2 p.1 p.2 ∧
    (before p.1 p.2 ↔ before q.1 q.2))

variable {p q r : E × E}

theorem Related.gate (t : Related N p q) (S : Set E) :
    Gate N S q.1 q.2 ↔ p.1 ∈ S ∧ p.2 ∈ S := by
  rcases t with ⟨u,rfl⟩|⟨_,g,_⟩
  · rw [Gate,or_iff_left (fun h => h.1 u),and_iff_right u]
  exact g.gate S

namespace Pairs

variable (h : Pairs N)

include h

theorem related (p : E × E) : ∃ q, Related N p q := by
  by_cases e : Touch N p.1 p.2
  · exact ⟨p,.inl ⟨e,rfl⟩⟩
  obtain ⟨a,b,g⟩ := h.partner e
  have n : a ≠ b := fun u => g.1 (.inl u)
  by_cases m : before p.1 p.2 ↔ before a b
  · exact ⟨(a,b),.inr ⟨e,g,m⟩⟩
  refine ⟨(b,a),.inr ⟨e,g.flip,?_⟩⟩
  change before p.1 p.2 ↔ before b a
  rw [opposite_order n.symm]
  exact ⟨fun u v => m (iff_of_true u v),fun v => by
    by_contra w
    exact m (iff_of_false w v)⟩

theorem reverse (u : Related N p q) : Related N q p := by
  rcases u with ⟨t,rfl⟩|⟨e,g,o⟩
  · exact .inl ⟨t,rfl⟩
  exact .inr ⟨g.1,h.reciprocal e g,o.symm⟩

theorem related_unique (u : Related N p q) (v : Related N p r) : q = r := by
  rcases u with ⟨t,a⟩|⟨e,g,o⟩ <;> rcases v with ⟨w,b⟩|⟨j,k,l⟩
  · exact a.symm.trans b
  · exact (j t).elim
  · exact (e w).elim
  have z := h.reciprocal e g
  have nq : q.1 ≠ q.2 := fun f => g.1 (.inl f)
  have nr : r.1 ≠ r.2 := fun f => k.1 (.inl f)
  rcases (z.2 r.1).mp ⟨k.left.1.flip,k.right.1⟩ with a|a <;>
    rcases (z.2 r.2).mp ⟨k.left.2,k.right.2.flip⟩ with b|b
  · exact (nr (a.trans b.symm)).elim
  · exact Prod.ext a.symm b.symm
  · rw [a,b] at l
    have d := o.symm.trans l
    exact (not_iff_self ((opposite_order nq).symm.trans d)).elim
  · exact (nr (a.trans b.symm)).elim

def turn (h : Pairs N) (p : E × E) := (h.related p).choose

theorem turns (p : E × E) : Related N p (h.turn p) := (h.related p).choose_spec

theorem twice : Function.Involutive h.turn :=
  fun p => h.related_unique (h.turns _) (h.reverse (h.turns p))

def perm (h : Pairs N) : Equiv.Perm (E × E) := h.twice.toPerm _

theorem activated (p : E × E) (S : Set E) :
    Gate N S p.1 p.2 ↔ (h.perm p).1 ∈ S ∧ (h.perm p).2 ∈ S :=
  (h.reverse (h.turns p)).gate S

end Pairs

#print axioms pairs_of_partners
#print axioms Pairs.related_unique
#print axioms Pairs.twice
#print axioms Pairs.activated

end GaloisForLFunctions.HTGeometry.UniformObservations.Exclusion.Activation
