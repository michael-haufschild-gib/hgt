import GaloisForLFunctions.HTGeometry.UniformObservations.UniversalCompletion

/-!
# The measured cubic expressed using exclusions alone

On a completed source take two alternatives. If they touch, use their
two amplitudes. Otherwise use the amplitudes of their common neighbours.
Multiply their product by the conjugate amplitude of the second
alternative and sum over that alternative. This uses no orientation or
ordered composition. The result is the entire cubic return.
-/

open Matrix Finset
open scoped Classical ComplexConjugate
noncomputable section

namespace GaloisForLFunctions.HTGeometry.UniformObservations.Exclusion

universe u
variable {E X Y : Type u}

def neighbours [Fintype E] (N : Set (Set E)) (a b : E) :=
  univ.filter fun p => Touch N a p ∧ Touch N p b

/-- A scalar formula on an untyped table. Its identification with a return
is for the completed source, including the positions added by completion. -/
def echo [Fintype E] (N : Set (Set E)) (z : E → ℂ) (a : E) : ℂ :=
  ∑ b, (if Touch N a b then z a * z b else ∏ p ∈ neighbours N a b, z p) * conj (z b)

namespace Order

variable [Fintype X] [Fintype Y]

theorem other_corners (a b : X × Y) (h : ¬ Touch (matchings X Y) a b) :
    neighbours (matchings X Y) a b = {(a.1,b.2),(b.1,a.2)} := by
  rw [touches] at h
  ext p
  simp only [neighbours, mem_filter, mem_univ, true_and, touches, mem_insert, mem_singleton,
    Prod.ext_iff]
  constructor
  · rintro ⟨l|r,u|v⟩
    · exact (h (.inl (l.trans u))).elim
    · exact .inl ⟨l.symm,v⟩
    · exact .inr ⟨u,r.symm⟩
    · exact (h (.inr (r.trans v))).elim
  · rintro (⟨l,r⟩|⟨l,r⟩)
    · exact ⟨.inl l.symm,.inr r⟩
    · exact ⟨.inr r.symm,.inl l⟩

private theorem pair (z : X × Y → ℂ) (a b : X × Y) :
    (if Touch (matchings X Y) a b then z a * z b
      else ∏ p ∈ neighbours (matchings X Y) a b, z p) = z (a.1,b.2) * z (b.1,a.2) := by
  rcases a with ⟨i,j⟩
  rcases b with ⟨k,l⟩
  split
  · next h =>
    rcases (touches _ _).mp h with e|e
    · change i = k at e
      subst k
      exact mul_comm _ _
    · change j = l at e
      subst l
      rfl
  · next h =>
    have ne : (i,l) ≠ (k,j) := by
      intro e
      have k' : i = k := (Prod.mk.inj e).1
      exact h ((touches _ _).mpr (.inl k'))
    rw [other_corners _ _ h, prod_insert (notMem_singleton.mpr ne), prod_singleton]

def amplitudes (A : Space X Y) : X × Y → ℂ := fun a => A a.1 a.2

theorem echo_eq (A : Space X Y) (a : X × Y) :
    echo (matchings X Y) (amplitudes A) a = cube A a.1 a.2 := by
  rw [echo, Fintype.sum_prod_type, cube, triple, Matrix.mul_apply]
  refine sum_congr rfl fun i _ => ?_
  rw [Matrix.mul_apply, sum_mul]
  refine sum_congr rfl fun j _ => ?_
  rw [pair, conjTranspose_apply, Complex.star_def]
  change (A a.1 j * A i a.2) * conj (A i j) = _
  exact mul_right_comm _ _ _

/-- Compare a candidate rule with the untyped scalar tests. -/
def Measured (T : Law X Y) : Prop :=
  ∀ (a b c : X × Y) (x y z : ℂ), Phase x → Phase y → Phase z →
    let M := x • site a + y • site b + z • site c
    ∀ p : X × Y, T M M M p.1 p.2 = echo (matchings X Y) (amplitudes M) p

theorem measured_iff (T : Law X Y) : Measured T ↔ Samples T := by
  constructor
  · intro h a b c x y z hx hy hz
    apply Matrix.ext
    intro i j
    exact (h a b c x y z hx hy hz (i,j)).trans (echo_eq _ _)
  · intro h a b c x y z hx hy hz M p
    rw [echo_eq]
    exact congrArg (fun A : Space X Y => A p.1 p.2) (h a b c x y z hx hy hz)

theorem from_exclusions (T : Law X Y) :
    Superposes T ∧ Local T ∧ Measured T ↔ T = triple ∨ T = rev triple := by
  rw [measured_iff, ← classification]
  rfl

/-- One distinguished left response on a nontrivial row fixes the global order. -/
theorem choose_order (T : Law X Y) (i : X) {j l : Y} (ne : j ≠ l) :
    (Superposes T ∧ Local T ∧ Measured T) ∧
      left T (i,j) (site (i,l)) = site (i,l) ↔ T = triple := by
  rw [from_exclusions]
  constructor
  · rintro ⟨h|h,k⟩
    · exact h
    · subst T
      exact (atom_ne i l (((same_row i j l ne).2).symm.trans k).symm).elim
  · rintro rfl
    exact ⟨.inl rfl,(same_row i j l ne).1⟩

end Order

namespace Roles

variable {N : Set (Set E)} [Fintype E] (s : Roles N)

/-- Exact comparison of the original feasibility data with the unoriented
return on the completion. No matrix entry is tested at a preferred centre. -/
theorem echo_recovery (h : Flag N) (t : Set E) :
    t ∈ N ↔ echo s.rectangle (Order.amplitudes (s.record t)) =
      Order.amplitudes (s.record t) := by
  rw [s.recover h]
  constructor
  · intro eq
    funext p
    exact (Order.echo_eq _ _).trans (congrArg (fun A : Matrix s.L s.R ℂ => A p.1 p.2) eq)
  · intro eq
    apply Matrix.ext
    intro i j
    exact (Order.echo_eq _ (i,j)).symm.trans (congrFun eq (i,j))

theorem event_product (a b c d : E) :
    LocalTests.table s a b c d ↔ triple (s.event a) (s.event b) (s.event c) = s.event d := by
  have row (x y : E) : s.left x y ↔ s.row x = s.row y := Quotient.eq.symm
  have col (x y : E) : s.right x y ↔ s.col x = s.col y := Quotient.eq.symm
  rw [LocalTests.table, col, row, row, col, event, event, event, event, triple_atom]
  split
  · next h =>
    refine ⟨fun p => by rw [p.2.2.1,p.2.2.2], fun e => ⟨h.1,h.2,?_⟩⟩
    have value := congrArg (fun A : Matrix s.L s.R ℂ => A (s.row d) (s.col d)) e
    simp only [atom, single_apply_same, single_apply] at value
    split at value
    · assumption
    · exact (zero_ne_one value).elim
  · next h =>
    exact iff_of_false (fun p => h ⟨p.1,p.2.1⟩) (atom_ne _ _).symm

end Roles

#print axioms Order.echo_eq
#print axioms Order.from_exclusions
#print axioms Order.choose_order
#print axioms Roles.echo_recovery
#print axioms Roles.event_product

end GaloisForLFunctions.HTGeometry.UniformObservations.Exclusion
