import GaloisForLFunctions.HTGeometry.UniformObservations.PhaseDetection
import GaloisForLFunctions.HTGeometry.UniformObservations.SharedReplacement

/-!
# Common tests as independent changes of sign

On untyped alternatives there is one sign change for each excluded
pair. Negate all sites touching both. The unknown response has to
respect these sign changes. Its entries are local to the common
neighbourhood. Only the full input and pairs which cannot coexist
are calibrated. No answer on a compatible pair is supplied.
-/

open Finset Complex
open scoped Classical ComplexConjugate
noncomputable section

namespace GaloisForLFunctions.HTGeometry.UniformObservations.Exclusion.Shared

open Quadratic Phase

variable {E : Type*} {N : Set (Set E)} {i j a b : E}

def sign (l : Link N) (a : E) : ℂ := if a ∈ l.line then -1 else 1

def changeSign (l : Link N) (x : E → ℂ) (a : E) := sign l a * x a

theorem self_inverse (l : Link N) (i : E) : sign l i * sign l i = 1 := by
  unfold sign
  split <;> simp

theorem real (l : Link N) (i : E) : conj (sign l i) = sign l i := by
  unfold sign
  split <;> simp

theorem two_signs (l : Link N) (i j : E) :
    sign l i * sign l j = if (i ∈ l.line ↔ j ∈ l.line) then 1 else -1 := by
  by_cases u : i ∈ l.line <;> by_cases v : j ∈ l.line <;> simp [sign,u,v]

theorem balance (l : Link N) (i j a b : E) :
    sign l i * sign l j = sign l a * sign l b ↔
      ((i ∈ l.line ↔ j ∈ l.line) ↔ (a ∈ l.line ↔ b ∈ l.line)) := by
  rw [two_signs,two_signs]
  split <;> split <;> simp_all <;> norm_num

theorem at_site (l : Link N) (j : E) :
    changeSign l (indicator {j}) = sign l j • indicator {j} := by
  funext a
  by_cases n : a = j
  · subst a
    rfl
  simp [changeSign,indicator,n]

theorem undo (l : Link N) (x : E → ℂ) : changeSign l (changeSign l x) = x := by
  funext a
  rw [changeSign,changeSign,← mul_assoc,self_inverse,one_mul]

theorem at_pair (l : Link N) (n : a ≠ b) :
    changeSign l (indicator {a,b}) =
      sign l a • indicator {a} + sign l b • indicator {b} := by
  rw [← at_site,← at_site,← FitsTable.two_sites n]
  funext i
  rw [changeSign,Pi.add_apply,mul_add]
  rfl

variable [Fintype E] {q r : (E → ℂ) → (E → ℂ) → E → ℂ}

/-- Locality only limits the sites an entry can depend on.
No formula for that dependence, even on masks, is required. -/
structure Rule (N : Set (Set E)) (q : (E → ℂ) → (E → ℂ) → E → ℂ) : Prop where
  phase : Response q
  silent : ∀ y, q 0 y = 0
  full : ∀ j, q 1 (indicator {j}) = 1
  calibrate : ∀ ⦃a b⦄, Touch N a b → ∀ i j,
    q (indicator {a,b}) (indicator {j}) i = indicator {a,b} i * indicator {a,b} j
  depends : ∀ i j x z, (∀ a, Touch N i a → Touch N a j → x a = z a) →
    q x (indicator {j}) i = q z (indicator {j}) i
  respect : ∀ (l : Link N) x y, q (changeSign l x) (changeSign l y) = changeSign l (q x y)

namespace Rule

variable (f : Rule N q)
include f

theorem singleton (a i j : E) :
    q (indicator {a}) (indicator {j}) i = indicator {a} i * indicator {a} j := by
  simpa only [Set.insert_eq_of_mem (Set.mem_singleton a)] using
    f.calibrate (a := a) (.inl rfl) i j

theorem different (u : i ≠ j) (a : E) : q (indicator {a}) (indicator {j}) i = 0 := by
  rw [f.singleton]
  by_cases n : i = a
  · subst a
    simp [indicator,Ne.symm u]
  simp [indicator,n]

theorem entry (l : Link N) (x : E → ℂ) (i j : E) :
    q (changeSign l x) (indicator {j}) i = sign l i * sign l j * q x (indicator {j}) i := by
  have h := congrFun (f.respect l x (changeSign l (indicator {j}))) i
  rw [undo,at_site,f.phase.conjugates f.silent,real,changeSign,Pi.smul_apply,
    smul_eq_mul,← mul_assoc] at h
  exact h

/-- A nonzero joint term has the same single detections on both sides. -/
theorem detects (n : a ≠ b)
    (p : q (indicator {a}) (indicator {j}) i = 0)
    (t : q (indicator {b}) (indicator {j}) i = 0)
    (v : q (indicator {a,b}) (indicator {j}) i ≠ 0) (l : Link N) :
    (i ∈ l.line ↔ j ∈ l.line) ↔ (a ∈ l.line ↔ b ∈ l.line) := by
  have e := f.entry l (indicator {a,b}) i j
  rw [at_pair l n,f.phase.scale_pair f.silent _ _ _ i p t,FitsTable.two_sites n] at e
  exact (balance l i j a b).mp (mul_right_cancel₀ v e.symm)

/-- If the first input site is invisible in a channel, the second
site by itself has the same response in that channel. -/
theorem drop (u : ¬ (Touch N i a ∧ Touch N a j)) (b : E) :
    q (indicator {a,b}) (indicator {j}) i = q (indicator {b}) (indicator {j}) i := by
  apply f.depends
  intro k l r
  have n : k ≠ a := by rintro rfl; exact u ⟨l,r⟩
  simp [indicator,n]

theorem seen (u : i ≠ j) (v : q (indicator {a,b}) (indicator {j}) i ≠ 0) :
    Touch N i a ∧ Touch N a j := by
  by_contra miss
  exact v ((f.drop miss b).trans (f.different u b))

theorem replacement (n : ¬ Touch N i j) (v : q (indicator {a,b}) (indicator {j}) i ≠ 0) :
    Replacement N i j {a,b} := by
  have u : i ≠ j := fun e => n (.inl e)
  have t : ¬ Touch N a b := by
    intro z
    rw [f.calibrate z] at v
    have k (x : E) (h : indicator {a,b} x ≠ 0) : x = a ∨ x = b := by
      by_contra m
      exact h (if_neg (by simpa only [Set.mem_insert_iff,Set.mem_singleton_iff] using m))
    rcases k i (left_ne_zero_of_mul v) with rfl|rfl <;>
      rcases k j (right_ne_zero_of_mul v) with rfl|rfl <;>
      first | exact n (.inl rfl) | exact n z | exact n z.flip
  have ne : a ≠ b := fun e => t (.inl e)
  refine ⟨⟨a,by simp⟩,compatible_pair t,?_,(same_pair u ne).mpr
    (f.detects ne (f.different u a) (f.different u b) v)⟩
  intro k g
  simp only [Set.mem_insert_iff,Set.mem_singleton_iff] at g
  rcases g with rfl|rfl
  · exact f.seen u v
  rw [Set.pair_comm] at v
  exact f.seen u v

theorem replaces : Replaces N := by
  intro i j n
  by_contra miss
  have z (a b : E) : q (indicator {a,b}) (indicator {j}) i = 0 := by
    by_contra v
    exact miss ⟨_,f.replacement n v⟩
  have e := f.phase.zero_entry f.silent _ _ z 1
  rw [f.full,Pi.one_apply] at e
  exact one_ne_zero e

end Rule

#print axioms at_pair
#print axioms Rule.entry
#print axioms Rule.detects
#print axioms Rule.replacement
#print axioms Rule.replaces

end GaloisForLFunctions.HTGeometry.UniformObservations.Exclusion.Shared
