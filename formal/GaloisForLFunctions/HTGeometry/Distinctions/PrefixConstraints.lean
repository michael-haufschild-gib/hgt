import GaloisForLFunctions.HTGeometry.Distinctions.StableFreedom
import Mathlib.Order.BooleanSubalgebra

/-!
# Two iterations are necessary in an atomic algebra

Use all sets of infinite bit streams determined by a bounded
prefix. Every nonempty such set can avoid any prescribed
stream on a nonempty smaller prefix. After one normalization
each singleton has become freely replaceable.
-/

open scoped Classical
noncomputable section

namespace GaloisForLFunctions.HTGeometry.Distinctions

namespace Statements

open Loss

variable {B : Type*} [BooleanAlgebra B] {x y z b c d r s : B} {u v w : Loss B}

variable {C : Type*} [BooleanAlgebra C]

namespace Feasible

variable {D E : Set B} {a p q m : B}

namespace Iteration

variable {F : Set B}

theorem free_algebra (A : BooleanSubalgebra B) :
    Free (A : Set B) r ↔ r ∈ A := by
  constructor
  · intro t
    have g := t ⊤ A.top_mem ⊥ A.bot_mem
    rwa [patch,top_inf_eq,bot_inf_eq,sup_bot_eq] at g
  intro t a i b j
  exact A.sup_mem (A.inf_mem i t) (A.inf_mem j (A.compl_mem t))

theorem empty_fails (i : (⊤ : B) ≠ ⊥) (h : (⊥ : B) ∈ D) : normalize D ≠ D := by
  intro e
  exact (show (⊥ : B) ∈ normalize D from e.symm ▸ h) _ (free_top D) i disjoint_bot_left

namespace Streams

abbrev Space := ℕ → Bool

def Prefix (A : Set Space) :=
  ∃ n : ℕ, ∀ x y : Space, (∀ i < n, x i = y i) → (x ∈ A ↔ y ∈ A)

variable {A C : Set Space}

theorem Prefix.union (h : Prefix A) (k : Prefix C) : Prefix (A ∪ C) := by
  obtain ⟨n,p⟩ := h
  obtain ⟨m,q⟩ := k
  exact ⟨max n m,fun x y l => or_congr (p x y fun i t => l _ (Nat.lt_of_lt_of_le t
    (Nat.le_max_left _ _))) (q x y fun i t => l _ (Nat.lt_of_lt_of_le t (Nat.le_max_right _ _)))⟩

theorem Prefix.inter (h : Prefix A) (k : Prefix C) : Prefix (A ∩ C) := by
  obtain ⟨n,p⟩ := h
  obtain ⟨m,q⟩ := k
  exact ⟨max n m,fun x y l => and_congr (p x y fun i t => l _ (Nat.lt_of_lt_of_le t
    (Nat.le_max_left _ _))) (q x y fun i t => l _ (Nat.lt_of_lt_of_le t (Nat.le_max_right _ _)))⟩

theorem Prefix.neg (h : Prefix A) : Prefix Aᶜ := by
  obtain ⟨n,p⟩ := h
  exact ⟨n,fun x y t => not_congr (p x y t)⟩

def algebra : BooleanSubalgebra (Set Space) where
  carrier := {A | Prefix A}
  supClosed' := fun _ l _ t => Prefix.union l t
  infClosed' := fun _ l _ t => Prefix.inter l t
  compl_mem' := fun t => Prefix.neg t
  bot_mem' := ⟨0,fun _ _ _ => Iff.rfl⟩

def family : Set (Set Space) := algebra

theorem free_iff : Free family A ↔ Prefix A := free_algebra algebra

theorem escape (t : Prefix A) (h : A ≠ ∅) (s : Space) :
    ∃ C, Prefix C ∧ C ≠ ∅ ∧ C ⊆ A ∧ s ∉ C := by
  obtain ⟨n,p⟩ := t
  obtain ⟨x,m⟩ := Set.nonempty_iff_ne_empty.mpr h
  let y : Space := fun i => if i < n then x i else !(s n)
  have l : y ∈ A := (p x y fun i b => (if_pos b).symm).mp m
  refine ⟨A ∩ {z | z n ≠ s n},Prefix.inter ⟨n,p⟩ ⟨n+1,?_⟩,?_,Set.inter_subset_left,
    fun j => j.2 rfl⟩
  · intro v w a
    change v n ≠ s n ↔ w n ≠ s n
    rw [a _ (Nat.lt_succ_self n)]
  refine Set.nonempty_iff_ne_empty.mp ⟨y,l,?_⟩
  change y n ≠ s n
  rw [show y n = !(s n) from if_neg (Nat.lt_irrefl n)]
  exact fun e => (Bool.not_eq_self _).mp e

theorem point (x : Space) : New family {x} := by
  apply nowhere.mpr
  intro p h n
  obtain ⟨q,a,b,l,m⟩ := escape (free_iff.mp h) n x
  exact ⟨_,free_iff.mpr a,b,l,Set.disjoint_singleton_right.mpr m⟩

theorem two_steps : normalize family ≠ family ∧
    normalize (normalize family) ≠ normalize family ∧
    normalize (normalize family) = {⊤} := by
  refine ⟨empty_fails Set.univ_nonempty.ne_empty algebra.bot_mem,?_,?_⟩
  · exact fun e => Set.singleton_ne_empty _ (stabilization.mp e _ (point (fun _ => false)))
  ext A
  constructor
  · intro h
    exact top_unique fun x _ => (point x).exact h (Set.mem_singleton x)
  rintro rfl p _ n d
  exact n (d.symm.eq_bot_of_le le_top)

end Streams

#print axioms free_algebra
#print axioms Streams.escape
#print axioms Streams.point
#print axioms Streams.two_steps

end Iteration

end Feasible

end Statements

end GaloisForLFunctions.HTGeometry.Distinctions
