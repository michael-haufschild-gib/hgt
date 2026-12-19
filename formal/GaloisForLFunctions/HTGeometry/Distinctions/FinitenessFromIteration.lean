import GaloisForLFunctions.HTGeometry.Distinctions.GrowingRegions

/-!
# Finiteness detected by idempotence

In every infinite Boolean algebra choose an increasing
sequence. Take the ideal of fragments supported by a finite
stage outside the first growth, together with their complements.
The first growth is invisible and becomes freely replaceable.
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

variable {f : ℕ → B}

def Short (f : ℕ → B) (r : B) := ∃ n, r ≤ f (n+1) ⊓ (f 1)ᶜ

theorem Short.down (t : Short f r) (l : s ≤ r) : Short f s := by
  obtain ⟨n,h⟩ := t
  exact ⟨n,l.trans h⟩

theorem Short.join (a : StrictMono f) (t : Short f x) (k : Short f y) : Short f (x ⊔ y) := by
  obtain ⟨n,h⟩ := t
  obtain ⟨m,l⟩ := k
  refine ⟨max n m,sup_le (h.trans ?_) (l.trans ?_)⟩
  · exact inf_le_inf (a.monotone (Nat.succ_le_succ (Nat.le_max_left _ _))) le_rfl
  exact inf_le_inf (a.monotone (Nat.succ_le_succ (Nat.le_max_right _ _))) le_rfl

theorem short_union (a : StrictMono f) (p : Short f x ∨ Short f xᶜ) (q : Short f y ∨ Short f yᶜ) :
    Short f (x ⊔ y) ∨ Short f (x ⊔ y)ᶜ := by
  rw [compl_sup]
  rcases p with i|i
  · exact q.elim (fun j => .inl (i.join a j)) (fun j => .inr (j.down inf_le_right))
  exact .inr (i.down inf_le_left)

def stages (a : StrictMono f) : BooleanSubalgebra B where
  carrier := {x | Short f x ∨ Short f xᶜ}
  supClosed' := fun _ p _ q => short_union a p q
  infClosed' := by
    intro x p y q
    change Short f x ∨ Short f xᶜ at p
    change Short f y ∨ Short f yᶜ at q
    have t := short_union (x := xᶜ) (y := yᶜ) a
      (by rw [compl_compl]; exact p.symm) (by rw [compl_compl]; exact q.symm)
    rw [compl_sup,compl_compl,compl_compl,← compl_inf] at t
    exact t.symm
  compl_mem' := by
    intro x t
    change Short f xᶜ ∨ Short f xᶜᶜ
    rw [compl_compl]
    exact Or.symm t
  bot_mem' := .inl ⟨0,bot_le⟩

theorem hidden_part (a : StrictMono f) : New (stages a : Set B) (f 1) := by
  apply nowhere.mpr
  intro p h n
  rcases (show Short f p ∨ Short f pᶜ from (free_algebra _).mp h) with l|⟨m,k⟩
  · obtain ⟨_,d⟩ := l
    exact ⟨_,h,n,le_rfl,le_compl_iff_disjoint_right.mp (d.trans inf_le_right)⟩
  have g : f (m+2) ⊓ (f (m+1))ᶜ ≠ ⊥ :=
    mt without.mpr (a (Nat.lt_succ_self (m+1))).not_ge
  have i := compl_le_compl (a.monotone (Nat.succ_le_succ (Nat.zero_le m)))
  refine ⟨_,(free_algebra _).mpr (Or.inl
    (show Short f (f (m+2) ⊓ (f (m+1))ᶜ) from ⟨m+1,inf_le_inf le_rfl i⟩)),
    g,?_,le_compl_iff_disjoint_right.mp (inf_le_right.trans i)⟩
  exact inf_le_right.trans ((compl_le_compl (k.trans inf_le_left)).trans (compl_compl _).le)

theorem idempotence (B : Type*) [BooleanAlgebra B] :
    (∀ D : Set B, normalize (normalize D) = normalize D) ↔ Finite B := by
  refine ⟨fun h => ?_,fun g D => twice (free_bounds D)⟩
  by_contra n
  letI := not_finite_iff_infinite.mp n
  obtain ⟨f,a⟩ := increasing B
  exact (a (Nat.succ_pos 0)).not_ge ((stabilization.mp (h _) _ (hidden_part a)).le.trans bot_le)

#print axioms stages
#print axioms hidden_part
#print axioms idempotence

end Iteration

end Feasible

end Statements

end GaloisForLFunctions.HTGeometry.Distinctions
