import GaloisForLFunctions.HTGeometry.Distinctions.ReconstructionOfStatements

/-!
# The two small exceptions to reconstruction

If no proper statement can be split, there are at most
two losses. With only the identity loss the original algebra has
at most two elements. With two losses the original algebra is a
square and its two atoms cannot be told apart by the order.
-/

open scoped Classical
noncomputable section

namespace GaloisForLFunctions.HTGeometry.Distinctions

namespace Statements

open Loss

variable {B : Type*} [BooleanAlgebra B] {x y z b c d r s : B} {u v w : Loss B}

variable {C : Type*} [BooleanAlgebra C]

def TrivialQuestions (B : Type*) [BooleanAlgebra B] := ∀ x : B, x = ⊥ ∨ x = ⊤

theorem trivial_iff : TrivialQuestions B ↔ ¬Wide (⊤ : B) := by
  rw [← forget_zero,Loss.exact_iff]
  constructor
  · intro h x
    rcases h x with rfl|rfl
    · exact keeps_bot _
    exact keeps_top _
  intro h x
  rcases forget_keeps.mp (h x) with t|t
  · exact .inr (top_unique t)
  exact .inl (compl_eq_top.mp (top_unique t))

theorem one_loss : Subsingleton (Loss B) ↔ TrivialQuestions B := by
  rw [trivial_iff,← forget_zero]
  constructor
  · exact fun h => h.elim _ _
  intro t
  have k (u : Loss B) := le_bot_iff.mp ((forget_top u).trans t.le)
  exact ⟨fun u v => (k u).trans (k v).symm⟩

theorem small_loss (h : ¬Ample B) (u : Loss B) : u = ⊥ ∨ u = forget ⊤ := by
  by_cases n : u = ⊥
  · exact .inl n
  obtain ⟨x,k⟩ := changes n
  have r : u.doubt x = ⊤ := by_contra fun m => h ⟨_,wide.mp (uncertain_moves k),m⟩
  right
  apply le_antisymm (forget_top u)
  apply weaker.mpr
  intro y t
  apply forget_keeps.mpr
  by_cases a : y = ⊤
  · exact .inl a.ge
  right
  by_cases b : y = ⊥
  · exact (compl_eq_top.mpr b).ge
  have l : IsAtom y := by_contra fun k => h ⟨y,⟨b,k⟩,a⟩
  have d := (atom_exact l t).disjoint x
  rw [r] at d
  exact (b (by simpa only [inf_top_eq] using d.eq_bot)).elim

def Square (B : Type*) [BooleanAlgebra B] := ¬Ample B ∧ Wide (⊤ : B)

theorem Square.atom (s : Square B) {a : B} (k : a ≠ ⊥) (l : a ≠ ⊤) : IsAtom a :=
  by_contra fun m => s.1 ⟨a,⟨k,m⟩,l⟩

theorem Square.corners (s : Square B) : ∃ x : B, IsAtom x ∧ IsAtom xᶜ := by
  obtain ⟨a,k⟩ := changes (wide.mpr s.2)
  have d : a ≠ ⊥ := fun h => k (h.symm ▸ (forget ⊤).keeps_bot)
  have t : a ≠ ⊤ := fun h => k (h.symm ▸ (forget ⊤).keeps_top)
  exact ⟨a,s.atom d t,s.atom (mt compl_eq_bot.mp t) (mt compl_eq_top.mp d)⟩

theorem four {p : B} (a : IsAtom p) (b : IsAtom pᶜ) (x : B) :
    x = ⊥ ∨ x = p ∨ x = pᶜ ∨ x = ⊤ := by
  have h := parts a b (show x ≤ p ⊔ pᶜ by rw [sup_compl_eq_top]; exact le_top)
  rwa [sup_compl_eq_top] at h

theorem map_top_forget (i : Loss B ≃o Loss C) : i (forget ⊤) = forget ⊤ :=
  le_antisymm (forget_top _) (i.symm_apply_le.mp (forget_top _))

theorem transfer_ample (i : Loss B ≃o Loss C) : Ample B ↔ Ample C :=
  ⟨fun t => t.transfer (regional i),fun t => t.transfer (regional i).symm⟩

theorem transfer_square (i : Loss B ≃o Loss C) : Square B ↔ Square C := by
  rw [Square,Square,transfer_ample i,← wide,← wide,← map_top_forget i,← i.map_bot]
  simp only [Ne,i.injective.eq_iff]

#print axioms trivial_iff
#print axioms one_loss
#print axioms small_loss
#print axioms Square.atom
#print axioms Square.corners
#print axioms four
#print axioms map_top_forget
#print axioms transfer_ample
#print axioms transfer_square

end Statements

end GaloisForLFunctions.HTGeometry.Distinctions
