import GaloisForLFunctions.HTGeometry.Distinctions.AnonymousAnswers

/-!
# All the information in one class

Which regions of a statement can be replaced freely? A region
is retained exactly when splicing two inputs whose upper answer
is truth produces another such input. No pairs of compatible
losses and no approximating maps are needed in this test.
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

def patch (r a b : B) := a ⊓ r ⊔ b ⊓ rᶜ

def Free (D : Set B) (r : B) := ∀ a ∈ D, ∀ b ∈ D, patch r a b ∈ D

def full (u : Loss B) : Set B := {x | u.may x = ⊤}

theorem patch_symm (r a b : B) : patch rᶜ a b = patch r b a := by
  rw [patch,patch,compl_compl,sup_comm]

theorem patch_mem (r c : B) : patch r (rᶜ ⊔ c) (r ⊔ c) = c := by
  rw [patch,inf_sup_right,inf_sup_right,compl_inf_eq_bot,inf_compl_eq_bot,
    bot_sup_eq,bot_sup_eq,split_at]

theorem Free.neg (h : Free D r) : Free D rᶜ := by
  intro a t b l
  rw [patch_symm]
  exact h b l a t

theorem free_top (D : Set B) : Free D ⊤ := by
  intro a h b _
  rwa [patch,compl_top,inf_top_eq,inf_bot_eq,sup_bot_eq]

theorem free_bot (D : Set B) : Free D ⊥ := by
  rw [← compl_top]
  exact (free_top D).neg

theorem Free.meet (h : Free D r) (k : Free D s) : Free D (r ⊓ s) := by
  intro a i b j
  have e : patch s (patch r a b) b = patch (r ⊓ s) a b := by
    rw [patch,patch,patch,inf_sup_right,inf_assoc,inf_assoc,sup_assoc,← inf_sup_left,
      sup_inf_right rᶜ s sᶜ,sup_compl_eq_top,inf_top_eq,compl_inf]
  rw [← e]
  exact k _ (h a i b j) b j

theorem Free.join (h : Free D r) (k : Free D s) : Free D (r ⊔ s) := by
  simpa only [compl_inf,compl_compl] using (h.neg.meet k.neg).neg

theorem full_iff : x ∈ full u ↔ u.may x = ⊤ := Iff.rfl

theorem hit (u : Loss B) (r : B) : r ⊔ (u.doubt r)ᶜ ∈ full u := by
  rw [full_iff,alternative,(u.keeps_doubt r).neg.eq]
  exact top_unique (sup_compl_eq_top.ge.trans
    (show u.doubt r ⊔ (u.doubt r)ᶜ ≤ u.may r ⊔ (u.doubt r)ᶜ from
      sup_le (inf_le_left.trans le_sup_left) le_sup_right))

theorem free : Free (full u) r ↔ u.Keeps r := by
  constructor
  · intro t
    have h := hit u rᶜ
    rw [doubt_neg] at h
    have e := t _ h _ (hit u r)
    rw [patch_mem,full_iff,(u.keeps_doubt r).neg.eq] at e
    exact zero.mp (compl_eq_top.mp e)
  intro h a i b j
  rw [patch,full_iff,alternative,h.restrict,h.neg.restrict,full_iff.mp i,full_iff.mp j,
    top_inf_eq,top_inf_eq,sup_compl_eq_top]

theorem faithful : Function.Injective (full (B := B)) := by
  intro u v h
  exact le_antisymm (weaker.mpr fun _ t => free.mp (h.symm ▸ free.mpr t))
    (weaker.mpr fun _ t => free.mp (h ▸ free.mpr t))

theorem determined : full u = full v ↔ u = v := faithful.eq_iff

#print axioms Free.neg
#print axioms Free.meet
#print axioms Free.join
#print axioms free
#print axioms faithful
#print axioms determined

end Feasible

end Statements

end GaloisForLFunctions.HTGeometry.Distinctions
