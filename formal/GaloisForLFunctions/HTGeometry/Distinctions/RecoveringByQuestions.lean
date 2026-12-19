import GaloisForLFunctions.HTGeometry.Distinctions.OnlyAtomQuestions

/-!
# Order separation and joint recovery

For a family closed under discarding distinctions it suffices
that every nonzero statement contain a nonzero part expressible
in some member. Every family giving the order satisfies this
density condition.
-/

open scoped Classical
noncomputable section

namespace GaloisForLFunctions.HTGeometry.Distinctions

namespace Statements

open Loss

variable {B : Type*} [BooleanAlgebra B] {x y z b c d r s : B} {u v w : Loss B}

variable {C : Type*} [BooleanAlgebra C]

namespace Readings

open Feasible

variable {S T : Set (Loss B)} {F : Set (Loss C)} {a p q m : B}

variable {i j k : Item B} {e : Item B ≃ Item C} {f : B ≃o C}

namespace Bases

theorem meets_item (a : Ample B) (n : x ≠ ⊥) :
    ∃ i : Item B, ∃ r : B, r ≠ ⊥ ∧ r ≤ x ∧ r < i.val := by
  obtain ⟨i⟩ := inhabited.mpr a
  by_cases k : i.val ≤ xᶜ
  · obtain ⟨z,m,l,_⟩ := portion (i := i) (y := ⊥)
      (fun t => i.property.1.1 (le_bot_iff.mp t))
    let j : Item B := ⟨zᶜ,outside l,mt compl_eq_top.mp m⟩
    have h : x ≤ j.val := (le_compl_iff_disjoint_right.mp (l.le.trans k)).le_compl_left
    obtain ⟨r,b,t,d⟩ := portion (i := j) (y := xᶜ)
      (fun s => n (le_bot_iff.mp ((le_inf le_rfl (h.trans s)).trans inf_compl_eq_bot.le)))
    exact ⟨j,_,b,by simpa only [compl_compl] using d.le_compl_right,t⟩
  obtain ⟨r,b,t,d⟩ := portion (i := i) k
  exact ⟨i,_,b,by simpa only [compl_compl] using d.le_compl_right,t⟩

theorem recovers (a : Ample B) (h : Faithful S) : Recovers S := by
  intro x n
  obtain ⟨i,r,b,g,l⟩ := meets_item a n
  obtain ⟨u,m,_,t⟩ := sufficient.mp h i r b l
  exact ⟨_,m,_,t,(u.below r).trans g,u.keeps_must r⟩

def cut (x : B) := (forget ⊤).retain x

theorem cut_order : u ≤ cut r ↔ u.Keeps r :=
  retain_greatest.trans (and_iff_right (forget_top _))

theorem cut_keeps (r : B) : (cut r).Keeps r := cut_order.mp le_rfl

theorem cut_inside (_n : r ≠ ⊥) (t : r < x) : (cut r).may x = ⊤ := by
  have b : forget rᶜ ≤ cut r := cut_order.mpr (forget_keeps.mpr (.inr le_rfl))
  by_cases e : x = ⊤
  · rw [e,(cut r).keeps_top.eq]
  exact full_iff.mp (included b ((regional_reading e).mpr (by rw [compl_compl]; exact t)))

def upper (S : Set (Loss B)) := {v | ∃ u ∈ S, u ≤ v}

theorem from_recovery (h : Recovers S) : Faithful (upper S) := by
  apply sufficient.mpr
  intro i r n t
  obtain ⟨u,m,c,g,k,l⟩ := h _ n
  exact ⟨cut c,⟨u,m,cut_order.mpr l⟩,cut_inside g (lt_of_le_of_lt k t),
    fun e => g (le_bot_iff.mp (((cut_keeps c).ge.mpr k).trans e.le))⟩

theorem less_information (a : Ample B) : Faithful (upper S) ↔ Recovers S := by
  refine ⟨fun k x n => ?_,from_recovery⟩
  obtain ⟨v,⟨u,m,l⟩,r,t,d,h⟩ := recovers a k _ n
  exact ⟨_,m,_,t,d,weaker.mp l _ h⟩

theorem upward (a : Ample B) (h : ∀ u ∈ S, ∀ v, u ≤ v → v ∈ S) :
    Faithful S ↔ Recovers S := by
  refine ⟨recovers a,fun m => more (from_recovery m) ?_⟩
  rintro v ⟨u,n,k⟩
  exact h u n v k

#print axioms meets_item
#print axioms recovers
#print axioms cut_order
#print axioms cut_inside
#print axioms less_information
#print axioms upward

end Bases

end Readings

end Statements

end GaloisForLFunctions.HTGeometry.Distinctions
