import GaloisForLFunctions.HTGeometry.Distinctions.LeastQuestionSet

/-!
# The intersection of all order-determining families

In a logic with just one atom its membership test is
replaceable. A second atom makes this question mandatory
because no question naming a larger part can replace it
on the item consisting of the two atoms.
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

theorem regional_sees (t : r < i.val) (k : a ≤ r) (n : a ≠ ⊥) :
    Sees (forget rᶜ) i a := by
  have l : (forget rᶜ).Keeps a := forget_keeps.mpr (.inr (compl_le_compl k))
  exact ⟨erasure.mpr (by rw [compl_compl]; exact t),by rw [l.lower]; exact n⟩

theorem universal_private (h : Alone Set.univ u i r) (n : r ≠ ⊥) (t : r < i.val) :
    IsAtom (i.val ⊓ rᶜ) := by
  refine ⟨mt without.mpr t.not_ge,fun c l => by_contra fun m => ?_⟩
  have a : r ⊔ c < i.val := by
    refine lt_of_le_of_ne (sup_le t.le (l.le.trans inf_le_left)) fun d => l.not_ge ?_
    exact with_alternative.mp d.ge
  have e := h _ (Set.mem_univ _) (regional_sees a le_sup_left n)
  have d := h _ (Set.mem_univ _) (regional_sees t le_rfl n)
  have k := (outside a).identity (outside t) (e.trans d.symm)
  have s : r ⊔ c = r := by simpa only [compl_compl] using congrArg compl k
  exact m (le_bot_iff.mp
    ((le_inf (le_sup_right.trans s.le) (l.le.trans inf_le_right)).trans inf_compl_eq_bot.le))

theorem unavoidable (g : Ample B) :
    (∀ S : Set (Loss B), Faithful S → u ∈ S) ↔
      ∃ a b : B, IsAtom a ∧ IsAtom b ∧ a ≠ b ∧ u = forget aᶜ := by
  constructor
  · intro m
    have n : ¬Faithful ((Set.univ : Set (Loss B)) \ {u}) :=
      fun k => (m _ k).2 rfl
    obtain ⟨i,r,a,t,h⟩ := (indispensable (all B)).mp n
    have b := universal_private h a t
    refine ⟨r,_,h.atom (all B) a t,b,?_,h.identifies (all B) a t⟩
    exact fun e => a (le_bot_iff.mp ((le_inf le_rfl (e.le.trans inf_le_right)).trans
      inf_compl_eq_bot.le))
  rintro ⟨r,s,a,b,k,rfl⟩ S h
  exact two_force g h a b k

theorem no_basis (g : Ample B) (n : ¬IsAtomic B) (k : Faithful S) :
    ∃ u ∈ S, Faithful (S \ {u}) := by
  by_contra h
  have m : S ⊆ singles B := fun u a => forced_form k fun f => h ⟨u,a,f⟩
  exact n ((singles_iff g).mp (more k m))

#print axioms regional_sees
#print axioms universal_private
#print axioms unavoidable
#print axioms no_basis

end Bases

end Readings

end Statements

end GaloisForLFunctions.HTGeometry.Distinctions
