import GaloisForLFunctions.HTGeometry.Distinctions.EveryOrderInvolution

/-!
# All symmetries invisible to a binary language

A symmetry fixing retained statements can send a statement only
inside its interval. For a binary language it has order at most
two. The full set of invisible symmetries is therefore indexed
by the losses below that language.
-/

open scoped Classical
noncomputable section

namespace GaloisForLFunctions.HTGeometry.Distinctions

namespace Statements

variable {B : Type*} [BooleanAlgebra B] {x y z b c d r s : B} {u v w : Loss B}

namespace Loss

variable {a p q : B}

open scoped symmDiff

variable {e : B ≃o B}

def Invisible (u : Loss B) (e : B ≃o B) := ∀ x, u.Keeps x → e x = x

theorem Invisible.bounded (h : u.Invisible e) (x : B) : e x ≤ u.may x :=
  (e.monotone (u.above x)).trans (h _ (u.keeps_may x)).le

theorem Invisible.inside (h : u.Invisible e) (x : B) : u.Inside x (e x) :=
  ⟨(h _ (u.keeps_must x)).ge.trans (e.monotone (u.below x)),h.bounded x⟩

theorem Invisible.le_turn (h : u.Invisible e) (k : Disjoint x (e x)) : e x ≤ u.turn x :=
  le_sup_of_le_right (le_inf (h.bounded x) k.le_compl_left)

theorem Invisible.twice_le (h : u.Invisible e) (a : u.Binary)
    (k : Disjoint x (e x)) : e (e x) ≤ x := by
  have d : Disjoint (e x) (e (e x)) := disjoint_iff.mpr (by rw [← e.map_inf,k.eq_bot,e.map_bot])
  exact (h.le_turn d).trans (((binary.mpr a) (h.le_turn k)).trans (u.reversal x).le)

theorem Invisible.no_escape (h : u.Invisible e) (a : u.Binary)
    (d : Disjoint x (e (e x))) : x = ⊥ := by
  have f (s : B) (l : s ≤ x) (k : Disjoint s (e s)) : s = ⊥ := by
    have t : e (e s) ≤ ⊥ := (le_inf ((h.twice_le a k).trans l)
      (e.monotone (e.monotone l))).trans d.eq_bot.le
    exact e.injective (e.injective (by rw [le_bot_iff.mp t,e.map_bot,e.map_bot]))
  have k : Disjoint x (e x) := disjoint_iff.mpr (f _ inf_le_left
    (Disjoint.mono inf_le_left (e.monotone inf_le_right) d))
  exact f x le_rfl k

theorem Invisible.involutive (h : u.Invisible e) (a : u.Binary) : Function.Involutive e := by
  have t (x : B) : x ≤ e (e x) :=
    without.mpr (h.no_escape a (Disjoint.mono inf_le_right
      (e.monotone (e.monotone inf_le_left)) disjoint_compl_right.symm))
  intro x
  have k := t xᶜ
  rw [order_neg,order_neg,compl_le_compl_iff_le] at k
  exact le_antisymm k (t x)

theorem invisible_iff (a : u.Binary) :
    u.Invisible e ↔ ∃ v ≤ u, v.turn = e := by
  constructor
  · intro h
    obtain ⟨v,t,_⟩ := (order_involution _).mp (h.involutive a)
    exact ⟨v,weaker.mpr fun x k => stationary.mp (by rw [t,h x k]),t⟩
  rintro ⟨v,l,k⟩ x t
  exact (congrFun k x).symm.trans (stationary.mpr (weaker.mp l x t))

theorem minimal_symmetry (a : IsAtom u) :
    u.Invisible e ↔ (∀ x, e x = x) ∨ u.turn = e := by
  rw [invisible_iff (elementary_binary a)]
  constructor
  · rintro ⟨v,l,k⟩
    rcases a.le_iff.mp l with rfl|rfl
    · exact .inl (fun x => (congrFun k x).symm.trans (stationary.mpr (show (⊥ : Loss B).Keeps x from rfl)))
    exact .inr k
  rintro (k|k)
  · exact ⟨⊥,bot_le,funext fun x => (stationary.mpr (show (⊥ : Loss B).Keeps x from rfl)).trans (k x).symm⟩
  exact ⟨u,le_rfl,k⟩

end Loss

#print axioms Loss.Invisible.bounded
#print axioms Loss.Invisible.inside
#print axioms Loss.Invisible.le_turn
#print axioms Loss.Invisible.twice_le
#print axioms Loss.Invisible.no_escape
#print axioms Loss.Invisible.involutive
#print axioms Loss.invisible_iff
#print axioms Loss.minimal_symmetry

end Statements

end GaloisForLFunctions.HTGeometry.Distinctions
